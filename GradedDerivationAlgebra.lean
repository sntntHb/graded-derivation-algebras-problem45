/-!
# ARXM-30092 · Problem 45: Graded Associative Algebras for a Degree-(-1) Derivation

Self-contained Lean 4 core formalization (zero external imports, zero `sorry`,
only standard axioms `propext`, `Classical.choice`, `Quot.sound`) resolving **Problem 45**
of Dale R. Worley's *On the combinatorics of tableaux — A notebook of open problems*
(arXiv:2509.25446v3, 5 April 2026), originally motivated by S. Fomin (1994, sec. 2.3).

## Problem Statement (Problem 45)
Given a graded vector space `V = ⨁_{n ≥ 0} V_n` over a field `K` and a graded linear
operator `D` with `D(V_0) = {0}` and `D(V_{n+1}) ⊆ V_n` (written `D(V_{i+1}) ⊂ D(V_{i-1})`
by typographical slip in arXiv:2509.25446v3), is it always possible to define a bilinear
product turning `V` into a graded (associative) algebra with identity for which `D` is a
derivation `D(ab) = D(a)b + aD(b)`?

## Main Results Formalized
1. `identity_in_deg_zero` & `no_unital_of_zero_deg0`: Any two-sided identity of a graded
   bilinear product lies in degree `0`. Thus `V_0 = {0}` and `V ≠ {0}` admits no unital product.
2. `surjective_all_of_surjective_one`: Over any field of characteristic `0`, if ANY graded
   bilinear unital product (even non-associative) makes `D` a derivation and `D_0 : V_1 → V_0`
   is surjective, then `D_n : V_{n+1} → V_n` is surjective for EVERY `n : Nat`.
3. `exists_counterexample_not_char_two`: Over any field `K` with `2 ≠ 0`, there is an explicit
   graded space (`V_0 = K`, `V_1 = K`, `V_{n+2} = {0}`, `D_0 = id`) admitting NO graded unital
   product making `D` a derivation (even non-associative). Thus the answer to Problem 45 is **NO**.
4. `exists_comm_assoc_of_not_surjective_one`: In ANY characteristic, if `D_0 : V_1 → V_0` is
   NOT surjective, `V` admits a **commutative, associative**, unital graded algebra structure
   making `D` a derivation.
5. `exists_comm_assoc_of_surjective_all`: In ANY characteristic, if `V_0 ≠ {0}` and every
   `D_n : V_{n+1} → V_n` is surjective, `V` admits a **commutative, associative**, unital
   graded algebra structure (the divided-power algebra built from linear right inverses `U_n`)
   making `D` a derivation.
6. `main_classification_charZero`: Complete 4-way equivalence in characteristic `0` (`V_0 ≠ {0}`):
   commutative+associative ⟺ associative ⟺ non-associative unital ⟺ (`¬ Surj D_0 ∨ ∀ n, Surj D_n`).
7. `fomin_weyl_relation`: In the surjective case, left multiplication by `u = U_0(e_0)`
   satisfies Fomin's dual-graded-graph commutation relation `D(u·x) - u·D(x) = x` (`DU - UD = id`).
8. `char_two_separation`: Over any field `K` with `2 = 0` (instantiated with `GF2`), the same
   truncated space from (3) DOES admit the commutative, associative graded algebra `K[x]/(x^2)`
   with derivation `D`, showing `2 ≠ 0` is essential for the obstruction.
-/

namespace ARXM30092Problem45

open Classical


-- ============================================================================
-- 1. Combinatorics: factorials and binomial coefficients
-- ============================================================================

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k' =>
      have hk : n < k' := Nat.lt_of_succ_lt_succ h
      have hk1 : n < k' + 1 := Nat.lt_succ_of_lt hk
      simp only [choose_succ_succ, ih hk, ih hk1]

@[simp] theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self k)]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose_zero_right, fact, Nat.sub_zero, Nat.one_mul]
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ h
      rcases Nat.eq_or_lt_of_le hkn with rfl | hk_lt
      · simp only [choose_self, Nat.sub_self, fact, Nat.mul_one, Nat.one_mul]
      · have hk1 : k + 1 ≤ n := hk_lt
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, choose_succ_succ, Nat.add_mul]
        have term1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          have ih1 := ih k hkn
          calc
            choose n k * (fact (k + 1) * fact (n - k))
              = choose n k * (((k + 1) * fact k) * fact (n - k)) := rfl
            _ = (k + 1) * (choose n k * (fact k * fact (n - k))) := by ac_rfl
            _ = (k + 1) * fact n := by rw [ih1]
        have term2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have ih2 := ih (k + 1) hk1
          have hfact_nk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            rw [hnk]; rfl
          calc
            choose n (k + 1) * (fact (k + 1) * fact (n - k))
              = choose n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) := by rw [hfact_nk]
            _ = (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by ac_rfl
            _ = (n - k) * fact n := by rw [ih2]
        rw [term1, term2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]
        rfl

theorem choose_symm_add (m n : Nat) : choose (m + n) m = choose (m + n) n := by
  have hpos : 0 < fact m * fact n := Nat.mul_pos (fact_pos m) (fact_pos n)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := choose_mul_fact (m + n) m (Nat.le_add_right m n)
  have h2 := choose_mul_fact (m + n) n (Nat.le_add_left n m)
  have hs1 : m + n - m = n := by omega
  have hs2 : m + n - n = m := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  calc
    choose (m + n) m * (fact m * fact n) = fact (m + n) := h1
    _ = choose (m + n) n * (fact n * fact m) := h2.symm
    _ = choose (m + n) n * (fact m * fact n) := by ac_rfl

theorem choose_assoc (m n p : Nat) :
    choose (m + n) m * choose (m + n + p) (m + n) =
      choose (n + p) n * choose (m + n + p) m := by
  have hpos : 0 < fact m * fact n * fact p :=
    Nat.mul_pos (Nat.mul_pos (fact_pos m) (fact_pos n)) (fact_pos p)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := choose_mul_fact (m + n) m (Nat.le_add_right m n)
  have h2 := choose_mul_fact (m + n + p) (m + n) (Nat.le_add_right (m + n) p)
  have h3 := choose_mul_fact (n + p) n (Nat.le_add_right n p)
  have h4 := choose_mul_fact (m + n + p) m (by omega)
  have s1 : m + n - m = n := by omega
  have s2 : m + n + p - (m + n) = p := by omega
  have s3 : n + p - n = p := by omega
  have s4 : m + n + p - m = n + p := by omega
  rw [s1] at h1
  rw [s2] at h2
  rw [s3] at h3
  rw [s4] at h4
  calc
    (choose (m + n) m * choose (m + n + p) (m + n)) * (fact m * fact n * fact p)
      = (choose (m + n) m * (fact m * fact n)) * (choose (m + n + p) (m + n) * fact p) := by ac_rfl
    _ = fact (m + n) * (choose (m + n + p) (m + n) * fact p) := by rw [h1]
    _ = choose (m + n + p) (m + n) * (fact (m + n) * fact p) := by ac_rfl
    _ = fact (m + n + p) := h2
    _ = choose (m + n + p) m * (fact m * fact (n + p)) := h4.symm
    _ = choose (m + n + p) m * (fact m * (choose (n + p) n * (fact n * fact p))) := by rw [h3]
    _ = (choose (n + p) n * choose (m + n + p) m) * (fact m * fact n * fact p) := by ac_rfl

-- ============================================================================
-- 2. Fields, Characteristic Zero, Vector Spaces, and Linear Maps
-- ============================================================================

universe u v w z

/-- Minimal field typeclass in Lean 4 core. -/
class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  sub : K → K → K
  mul : K → K → K
  inv : K → K
  ofNat : Nat → K
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = add (ofNat n) one
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  sub_eq_add_neg : ∀ a b : K, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section FieldLemmas

variable {K : Type u} [Field K]

local notation "𝟘" => (Field.zero : K)
local notation "𝟙" => (Field.one : K)
local infixl:65 " +ᶠ " => Field.add
local prefix:75 "-ᶠ" => Field.neg
local infixl:65 " -ᶠ " => Field.sub
local infixl:70 " *ᶠ " => Field.mul

theorem f_add_zero (a : K) : a +ᶠ 𝟘 = a := by
  rw [Field.add_comm, Field.zero_add]

theorem f_add_neg_cancel (a : K) : a +ᶠ (-ᶠ a) = 𝟘 := by
  rw [Field.add_comm, Field.neg_add_cancel]

theorem f_add_left_cancel {a b c : K} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 : (-ᶠ a) +ᶠ (a +ᶠ b) = (-ᶠ a) +ᶠ (a +ᶠ c) := by rw [h]
  rw [← Field.add_assoc, ← Field.add_assoc, Field.neg_add_cancel, Field.zero_add, Field.zero_add] at h1
  exact h1

theorem f_neg_neg (a : K) : -ᶠ (-ᶠ a) = a := by
  apply @f_add_left_cancel K _ (-ᶠ a)
  rw [f_add_neg_cancel, Field.neg_add_cancel]

theorem f_neg_zero : (-ᶠ 𝟘 : K) = 𝟘 := by
  apply @f_add_left_cancel K _ 𝟘
  rw [f_add_neg_cancel, Field.zero_add]

theorem f_sub_self (a : K) : a -ᶠ a = 𝟘 := by
  rw [Field.sub_eq_add_neg, f_add_neg_cancel]

theorem f_right_distrib (a b c : K) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]

theorem f_mul_one (a : K) : a *ᶠ 𝟙 = a := by
  rw [Field.mul_comm, Field.one_mul]

theorem f_mul_zero (a : K) : a *ᶠ 𝟘 = 𝟘 := by
  have h : a *ᶠ 𝟘 +ᶠ a *ᶠ 𝟘 = a *ᶠ 𝟘 +ᶠ 𝟘 := by
    rw [← Field.left_distrib, Field.zero_add, f_add_zero]
  exact f_add_left_cancel h

theorem f_zero_mul (a : K) : 𝟘 *ᶠ a = 𝟘 := by
  rw [Field.mul_comm, f_mul_zero]

theorem f_neg_mul (a b : K) : (-ᶠ a) *ᶠ b = -ᶠ (a *ᶠ b) := by
  apply @f_add_left_cancel K _ (a *ᶠ b)
  rw [← f_right_distrib, f_add_neg_cancel, f_zero_mul, f_add_neg_cancel]

theorem f_mul_neg (a b : K) : a *ᶠ (-ᶠ b) = -ᶠ (a *ᶠ b) := by
  rw [Field.mul_comm, f_neg_mul, Field.mul_comm]

theorem f_neg_add (a b : K) : -ᶠ (a +ᶠ b) = (-ᶠ a) +ᶠ (-ᶠ b) := by
  apply @f_add_left_cancel K _ (a +ᶠ b)
  rw [f_add_neg_cancel]
  symm
  calc
    (a +ᶠ b) +ᶠ ((-ᶠ a) +ᶠ (-ᶠ b))
      = (a +ᶠ (-ᶠ a)) +ᶠ (b +ᶠ (-ᶠ b)) := by
          rw [Field.add_assoc, ← Field.add_assoc b (-ᶠ a), Field.add_comm b (-ᶠ a),
              Field.add_assoc (-ᶠ a), ← Field.add_assoc a]
    _ = 𝟘 +ᶠ 𝟘 := by rw [f_add_neg_cancel, f_add_neg_cancel]
    _ = 𝟘 := Field.zero_add 𝟘

theorem f_inv_mul_cancel {a : K} (ha : a ≠ 𝟘) : Field.inv a *ᶠ a = 𝟙 := by
  rw [Field.mul_comm, Field.mul_inv_cancel a ha]

theorem f_mul_ne_zero {a b : K} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a *ᶠ b ≠ 𝟘 := by
  intro hab
  have h1 : (Field.inv b *ᶠ Field.inv a) *ᶠ (a *ᶠ b) = 𝟘 := by
    rw [hab, f_mul_zero]
  have h2 : (Field.inv b *ᶠ Field.inv a) *ᶠ (a *ᶠ b) = 𝟙 := by
    calc
      (Field.inv b *ᶠ Field.inv a) *ᶠ (a *ᶠ b)
        = Field.inv b *ᶠ ((Field.inv a *ᶠ a) *ᶠ b) := by
            rw [Field.mul_assoc, Field.mul_assoc]
      _ = Field.inv b *ᶠ (𝟙 *ᶠ b) := by rw [f_inv_mul_cancel ha]
      _ = Field.inv b *ᶠ b := by rw [Field.one_mul]
      _ = 𝟙 := f_inv_mul_cancel hb
  rw [h2] at h1
  exact Field.zero_ne_one h1.symm

theorem f_ofNat_one : (Field.ofNat 1 : K) = 𝟙 := by
  rw [Field.ofNat_succ 0, Field.ofNat_zero, Field.zero_add]

theorem f_ofNat_add (m n : Nat) :
    (Field.ofNat (m + n) : K) = Field.ofNat m +ᶠ Field.ofNat n := by
  induction n with
  | zero => rw [Nat.add_zero, Field.ofNat_zero, f_add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, Field.ofNat_succ (m + k), Field.ofNat_succ k, ih, Field.add_assoc]

theorem f_ofNat_mul (m n : Nat) :
    (Field.ofNat (m * n) : K) = Field.ofNat m *ᶠ Field.ofNat n := by
  induction n with
  | zero => rw [Nat.mul_zero, Field.ofNat_zero, f_mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, f_ofNat_add, Field.ofNat_succ k, Field.left_distrib, f_mul_one, ih]

end FieldLemmas

/-- Characteristic zero: every nonzero natural number maps to a nonzero element of `K`. -/
class CharZero (K : Type u) [Field K] : Prop where
  ofNat_ne_zero : ∀ n : Nat, n ≠ 0 → (Field.ofNat n : K) ≠ Field.zero

theorem charZero_fact_ne_zero {K : Type u} [Field K] [CharZero K] (n : Nat) :
    (Field.ofNat (fact n) : K) ≠ Field.zero :=
  CharZero.ofNat_ne_zero (fact n) (Nat.ne_of_gt (fact_pos n))

/-- Vector space over `K`. -/
class VecSpace (K : Type u) [Field K] (V : Type v) where
  zero : V
  add : V → V → V
  neg : V → V
  sub : V → V → V
  smul : K → V → V
  add_assoc : ∀ x y z : V, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : V, add x y = add y x
  zero_add : ∀ x : V, add zero x = x
  neg_add_cancel : ∀ x : V, add (neg x) x = zero
  sub_eq_add_neg : ∀ x y : V, sub x y = add x (neg y)
  smul_add : ∀ c : K, ∀ x y : V, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ a b : K, ∀ x : V, smul (Field.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b : K, ∀ x : V, smul (Field.mul a b) x = smul a (smul b x)
  one_smul : ∀ x : V, smul Field.one x = x

section VecLemmas

variable {K : Type u} [Field K] {V : Type v} [VecSpace K V]

local notation "𝟘" => (Field.zero : K)
local notation "𝟙" => (Field.one : K)
local infixl:65 " +ᶠ " => Field.add
local prefix:75 "-ᶠ" => Field.neg
local infixl:65 " -ᶠ " => Field.sub
local infixl:70 " *ᶠ " => Field.mul

local notation "𝟎" => (VecSpace.zero K : V)
local infixl:65 " +ᵥ " => VecSpace.add K
local prefix:75 "-ᵥ" => VecSpace.neg K
local infixl:65 " -ᵥ " => VecSpace.sub K
local infixr:73 " • " => VecSpace.smul

theorem v_add_zero (x : V) : x +ᵥ 𝟎 = x := by
  rw [VecSpace.add_comm, VecSpace.zero_add]

theorem v_add_neg_cancel (x : V) : x +ᵥ (-ᵥ x) = 𝟎 := by
  rw [VecSpace.add_comm, VecSpace.neg_add_cancel]

theorem v_add_left_cancel {x y z : V} (h : x +ᵥ y = x +ᵥ z) : y = z := by
  have h1 : (-ᵥ x) +ᵥ (x +ᵥ y) = (-ᵥ x) +ᵥ (x +ᵥ z) := by rw [h]
  rw [← VecSpace.add_assoc, ← VecSpace.add_assoc, VecSpace.neg_add_cancel, VecSpace.zero_add, VecSpace.zero_add] at h1
  exact h1

theorem v_neg_neg (x : V) : -ᵥ (-ᵥ x) = x := by
  apply @v_add_left_cancel K _ V _ (-ᵥ x)
  rw [v_add_neg_cancel, VecSpace.neg_add_cancel]

theorem v_neg_zero : (-ᵥ 𝟎 : V) = 𝟎 := by
  apply @v_add_left_cancel K _ V _ 𝟎
  rw [v_add_neg_cancel, VecSpace.zero_add]

theorem v_sub_self (x : V) : x -ᵥ x = 𝟎 := by
  rw [VecSpace.sub_eq_add_neg, v_add_neg_cancel]

theorem v_zero_smul (x : V) : (𝟘 : K) • x = 𝟎 := by
  have h : 𝟘 • x +ᵥ 𝟘 • x = 𝟘 • x +ᵥ 𝟎 := by
    rw [← VecSpace.add_smul, Field.zero_add, v_add_zero]
  exact v_add_left_cancel h

theorem v_smul_zero (c : K) : c • (𝟎 : V) = 𝟎 := by
  have h : c • 𝟎 +ᵥ c • 𝟎 = c • 𝟎 +ᵥ 𝟎 := by
    rw [← VecSpace.smul_add, VecSpace.zero_add, v_add_zero]
  exact v_add_left_cancel h

theorem v_neg_smul (c : K) (x : V) : (-ᶠ c) • x = -ᵥ (c • x) := by
  apply @v_add_left_cancel K _ V _ (c • x)
  rw [← VecSpace.add_smul, f_add_neg_cancel, v_zero_smul, v_add_neg_cancel]

theorem v_smul_neg (c : K) (x : V) : c • (-ᵥ x) = -ᵥ (c • x) := by
  apply @v_add_left_cancel K _ V _ (c • x)
  rw [← VecSpace.smul_add, v_add_neg_cancel, v_smul_zero, v_add_neg_cancel]

theorem v_sub_smul (a b : K) (x : V) : (a -ᶠ b) • x = a • x -ᵥ b • x := by
  rw [Field.sub_eq_add_neg, VecSpace.add_smul, v_neg_smul, VecSpace.sub_eq_add_neg]

theorem v_smul_sub (c : K) (x y : V) : c • (x -ᵥ y) = c • x -ᵥ c • y := by
  rw [VecSpace.sub_eq_add_neg, VecSpace.smul_add, v_smul_neg, VecSpace.sub_eq_add_neg]

theorem v_neg_add (x y : V) : -ᵥ (x +ᵥ y) = (-ᵥ x) +ᵥ (-ᵥ y) := by
  apply @v_add_left_cancel K _ V _ (x +ᵥ y)
  rw [v_add_neg_cancel]
  symm
  calc
    (x +ᵥ y) +ᵥ ((-ᵥ x) +ᵥ (-ᵥ y))
      = (x +ᵥ (-ᵥ x)) +ᵥ (y +ᵥ (-ᵥ y)) := by
          rw [VecSpace.add_assoc, ← VecSpace.add_assoc y (-ᵥ x), VecSpace.add_comm y (-ᵥ x),
              VecSpace.add_assoc (-ᵥ x), ← VecSpace.add_assoc x]
    _ = 𝟎 +ᵥ 𝟎 := by rw [v_add_neg_cancel, v_add_neg_cancel]
    _ = 𝟎 := VecSpace.zero_add 𝟎

theorem v_sub_eq_zero_iff (x y : V) : x -ᵥ y = 𝟎 ↔ x = y := by
  constructor
  · intro h
    have h1 : (x -ᵥ y) +ᵥ y = 𝟎 +ᵥ y := by rw [h]
    rw [VecSpace.sub_eq_add_neg, VecSpace.add_assoc, VecSpace.neg_add_cancel, v_add_zero, VecSpace.zero_add] at h1
    exact h1
  · intro h; subst h; exact v_sub_self x

theorem v_smul_eq_zero_iff {c : K} {x : V} : c • x = 𝟎 ↔ c = 𝟘 ∨ x = 𝟎 := by
  constructor
  · intro h
    cases Classical.em (c = 𝟘) with
    | inl hc => exact Or.inl hc
    | inr hc =>
      right
      have h1 : Field.inv c • (c • x) = Field.inv c • 𝟎 := by rw [h]
      rw [← VecSpace.mul_smul, f_inv_mul_cancel hc, VecSpace.one_smul, v_smul_zero] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact v_zero_smul x
    · exact v_smul_zero c

theorem v_add_eq_zero_iff (x y : V) : x +ᵥ y = 𝟎 ↔ x = -ᵥ y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => z +ᵥ (-ᵥ y)) h
    rw [VecSpace.add_assoc, v_add_neg_cancel, v_add_zero, VecSpace.zero_add] at h1
    exact h1
  · intro h; rw [h, VecSpace.neg_add_cancel]

end VecLemmas

/-- Every field `K` is a 1-dimensional vector space over itself. -/
instance instVecSpaceSelf (K : Type u) [Field K] : VecSpace K K where
  zero := Field.zero
  add := Field.add
  neg := Field.neg
  sub := Field.sub
  smul := Field.mul
  add_assoc := Field.add_assoc
  add_comm := Field.add_comm
  zero_add := Field.zero_add
  neg_add_cancel := Field.neg_add_cancel
  sub_eq_add_neg := Field.sub_eq_add_neg
  smul_add := Field.left_distrib
  add_smul := f_right_distrib
  mul_smul := Field.mul_assoc
  one_smul := Field.one_mul

/-- `PUnit` is the trivial zero vector space over any field `K`. -/
instance instVecSpacePUnit (K : Type u) [Field K] : VecSpace K PUnit where
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  sub _ _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl
  sub_eq_add_neg _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- `K`-linear maps from `V` to `W`. -/
structure LinearMap (K : Type u) [Field K] (V : Type v) (W : Type w)
    [VecSpace K V] [VecSpace K W] where
  toFun : V → W
  map_add' : ∀ x y : V, toFun (VecSpace.add K x y) = VecSpace.add K (toFun x) (toFun y)
  map_smul' : ∀ c : K, ∀ x : V, toFun (VecSpace.smul c x) = VecSpace.smul c (toFun x)

instance {K : Type u} [Field K] {V : Type v} {W : Type w} [VecSpace K V] [VecSpace K W] :
    CoeFun (LinearMap K V W) (fun _ => V → W) :=
  ⟨LinearMap.toFun⟩

namespace LinearMap

variable {K : Type u} [Field K] {V : Type v} {W : Type w} {U : Type z}
  [VecSpace K V] [VecSpace K W] [VecSpace K U]

@[ext]
theorem ext {f g : LinearMap K V W} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem map_add (f : LinearMap K V W) (x y : V) :
    f (VecSpace.add K x y) = VecSpace.add K (f x) (f y) := f.map_add' x y

theorem map_smul (f : LinearMap K V W) (c : K) (x : V) :
    f (VecSpace.smul c x) = VecSpace.smul c (f x) := f.map_smul' c x

@[simp]
theorem map_zero (f : LinearMap K V W) : f (VecSpace.zero K : V) = (VecSpace.zero K) := by
  have h := f.map_smul Field.zero (VecSpace.zero K : V)
  rw [v_zero_smul, v_zero_smul] at h
  exact h

theorem map_neg (f : LinearMap K V W) (x : V) :
    f (VecSpace.neg K x) = VecSpace.neg K (f x) := by
  have h := f.map_smul (Field.neg Field.one) x
  rw [v_neg_smul, VecSpace.one_smul, v_neg_smul, VecSpace.one_smul] at h
  exact h

theorem map_sub (f : LinearMap K V W) (x y : V) :
    f (VecSpace.sub K x y) = VecSpace.sub K (f x) (f y) := by
  rw [VecSpace.sub_eq_add_neg, f.map_add, f.map_neg, VecSpace.sub_eq_add_neg]

def id : LinearMap K V V where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def comp (g : LinearMap K W U) (f : LinearMap K V W) : LinearMap K V U where
  toFun x := g (f x)
  map_add' x y := by rw [f.map_add, g.map_add]
  map_smul' c x := by rw [f.map_smul, g.map_smul]

@[simp] theorem comp_apply (g : LinearMap K W U) (f : LinearMap K V W) (x : V) :
    (g.comp f) x = g (f x) := rfl

instance instVecSpace : VecSpace K (LinearMap K V W) where
  zero := ⟨fun _ => (VecSpace.zero K), fun _ _ => (VecSpace.zero_add _).symm,
           fun c _ => (v_smul_zero c).symm⟩
  add f g := ⟨fun x => VecSpace.add K (f x) (g x),
    fun x y => by
      rw [f.map_add, g.map_add]
      rw [VecSpace.add_assoc, ← VecSpace.add_assoc (f y), VecSpace.add_comm (f y) (g x),
          VecSpace.add_assoc (g x), ← VecSpace.add_assoc (f x)],
    fun c x => by rw [f.map_smul, g.map_smul, VecSpace.smul_add]⟩
  neg f := ⟨fun x => VecSpace.neg K (f x),
    fun x y => by rw [f.map_add, v_neg_add],
    fun c x => by rw [f.map_smul, v_smul_neg]⟩
  sub f g := ⟨fun x => VecSpace.sub K (f x) (g x),
    fun x y => by
      rw [f.map_add, g.map_add, VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg,
          VecSpace.sub_eq_add_neg, v_neg_add]
      rw [VecSpace.add_assoc, ← VecSpace.add_assoc (f y), VecSpace.add_comm (f y) (VecSpace.neg K (g x)),
          VecSpace.add_assoc (VecSpace.neg K (g x)), ← VecSpace.add_assoc (f x)],
    fun c x => by rw [f.map_smul, g.map_smul, v_smul_sub]⟩
  smul c f := ⟨fun x => VecSpace.smul c (f x),
    fun x y => by rw [f.map_add, VecSpace.smul_add],
    fun a x => by rw [f.map_smul, ← VecSpace.mul_smul, Field.mul_comm c a, VecSpace.mul_smul]⟩
  add_assoc f g h := by ext x; exact VecSpace.add_assoc _ _ _
  add_comm f g := by ext x; exact VecSpace.add_comm _ _
  zero_add f := by ext x; exact VecSpace.zero_add _
  neg_add_cancel f := by ext x; exact VecSpace.neg_add_cancel _
  sub_eq_add_neg f g := by ext x; exact VecSpace.sub_eq_add_neg _ _
  smul_add c f g := by ext x; exact VecSpace.smul_add _ _ _
  add_smul a b f := by ext x; exact VecSpace.add_smul _ _ _
  mul_smul a b f := by ext x; exact VecSpace.mul_smul _ _ _
  one_smul f := by ext x; exact VecSpace.one_smul _

@[simp] theorem zero_apply (x : V) : (VecSpace.zero K : LinearMap K V W) x = (VecSpace.zero K) := rfl
@[simp] theorem add_apply (f g : LinearMap K V W) (x : V) :
    (VecSpace.add K f g) x = VecSpace.add K (f x) (g x) := rfl
@[simp] theorem neg_apply (f : LinearMap K V W) (x : V) :
    (VecSpace.neg K f) x = VecSpace.neg K (f x) := rfl
@[simp] theorem sub_apply (f g : LinearMap K V W) (x : V) :
    (VecSpace.sub K f g) x = VecSpace.sub K (f x) (g x) := rfl
@[simp] theorem smul_apply (c : K) (f : LinearMap K V W) (x : V) :
    (VecSpace.smul c f) x = VecSpace.smul c (f x) := rfl

/-- Iterate of a linear endomorphism. -/
def iter (f : LinearMap K V V) : Nat → LinearMap K V V
  | 0 => LinearMap.id
  | n + 1 => f.comp (iter f n)

@[simp] theorem iter_zero (f : LinearMap K V V) (x : V) : f.iter 0 x = x := rfl
@[simp] theorem iter_succ (f : LinearMap K V V) (n : Nat) (x : V) :
    f.iter (n + 1) x = f (f.iter n x) := rfl

theorem iter_succ_comm (f : LinearMap K V V) (n : Nat) (x : V) :
    f.iter (n + 1) x = f.iter n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, ← iter_succ]

theorem iter_add (f : LinearMap K V V) (m n : Nat) (x : V) :
    f.iter (m + n) x = f.iter m (f.iter n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add, iter_succ, iter_succ, ih]

end LinearMap

/-- Linear subspaces of `V`. -/
structure Subspace (K : Type u) [Field K] (V : Type v) [VecSpace K V] where
  mem : V → Prop
  zero_mem : mem (VecSpace.zero K)
  add_mem : ∀ {x y}, mem x → mem y → mem (VecSpace.add K x y)
  smul_mem : ∀ (c : K) {x}, mem x → mem (VecSpace.smul c x)

namespace Subspace

variable {K : Type u} [Field K] {V : Type v} [VecSpace K V]

@[ext]
theorem ext {S T : Subspace K V} (h : ∀ x, S.mem x ↔ T.mem x) : S = T := by
  cases S with
  | mk m1 _ _ _ =>
    cases T with
    | mk m2 _ _ _ =>
      have hm : m1 = m2 := funext fun x => propext (h x)
      subst hm
      rfl

theorem neg_mem (S : Subspace K V) {x : V} (hx : S.mem x) : S.mem (VecSpace.neg K x) := by
  have h := S.smul_mem (Field.neg Field.one) hx
  rw [v_neg_smul, VecSpace.one_smul] at h
  exact h

theorem sub_mem (S : Subspace K V) {x y : V} (hx : S.mem x) (hy : S.mem y) :
    S.mem (VecSpace.sub K x y) := by
  rw [VecSpace.sub_eq_add_neg]
  exact S.add_mem hx (S.neg_mem hy)

/-- Adjoin a vector `w` to a subspace `S`: `S + K • w`. -/
def adjoin (S : Subspace K V) (w : V) : Subspace K V where
  mem z := ∃ x : V, ∃ c : K, S.mem x ∧ z = VecSpace.add K x (VecSpace.smul c w)
  zero_mem := ⟨(VecSpace.zero K), Field.zero, S.zero_mem, by
    rw [v_zero_smul, VecSpace.zero_add]⟩
  add_mem := by
    intro a b ⟨x₁, c₁, hx₁, ha⟩ ⟨x₂, c₂, hx₂, hb⟩
    subst ha; subst hb
    refine ⟨VecSpace.add K x₁ x₂, Field.add c₁ c₂, S.add_mem hx₁ hx₂, ?_⟩
    rw [VecSpace.add_smul, VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.smul c₁ w),
        VecSpace.add_comm (VecSpace.smul c₁ w) x₂, VecSpace.add_assoc x₂,
        ← VecSpace.add_assoc x₁]
  smul_mem := by
    intro a z ⟨x, c, hx, hz⟩
    subst hz
    refine ⟨VecSpace.smul a x, Field.mul a c, S.smul_mem a hx, ?_⟩
    rw [VecSpace.smul_add, VecSpace.mul_smul]

theorem le_adjoin (S : Subspace K V) (w : V) {x : V} (hx : S.mem x) :
    (S.adjoin w).mem x :=
  ⟨x, Field.zero, hx, by rw [v_zero_smul, v_add_zero]⟩

theorem mem_adjoin_self (S : Subspace K V) (w : V) : (S.adjoin w).mem w :=
  ⟨(VecSpace.zero K), Field.one, S.zero_mem, by rw [VecSpace.zero_add, VecSpace.one_smul]⟩

theorem adjoin_unique (S : Subspace K V) {w : V} (hw : ¬ S.mem w)
    {x₁ x₂ : V} {c₁ c₂ : K} (hx₁ : S.mem x₁) (hx₂ : S.mem x₂)
    (heq : VecSpace.add K x₁ (VecSpace.smul c₁ w) = VecSpace.add K x₂ (VecSpace.smul c₂ w)) :
    c₁ = c₂ ∧ x₁ = x₂ := by
  have hdiff : VecSpace.smul (Field.sub c₁ c₂) w = VecSpace.sub K x₂ x₁ := by
    rw [v_sub_smul, VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg]
    have h1 : VecSpace.add K (VecSpace.add K x₁ (VecSpace.smul c₁ w))
        (VecSpace.add K (VecSpace.neg K x₁) (VecSpace.neg K (VecSpace.smul c₂ w))) =
      VecSpace.add K (VecSpace.add K x₂ (VecSpace.smul c₂ w))
        (VecSpace.add K (VecSpace.neg K x₁) (VecSpace.neg K (VecSpace.smul c₂ w))) := by rw [heq]
    -- Simplify LHS to c₁•w - c₂•w and RHS to x₂ - x₁
    have hlhs : VecSpace.add K (VecSpace.add K x₁ (VecSpace.smul c₁ w))
        (VecSpace.add K (VecSpace.neg K x₁) (VecSpace.neg K (VecSpace.smul c₂ w))) =
      VecSpace.add K (VecSpace.smul c₁ w) (VecSpace.neg K (VecSpace.smul c₂ w)) := by
      calc
        VecSpace.add K (VecSpace.add K x₁ (VecSpace.smul c₁ w))
            (VecSpace.add K (VecSpace.neg K x₁) (VecSpace.neg K (VecSpace.smul c₂ w)))
          = VecSpace.add K (VecSpace.add K x₁ (VecSpace.neg K x₁))
              (VecSpace.add K (VecSpace.smul c₁ w) (VecSpace.neg K (VecSpace.smul c₂ w))) := by
              rw [VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.smul c₁ w),
                  VecSpace.add_comm (VecSpace.smul c₁ w) (VecSpace.neg K x₁),
                  VecSpace.add_assoc (VecSpace.neg K x₁), ← VecSpace.add_assoc x₁]
        _ = VecSpace.add K (VecSpace.smul c₁ w) (VecSpace.neg K (VecSpace.smul c₂ w)) := by
              rw [v_add_neg_cancel, VecSpace.zero_add]
    have hrhs : VecSpace.add K (VecSpace.add K x₂ (VecSpace.smul c₂ w))
        (VecSpace.add K (VecSpace.neg K x₁) (VecSpace.neg K (VecSpace.smul c₂ w))) =
      VecSpace.add K x₂ (VecSpace.neg K x₁) := by
      calc
        VecSpace.add K (VecSpace.add K x₂ (VecSpace.smul c₂ w))
            (VecSpace.add K (VecSpace.neg K x₁) (VecSpace.neg K (VecSpace.smul c₂ w)))
          = VecSpace.add K (VecSpace.add K x₂ (VecSpace.neg K x₁))
              (VecSpace.add K (VecSpace.smul c₂ w) (VecSpace.neg K (VecSpace.smul c₂ w))) := by
              rw [VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.smul c₂ w),
                  VecSpace.add_comm (VecSpace.smul c₂ w) (VecSpace.neg K x₁),
                  VecSpace.add_assoc (VecSpace.neg K x₁), ← VecSpace.add_assoc x₂]
        _ = VecSpace.add K x₂ (VecSpace.neg K x₁) := by
              rw [v_add_neg_cancel, v_add_zero]
    rw [hlhs, hrhs] at h1
    exact h1
  have hc : c₁ = c₂ := by
    cases Classical.em (Field.sub c₁ c₂ = Field.zero) with
    | inl h0 =>
      have h1 : Field.add (Field.sub c₁ c₂) c₂ = Field.add Field.zero c₂ := by rw [h0]
      rw [Field.sub_eq_add_neg, Field.add_assoc, Field.neg_add_cancel, f_add_zero, Field.zero_add] at h1
      exact h1
    | inr hne =>
      exfalso
      apply hw
      have hw1 : w = VecSpace.smul (Field.inv (Field.sub c₁ c₂)) (VecSpace.sub K x₂ x₁) := by
        rw [← hdiff, ← VecSpace.mul_smul, f_inv_mul_cancel hne, VecSpace.one_smul]
      rw [hw1]
      exact S.smul_mem _ (S.sub_mem hx₂ hx₁)
  refine ⟨hc, ?_⟩
  subst hc
  have heq' : VecSpace.add K x₁ (VecSpace.smul c₁ w) = VecSpace.add K x₂ (VecSpace.smul c₁ w) := heq
  have h2 := congrArg (fun z => VecSpace.add K z (VecSpace.neg K (VecSpace.smul c₁ w))) heq'
  rw [VecSpace.add_assoc, v_add_neg_cancel, v_add_zero, VecSpace.add_assoc, v_add_neg_cancel, v_add_zero] at h2
  exact h2

end Subspace

-- ============================================================================
-- 3. Zorn's Lemma in Lean 4 Core & Linear Algebra Existence Theorems
-- ============================================================================

section Zorn

structure PartialOrder (α : Type w) where
  le : α → α → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b

def IsChain {α : Type w} (po : PartialOrder α) (c : α → Prop) : Prop :=
  ∀ ⦃x y⦄, c x → c y → po.le x y ∨ po.le y x

/-- Standard Bourbaki/Lewin proof of Zorn's lemma in pure Lean 4 core. -/
theorem zorn_lemma {α : Type w} (po : PartialOrder α)
    (hub : ∀ c : α → Prop, IsChain po c → ∃ u : α, ∀ x, c x → po.le x u) :
    ∃ m : α, ∀ y : α, po.le m y → y = m := by
  -- Suppose for contradiction that no maximal element exists.
  apply Classical.byContradiction; intro hno
  have hstrict : ∀ x : α, ∃ y : α, po.le x y ∧ x ≠ y := by
    intro x
    apply Classical.byContradiction; intro hx
    apply hno
    refine ⟨x, ?_⟩
    intro y hxy
    apply Classical.byContradiction; intro hyx
    exact hx ⟨y, hxy, Ne.symm hyx⟩
  let succ : α → α := fun x => Classical.choose (hstrict x)
  have hsucc_le : ∀ x : α, po.le x (succ x) := fun x => (Classical.choose_spec (hstrict x)).1
  have hsucc_ne : ∀ x : α, x ≠ succ x := fun x => (Classical.choose_spec (hstrict x)).2
  let g : (α → Prop) → α := fun c =>
    if hc : IsChain po c then succ (Classical.choose (hub c hc)) else succ (Classical.choose (hub (fun _ => False) (fun _ _ hx => False.elim hx)))
  have hg_gt : ∀ c : α → Prop, IsChain po c → ∀ x, c x → po.le x (g c) ∧ x ≠ g c := by
    intro c hc x hx
    have hg_eq : g c = succ (Classical.choose (hub c hc)) := by simp [g, hc]
    rw [hg_eq]
    let u := Classical.choose (hub c hc)
    have hu : po.le x u := Classical.choose_spec (hub c hc) x hx
    refine ⟨po.le_trans hu (hsucc_le u), ?_⟩
    intro heq
    apply hsucc_ne u
    apply po.le_antisymm (hsucc_le u)
    rw [← heq]
    exact hu
  let lt : α → α → Prop := fun x y => po.le x y ∧ x ≠ y
  let IsWellOrd (A : α → Prop) : Prop :=
    IsChain po A ∧ ∀ S : α → Prop, (∀ x, S x → A x) → (∃ x, S x) →
      ∃ m, S m ∧ ∀ y, S y → po.le m y
  let Conf (A : α → Prop) : Prop :=
    IsWellOrd A ∧ ∀ x, A x → x = g (fun y => A y ∧ lt y x)
  -- Helper: any two conforming sets are comparable by initial-segment inclusion.
  have conf_cmp : ∀ A B : α → Prop, Conf A → Conf B →
      (∀ x, A x → B x ∧ ∀ y, B y → po.le y x → A y) ∨
      (∀ x, B x → A x ∧ ∀ y, A y → po.le y x → B y) := by
    intro A B ⟨⟨hAch, hAwo⟩, hAg⟩ ⟨⟨hBch, hBwo⟩, hBg⟩
    let I : α → Prop := fun x => A x ∧ B x ∧ ∀ y, (A y ∧ lt y x) ↔ (B y ∧ lt y x)
    have hIA : ∀ x, I x → A x := fun _ h => h.1
    have hIB : ∀ x, I x → B x := fun _ h => h.2.1
    have hI_down_A : ∀ x z, I x → A z → lt z x → I z := by
      intro x z hx hAz hzx
      have hBz : B z := ((hx.2.2 z).mp ⟨hAz, hzx⟩).1
      refine ⟨hAz, hBz, ?_⟩
      intro w
      constructor
      · intro ⟨hAw, hwz⟩
        exact ⟨((hx.2.2 w).mp ⟨hAw, po.le_trans hwz.1 hzx.1, fun hwx => hzx.2 (po.le_antisymm hzx.1 (hwx ▸ hwz.1))⟩).1, hwz⟩
      · intro ⟨hBw, hwz⟩
        exact ⟨((hx.2.2 w).mpr ⟨hBw, po.le_trans hwz.1 hzx.1, fun hwx => hzx.2 (po.le_antisymm hzx.1 (hwx ▸ hwz.1))⟩).1, hwz⟩
    have hI_down_B : ∀ x z, I x → B z → lt z x → I z := by
      intro x z hx hBz hzx
      have hAz : A z := ((hx.2.2 z).mpr ⟨hBz, hzx⟩).1
      exact hI_down_A x z hx hAz hzx
    by_cases hAsub : ∀ x, A x → I x
    · left
      intro x hx
      have hIx := hAsub x hx
      refine ⟨hIx.2.1, ?_⟩
      intro y hBy hyx
      by_cases hyex : y = x
      · rw [hyex]; exact hx
      · exact ((hIx.2.2 y).mpr ⟨hBy, hyx, hyex⟩).1
    · by_cases hBsub : ∀ x, B x → I x
      · right
        intro x hx
        have hIx := hBsub x hx
        refine ⟨hIx.1, ?_⟩
        intro y hAy hyx
        by_cases hyex : y = x
        · rw [hyex]; exact hx
        · exact ((hIx.2.2 y).mp ⟨hAy, hyx, hyex⟩).1
      · exfalso
        have hAne : ∃ x, A x ∧ ¬ I x := by
          apply Classical.byContradiction; intro h; apply hAsub; intro x hx; apply Classical.byContradiction; intro hni; exact h ⟨x, hx, hni⟩
        have hBne : ∃ x, B x ∧ ¬ I x := by
          apply Classical.byContradiction; intro h; apply hBsub; intro x hx; apply Classical.byContradiction; intro hni; exact h ⟨x, hx, hni⟩
        obtain ⟨a, ⟨haA, haNI⟩, haMin⟩ := hAwo (fun x => A x ∧ ¬ I x) (fun _ h => h.1) hAne
        obtain ⟨b, ⟨hbB, hbNI⟩, hbMin⟩ := hBwo (fun x => B x ∧ ¬ I x) (fun _ h => h.1) hBne
        have segA : (fun y => A y ∧ lt y a) = I := by
          funext y; apply propext; constructor
          · intro ⟨hyA, hya⟩
            apply Classical.byContradiction; intro hyNI
            exact hya.2 (po.le_antisymm hya.1 (haMin y ⟨hyA, hyNI⟩))
          · intro hyI
            refine ⟨hyI.1, ?_⟩
            rcases hAch hyI.1 haA with hya | hay
            · exact ⟨hya, fun heq => haNI (by rw [← heq]; exact hyI)⟩
            · exact absurd (hI_down_A y a hyI haA ⟨hay, fun heq => haNI (by rw [heq]; exact hyI)⟩) haNI
        have segB : (fun y => B y ∧ lt y b) = I := by
          funext y; apply propext; constructor
          · intro ⟨hyB, hyb⟩
            apply Classical.byContradiction; intro hyNI
            exact hyb.2 (po.le_antisymm hyb.1 (hbMin y ⟨hyB, hyNI⟩))
          · intro hyI
            refine ⟨hyI.2.1, ?_⟩
            rcases hBch hyI.2.1 hbB with hyb | hby
            · exact ⟨hyb, fun heq => hbNI (by rw [← heq]; exact hyI)⟩
            · exact absurd (hI_down_B y b hyI hbB ⟨hby, fun heq => hbNI (by rw [heq]; exact hyI)⟩) hbNI
        have haeq : a = g I := by rw [← segA]; exact hAg a haA
        have hbeq : b = g I := by rw [← segB]; exact hBg b hbB
        have hab : a = b := haeq.trans hbeq.symm
        apply haNI
        refine ⟨haA, by rw [hab]; exact hbB, ?_⟩
        intro y
        have h1 : (A y ∧ lt y a) ↔ I y := iff_of_eq (congrFun segA y)
        have h2 : (B y ∧ lt y a) ↔ I y := by rw [hab]; exact iff_of_eq (congrFun segB y)
        exact h1.trans h2.symm
  -- Union M of all conforming sets.
  let M : α → Prop := fun x => ∃ A, Conf A ∧ A x
  have hM_ch : IsChain po M := by
    intro x y ⟨A, hA, hxA⟩ ⟨B, hB, hyB⟩
    rcases conf_cmp A B hA hB with hAB | hBA
    · exact hB.1.1 (hAB x hxA).1 hyB
    · exact hA.1.1 hxA (hBA y hyB).1
  have hM_wo : IsWellOrd M := by
    refine ⟨hM_ch, ?_⟩
    intro S hSM ⟨x₀, hx₀S⟩
    obtain ⟨A, hA, hx₀A⟩ := hSM x₀ hx₀S
    obtain ⟨m, ⟨hmS, hmA⟩, hmMin⟩ := hA.1.2 (fun y => S y ∧ A y) (fun _ h => h.2) ⟨x₀, hx₀S, hx₀A⟩
    refine ⟨m, hmS, ?_⟩
    intro y hyS
    obtain ⟨B, hB, hyB⟩ := hSM y hyS
    rcases conf_cmp A B hA hB with hAB | hBA
    · by_cases hyA : A y
      · exact hmMin y ⟨hyS, hyA⟩
      · rcases hB.1.1 (hAB m hmA).1 hyB with hmy | hym
        · exact hmy
        · exact absurd ((hAB m hmA).2 y hyB hym) hyA
    · exact hmMin y ⟨hyS, (hBA y hyB).1⟩
  have hM_g : ∀ x, M x → x = g (fun y => M y ∧ lt y x) := by
    intro x ⟨A, hA, hxA⟩
    have hseg : (fun y => M y ∧ lt y x) = (fun y => A y ∧ lt y x) := by
      funext y; apply propext; constructor
      · intro ⟨⟨B, hB, hyB⟩, hyx⟩
        refine ⟨?_, hyx⟩
        rcases conf_cmp A B hA hB with hAB | hBA
        · exact (hAB x hxA).2 y hyB hyx.1
        · exact (hBA y hyB).1
      · intro ⟨hyA, hyx⟩
        exact ⟨⟨A, hA, hyA⟩, hyx⟩
    rw [hseg]
    exact hA.2 x hxA
  have hM_conf : Conf M := ⟨hM_wo, hM_g⟩
  -- Extend M by `g M`.
  let m0 := g M
  have hm0_gt : ∀ y, M y → lt y m0 := fun y hy => hg_gt M hM_ch y hy
  let M' : α → Prop := fun x => M x ∨ x = m0
  have hM'_ch : IsChain po M' := by
    intro x y hx hy
    rcases hx with hxM | rfl
    · rcases hy with hyM | rfl
      · exact hM_ch hxM hyM
      · exact Or.inl (hm0_gt x hxM).1
    · rcases hy with hyM | rfl
      · exact Or.inr (hm0_gt y hyM).1
      · exact Or.inl (po.le_refl m0)
  have hM'_wo : IsWellOrd M' := by
    refine ⟨hM'_ch, ?_⟩
    intro S hSM' ⟨x₀, hx₀S⟩
    by_cases hne : ∃ z, S z ∧ M z
    · obtain ⟨m, ⟨hmS, hmM⟩, hmMin⟩ := hM_wo.2 (fun z => S z ∧ M z) (fun _ h => h.2) hne
      refine ⟨m, hmS, ?_⟩
      intro y hyS
      rcases hSM' y hyS with hyM | rfl
      · exact hmMin y ⟨hyS, hyM⟩
      · exact (hm0_gt m hmM).1
    · refine ⟨m0, ?_, ?_⟩
      · cases hSM' x₀ hx₀S with
        | inl hx₀M => exact absurd ⟨x₀, hx₀S, hx₀M⟩ hne
        | inr hx₀eq => rw [← hx₀eq]; exact hx₀S
      · intro y hyS
        cases hSM' y hyS with
        | inl hyM => exact absurd ⟨y, hyS, hyM⟩ hne
        | inr hyeq => rw [hyeq]; exact po.le_refl m0
  have hM'_g : ∀ x, M' x → x = g (fun y => M' y ∧ lt y x) := by
    intro x hx
    rcases hx with hxM | rfl
    · have hseg : (fun y => M' y ∧ lt y x) = (fun y => M y ∧ lt y x) := by
        funext y; apply propext; constructor
        · intro ⟨hyM', hyx⟩
          rcases hyM' with hyM | rfl
          · exact ⟨hyM, hyx⟩
          · exfalso
            have h1 := hm0_gt x hxM
            exact h1.2 (po.le_antisymm h1.1 hyx.1)
        · intro ⟨hyM, hyx⟩
          exact ⟨Or.inl hyM, hyx⟩
      rw [hseg]
      exact hM_g x hxM
    · have hseg : (fun y => M' y ∧ lt y m0) = M := by
        funext y; apply propext; constructor
        · intro ⟨hyM', hym0⟩
          rcases hyM' with hyM | rfl
          · exact hyM
          · exact absurd rfl hym0.2
        · intro hyM
          exact ⟨Or.inl hyM, hm0_gt y hyM⟩
      rw [hseg]
  have hM'_conf : Conf M' := ⟨hM'_wo, hM'_g⟩
  have hm0_in_M : M m0 := ⟨M', hM'_conf, Or.inr rfl⟩
  exact (hm0_gt m0 hm0_in_M).2 rfl

end Zorn

section LinearExistence

variable {K : Type u} [Field K]

/-- Partial linear functional separating `e₀` from `R`, forced `0` outside `dom`. -/
private structure PartialFunc (K : Type u) [Field K] (V : Type v) [VecSpace K V]
    (R : Subspace K V) (e0 : V) where
  dom : Subspace K V
  fn : V → K
  fn_add : ∀ x y, dom.mem x → dom.mem y → fn (VecSpace.add K x y) = Field.add (fn x) (fn y)
  fn_smul : ∀ c x, dom.mem x → fn (VecSpace.smul c x) = Field.mul c (fn x)
  fn_outside : ∀ x, ¬ dom.mem x → fn x = Field.zero
  R_le : ∀ v, R.mem v → dom.mem v ∧ fn v = Field.zero
  e0_mem : dom.mem e0
  e0_val : fn e0 = Field.one

private def pfOrder (K : Type u) [Field K] (V : Type v) [VecSpace K V]
    (R : Subspace K V) (e0 : V) : PartialOrder (PartialFunc K V R e0) where
  le p q := ∀ x, p.dom.mem x → q.dom.mem x ∧ q.fn x = p.fn x
  le_refl p _ hx := ⟨hx, rfl⟩
  le_trans hpq hqr x hx :=
    let ⟨hqx, hqeq⟩ := hpq x hx
    let ⟨hrx, hreq⟩ := hqr x hqx
    ⟨hrx, hreq.trans hqeq⟩
  le_antisymm {p q} hpq hqp := by
    have hdom : p.dom = q.dom := Subspace.ext fun x =>
      ⟨fun hx => (hpq x hx).1, fun hx => (hqp x hx).1⟩
    have hfn : p.fn = q.fn := by
      funext x
      by_cases hx : p.dom.mem x
      · exact (hpq x hx).2.symm
      · have hqx : ¬ q.dom.mem x := by rw [← hdom]; exact hx
        rw [p.fn_outside x hx, q.fn_outside x hqx]
    cases p; cases q
    dsimp at hdom hfn
    subst hdom; subst hfn
    rfl

/-- Hahn–Banach / linear functional extension in pure Lean 4 core:
    for any subspace `R` and `e₀ ∉ R`, there is `ε : V →ₗ[K] K` with `ε e₀ = 1` and `ε|_R = 0`. -/
theorem exists_linear_functional_separating {V : Type v} [VecSpace K V]
    (R : Subspace K V) (e0 : V) (he0 : ¬ R.mem e0) :
    ∃ ε : LinearMap K V K, ε e0 = Field.one ∧ ∀ v, R.mem v → ε v = Field.zero := by
  let baseDom := R.adjoin e0
  let baseCoeff : V → K := fun z =>
    if hz : baseDom.mem z then Classical.choose (Classical.choose_spec hz) else Field.zero
  have baseCoeff_eq : ∀ r c, R.mem r →
      baseCoeff (VecSpace.add K r (VecSpace.smul c e0)) = c := by
    intro r c hr
    have hz : baseDom.mem (VecSpace.add K r (VecSpace.smul c e0)) := ⟨r, c, hr, rfl⟩
    dsimp [baseCoeff]
    split
    · rename_i hz'
      let r' := Classical.choose hz'
      let hspec := Classical.choose_spec hz'
      obtain ⟨hr', heq⟩ := Classical.choose_spec hspec
      exact (R.adjoin_unique he0 hr' hr heq.symm).1
    · exact absurd hz ‹_›
  let p0 : PartialFunc K V R e0 := {
    dom := baseDom
    fn := baseCoeff
    fn_add := by
      intro x y ⟨r1, c1, hr1, hx⟩ ⟨r2, c2, hr2, hy⟩
      subst hx; subst hy
      have hxy : VecSpace.add K (VecSpace.add K r1 (VecSpace.smul c1 e0))
          (VecSpace.add K r2 (VecSpace.smul c2 e0)) =
        VecSpace.add K (VecSpace.add K r1 r2) (VecSpace.smul (Field.add c1 c2) e0) := by
        rw [VecSpace.add_smul, VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.smul c1 e0),
            VecSpace.add_comm (VecSpace.smul c1 e0) r2, VecSpace.add_assoc r2, ← VecSpace.add_assoc r1]
      rw [hxy, baseCoeff_eq _ _ (R.add_mem hr1 hr2), baseCoeff_eq _ _ hr1, baseCoeff_eq _ _ hr2]
    fn_smul := by
      intro a x ⟨r, c, hr, hx⟩
      subst hx
      have hax : VecSpace.smul a (VecSpace.add K r (VecSpace.smul c e0)) =
        VecSpace.add K (VecSpace.smul a r) (VecSpace.smul (Field.mul a c) e0) := by
        rw [VecSpace.smul_add, VecSpace.mul_smul]
      rw [hax, baseCoeff_eq _ _ (R.smul_mem a hr), baseCoeff_eq _ _ hr]
    fn_outside := fun x hx => by simp [baseCoeff, hx]
    R_le := fun v hv => ⟨R.le_adjoin e0 hv, by
      have hv0 : v = VecSpace.add K v (VecSpace.smul (Field.zero : K) e0) := by
        rw [v_zero_smul, v_add_zero]
      rw [hv0, baseCoeff_eq v (Field.zero : K) hv]⟩
    e0_mem := R.mem_adjoin_self e0
    e0_val := by
      have he0' : e0 = VecSpace.add K (VecSpace.zero K) (VecSpace.smul (Field.one : K) e0) := by
        rw [VecSpace.zero_add, VecSpace.one_smul]
      rw [he0', baseCoeff_eq (VecSpace.zero K) (Field.one : K) R.zero_mem]
  }
  let po := pfOrder K V R e0
  have hub : ∀ c : PartialFunc K V R e0 → Prop, IsChain po c →
      ∃ u, ∀ p, c p → po.le p u := by
    intro c hc
    by_cases hne : ∃ p, c p
    · let uDom : Subspace K V := {
        mem := fun x => ∃ p, c p ∧ p.dom.mem x
        zero_mem := let ⟨p, hp⟩ := hne; ⟨p, hp, p.dom.zero_mem⟩
        add_mem := by
          intro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
          rcases hc hp hq with hpq | hqp
          · exact ⟨q, hq, q.dom.add_mem (hpq x hpx).1 hqy⟩
          · exact ⟨p, hp, p.dom.add_mem hpx (hqp y hqy).1⟩
        smul_mem := by
          intro a x ⟨p, hp, hpx⟩
          exact ⟨p, hp, p.dom.smul_mem a hpx⟩
      }
      let uFn : V → K := fun x =>
        if hx : uDom.mem x then (Classical.choose hx).fn x else Field.zero
      have huFn_eq : ∀ p, c p → ∀ x, p.dom.mem x → uFn x = p.fn x := by
        intro p hp x hpx
        have hux : uDom.mem x := ⟨p, hp, hpx⟩
        dsimp [uFn]
        split
        · rename_i hux'
          let q := Classical.choose hux'
          obtain ⟨hq, hqx⟩ := Classical.choose_spec hux'
          rcases hc hq hp with hqp | hpq
          · exact (hqp x hqx).2.symm
          · exact (hpq x hpx).2
        · exact absurd hux ‹_›
      let ⟨p_any, hp_any⟩ := hne
      let u : PartialFunc K V R e0 := {
        dom := uDom
        fn := uFn
        fn_add := by
          intro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
          rcases hc hp hq with hpq | hqp
          · have hqx := (hpq x hpx).1
            rw [huFn_eq q hq _ (q.dom.add_mem hqx hqy), huFn_eq q hq x hqx, huFn_eq q hq y hqy]
            exact q.fn_add x y hqx hqy
          · have hpy := (hqp y hqy).1
            rw [huFn_eq p hp _ (p.dom.add_mem hpx hpy), huFn_eq p hp x hpx, huFn_eq p hp y hpy]
            exact p.fn_add x y hpx hpy
        fn_smul := by
          intro a x ⟨p, hp, hpx⟩
          rw [huFn_eq p hp _ (p.dom.smul_mem a hpx), huFn_eq p hp x hpx]
          exact p.fn_smul a x hpx
        fn_outside := fun x hx => by simp [uFn, hx]
        R_le := fun v hv =>
          let ⟨hpv, hp0⟩ := p_any.R_le v hv
          ⟨⟨p_any, hp_any, hpv⟩, (huFn_eq p_any hp_any v hpv).trans hp0⟩
        e0_mem := ⟨p_any, hp_any, p_any.e0_mem⟩
        e0_val := (huFn_eq p_any hp_any e0 p_any.e0_mem).trans p_any.e0_val
      }
      exact ⟨u, fun p hp x hpx => ⟨⟨p, hp, hpx⟩, huFn_eq p hp x hpx⟩⟩
    · refine ⟨p0, fun p hp => ?_⟩
      exact absurd ⟨p, hp⟩ hne
  obtain ⟨m, hm_max⟩ := zorn_lemma po hub
  have hm_full : ∀ w : V, m.dom.mem w := by
    intro w
    apply Classical.byContradiction; intro hnw
    let extDom := m.dom.adjoin w
    let extFn : V → K := fun z =>
      if hz : extDom.mem z then m.fn (Classical.choose hz) else Field.zero
    have hextFn_eq : ∀ x (c : K), m.dom.mem x →
        extFn (VecSpace.add K x (VecSpace.smul c w)) = m.fn x := by
      intro x c hx
      have hz : extDom.mem (VecSpace.add K x (VecSpace.smul c w)) := ⟨x, c, hx, rfl⟩
      dsimp [extFn]
      split
      · rename_i hz'
        let x' := Classical.choose hz'
        let hspec := Classical.choose_spec hz'
        obtain ⟨hx', heq⟩ := Classical.choose_spec hspec
        rw [(m.dom.adjoin_unique hnw hx' hx heq.symm).2]
      · exact absurd hz ‹_›
    let m' : PartialFunc K V R e0 := {
      dom := extDom
      fn := extFn
      fn_add := by
        intro a b ⟨x1, c1, hx1, ha⟩ ⟨x2, c2, hx2, hb⟩
        subst ha; subst hb
        have hab : VecSpace.add K (VecSpace.add K x1 (VecSpace.smul c1 w))
            (VecSpace.add K x2 (VecSpace.smul c2 w)) =
          VecSpace.add K (VecSpace.add K x1 x2) (VecSpace.smul (Field.add c1 c2) w) := by
          rw [VecSpace.add_smul, VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.smul c1 w),
              VecSpace.add_comm (VecSpace.smul c1 w) x2, VecSpace.add_assoc x2, ← VecSpace.add_assoc x1]
        rw [hab, hextFn_eq _ _ (m.dom.add_mem hx1 hx2), hextFn_eq _ _ hx1, hextFn_eq _ _ hx2]
        exact m.fn_add x1 x2 hx1 hx2
      fn_smul := by
        intro a z ⟨x, c, hx, hz⟩
        subst hz
        have haz : VecSpace.smul a (VecSpace.add K x (VecSpace.smul c w)) =
          VecSpace.add K (VecSpace.smul a x) (VecSpace.smul (Field.mul a c) w) := by
          rw [VecSpace.smul_add, VecSpace.mul_smul]
        rw [haz, hextFn_eq _ _ (m.dom.smul_mem a hx), hextFn_eq _ _ hx]
        exact m.fn_smul a x hx
      fn_outside := fun z hz => by simp [extFn, hz]
      R_le := fun v hv =>
        let ⟨hmv, hm0⟩ := m.R_le v hv
        ⟨m.dom.le_adjoin w hmv, by
          have hv0 : v = VecSpace.add K v (VecSpace.smul (Field.zero : K) w) := by rw [v_zero_smul, v_add_zero]
          rw [hv0]
          exact (hextFn_eq v (Field.zero : K) hmv).trans hm0⟩
      e0_mem := m.dom.le_adjoin w m.e0_mem
      e0_val := by
        have he0' : e0 = VecSpace.add K e0 (VecSpace.smul (Field.zero : K) w) := by rw [v_zero_smul, v_add_zero]
        rw [he0']
        exact (hextFn_eq e0 (Field.zero : K) m.e0_mem).trans m.e0_val
    }
    have hle : po.le m m' := by
      intro x hx
      refine ⟨m.dom.le_adjoin w hx, ?_⟩
      have hx0 : x = VecSpace.add K x (VecSpace.smul (Field.zero : K) w) := by rw [v_zero_smul, v_add_zero]
      exact (congrArg extFn hx0).trans (hextFn_eq x (Field.zero : K) hx)
    have hmeq : m' = m := hm_max m' hle
    apply hnw
    rw [← hmeq]
    exact m.dom.mem_adjoin_self w
  refine ⟨⟨m.fn, fun x y => m.fn_add x y (hm_full x) (hm_full y),
    fun c x => m.fn_smul c x (hm_full x)⟩, m.e0_val, fun v hv => (m.R_le v hv).2⟩

/-- Partial linear section of `D : V →ₗ[K] W`, forced `0` outside `dom`. -/
private structure PartialSec (K : Type u) [Field K] (V : Type v) (W : Type w)
    [VecSpace K V] [VecSpace K W] (D : LinearMap K V W) where
  dom : Subspace K W
  fn : W → V
  fn_add : ∀ x y, dom.mem x → dom.mem y → fn (VecSpace.add K x y) = VecSpace.add K (fn x) (fn y)
  fn_smul : ∀ (c : K) (x : W), dom.mem x → fn (VecSpace.smul c x) = VecSpace.smul c (fn x)
  fn_outside : ∀ x, ¬ dom.mem x → fn x = (VecSpace.zero K)
  is_sec : ∀ w, dom.mem w → D (fn w) = w

private def psOrder (K : Type u) [Field K] (V : Type v) (W : Type w)
    [VecSpace K V] [VecSpace K W] (D : LinearMap K V W) : PartialOrder (PartialSec K V W D) where
  le p q := ∀ w, p.dom.mem w → q.dom.mem w ∧ q.fn w = p.fn w
  le_refl p _ hw := ⟨hw, rfl⟩
  le_trans hpq hqr w hw :=
    let ⟨hqw, hqeq⟩ := hpq w hw
    let ⟨hrw, hreq⟩ := hqr w hqw
    ⟨hrw, hreq.trans hqeq⟩
  le_antisymm {p q} hpq hqp := by
    have hdom : p.dom = q.dom := Subspace.ext fun w =>
      ⟨fun hw => (hpq w hw).1, fun hw => (hqp w hw).1⟩
    have hfn : p.fn = q.fn := by
      funext w
      by_cases hw : p.dom.mem w
      · exact (hpq w hw).2.symm
      · have hqw : ¬ q.dom.mem w := by rw [← hdom]; exact hw
        rw [p.fn_outside w hw, q.fn_outside w hqw]
    cases p; cases q
    dsimp at hdom hfn
    subst hdom; subst hfn
    rfl

/-- Every surjective linear map between arbitrary vector spaces admits a linear right inverse. -/
theorem exists_linear_right_inverse {V : Type v} {W : Type w} [VecSpace K V] [VecSpace K W]
    (D : LinearMap K V W) (hsurj : ∀ w : W, ∃ v : V, D v = w) :
    ∃ U : LinearMap K W V, ∀ w : W, D (U w) = w := by
  let p0 : PartialSec K V W D := {
    dom := {
      mem := fun w => w = (VecSpace.zero K)
      zero_mem := rfl
      add_mem := by intro x y hx hy; subst hx; subst hy; exact VecSpace.zero_add (VecSpace.zero K)
      smul_mem := by intro c x hx; subst hx; exact v_smul_zero c
    }
    fn := fun _ => (VecSpace.zero K)
    fn_add := fun _ _ _ _ => (VecSpace.zero_add (VecSpace.zero K)).symm
    fn_smul := fun c _ _ => (v_smul_zero c).symm
    fn_outside := fun _ _ => rfl
    is_sec := fun w hw => by subst hw; exact D.map_zero
  }
  let po := psOrder K V W D
  have hub : ∀ c : PartialSec K V W D → Prop, IsChain po c →
      ∃ u, ∀ p, c p → po.le p u := by
    intro c hc
    by_cases hne : ∃ p, c p
    · let uDom : Subspace K W := {
        mem := fun w => ∃ p, c p ∧ p.dom.mem w
        zero_mem := let ⟨p, hp⟩ := hne; ⟨p, hp, p.dom.zero_mem⟩
        add_mem := by
          intro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
          rcases hc hp hq with hpq | hqp
          · exact ⟨q, hq, q.dom.add_mem (hpq x hpx).1 hqy⟩
          · exact ⟨p, hp, p.dom.add_mem hpx (hqp y hqy).1⟩
        smul_mem := by
          intro a x ⟨p, hp, hpx⟩
          exact ⟨p, hp, p.dom.smul_mem a hpx⟩
      }
      let uFn : W → V := fun w =>
        if hw : uDom.mem w then (Classical.choose hw).fn w else (VecSpace.zero K)
      have huFn_eq : ∀ p, c p → ∀ w, p.dom.mem w → uFn w = p.fn w := by
        intro p hp w hpw
        have huw : uDom.mem w := ⟨p, hp, hpw⟩
        dsimp [uFn]
        split
        · rename_i huw'
          let q := Classical.choose huw'
          obtain ⟨hq, hqw⟩ := Classical.choose_spec huw'
          rcases hc hq hp with hqp | hpq
          · exact (hqp w hqw).2.symm
          · exact (hpq w hpw).2
        · exact absurd huw ‹_›
      let u : PartialSec K V W D := {
        dom := uDom
        fn := uFn
        fn_add := by
          intro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
          rcases hc hp hq with hpq | hqp
          · have hqx := (hpq x hpx).1
            rw [huFn_eq q hq _ (q.dom.add_mem hqx hqy), huFn_eq q hq x hqx, huFn_eq q hq y hqy]
            exact q.fn_add x y hqx hqy
          · have hpy := (hqp y hqy).1
            rw [huFn_eq p hp _ (p.dom.add_mem hpx hpy), huFn_eq p hp x hpx, huFn_eq p hp y hpy]
            exact p.fn_add x y hpx hpy
        fn_smul := by
          intro a x ⟨p, hp, hpx⟩
          rw [huFn_eq p hp _ (p.dom.smul_mem a hpx), huFn_eq p hp x hpx]
          exact p.fn_smul a x hpx
        fn_outside := fun w hw => by simp [uFn, hw]
        is_sec := fun w ⟨p, hp, hpw⟩ => by
          rw [huFn_eq p hp w hpw]
          exact p.is_sec w hpw
      }
      exact ⟨u, fun p hp w hpw => ⟨⟨p, hp, hpw⟩, huFn_eq p hp w hpw⟩⟩
    · refine ⟨p0, fun p hp => ?_⟩
      exact absurd ⟨p, hp⟩ hne
  obtain ⟨m, hm_max⟩ := zorn_lemma po hub
  have hm_full : ∀ w : W, m.dom.mem w := by
    intro w0
    apply Classical.byContradiction; intro hnw
    obtain ⟨v0, hv0⟩ := hsurj w0
    let extDom := m.dom.adjoin w0
    let extFn : W → V := fun z =>
      if hz : extDom.mem z then
        VecSpace.add K (m.fn (Classical.choose hz))
          (VecSpace.smul (Classical.choose (Classical.choose_spec hz)) v0)
      else (VecSpace.zero K)
    have hextFn_eq : ∀ x (c : K), m.dom.mem x →
        extFn (VecSpace.add K x (VecSpace.smul c w0)) =
          VecSpace.add K (m.fn x) (VecSpace.smul c v0) := by
      intro x c hx
      have hz : extDom.mem (VecSpace.add K x (VecSpace.smul c w0)) := ⟨x, c, hx, rfl⟩
      dsimp [extFn]
      split
      · rename_i hz'
        let x' := Classical.choose hz'
        let hspec := Classical.choose_spec hz'
        obtain ⟨hx', heq⟩ := Classical.choose_spec hspec
        obtain ⟨hc, hx_eq⟩ := m.dom.adjoin_unique hnw hx' hx heq.symm
        rw [hc, hx_eq]
      · exact absurd hz ‹_›
    let m' : PartialSec K V W D := {
      dom := extDom
      fn := extFn
      fn_add := by
        intro a b ⟨x1, c1, hx1, ha⟩ ⟨x2, c2, hx2, hb⟩
        subst ha; subst hb
        have hab : VecSpace.add K (VecSpace.add K x1 (VecSpace.smul c1 w0))
            (VecSpace.add K x2 (VecSpace.smul c2 w0)) =
          VecSpace.add K (VecSpace.add K x1 x2) (VecSpace.smul (Field.add c1 c2) w0) := by
          rw [VecSpace.add_smul, VecSpace.add_assoc, ← VecSpace.add_assoc (VecSpace.smul c1 w0),
              VecSpace.add_comm (VecSpace.smul c1 w0) x2, VecSpace.add_assoc x2, ← VecSpace.add_assoc x1]
        rw [hab, hextFn_eq _ _ (m.dom.add_mem hx1 hx2), hextFn_eq _ _ hx1, hextFn_eq _ _ hx2,
            m.fn_add x1 x2 hx1 hx2, VecSpace.add_smul]
        rw [VecSpace.add_assoc (K := K) (m.fn x1) (m.fn x2),
            ← VecSpace.add_assoc (K := K) (m.fn x2) (VecSpace.smul c1 v0) (VecSpace.smul c2 v0),
            VecSpace.add_comm (K := K) (m.fn x2) (VecSpace.smul c1 v0),
            VecSpace.add_assoc (K := K) (VecSpace.smul c1 v0) (m.fn x2) (VecSpace.smul c2 v0),
            ← VecSpace.add_assoc (K := K) (m.fn x1) (VecSpace.smul c1 v0)]
      fn_smul := by
        intro a z ⟨x, c, hx, hz⟩
        subst hz
        have haz : VecSpace.smul a (VecSpace.add K x (VecSpace.smul c w0)) =
          VecSpace.add K (VecSpace.smul a x) (VecSpace.smul (Field.mul a c) w0) := by
          rw [VecSpace.smul_add, VecSpace.mul_smul]
        rw [haz, hextFn_eq _ _ (m.dom.smul_mem a hx), hextFn_eq _ _ hx,
            m.fn_smul a x hx, VecSpace.smul_add, VecSpace.mul_smul]
      fn_outside := fun z hz => by simp [extFn, hz]
      is_sec := fun z ⟨x, c, hx, hzx⟩ => by
        subst hzx
        rw [hextFn_eq x c hx, D.map_add, D.map_smul, m.is_sec x hx, hv0]
    }
    have hle : po.le m m' := by
      intro w hw
      refine ⟨m.dom.le_adjoin w0 hw, ?_⟩
      have hw' : w = VecSpace.add K w (VecSpace.smul (Field.zero : K) w0) := by rw [v_zero_smul, v_add_zero]
      exact (congrArg extFn hw').trans ((hextFn_eq w (Field.zero : K) hw).trans (by rw [v_zero_smul, v_add_zero]))
    have hmeq : m' = m := hm_max m' hle
    apply hnw
    rw [← hmeq]
    exact m.dom.mem_adjoin_self w0
  refine ⟨⟨m.fn, fun x y => m.fn_add x y (hm_full x) (hm_full y),
    fun c x => m.fn_smul c x (hm_full x)⟩, fun w => m.is_sec w (hm_full w)⟩

end LinearExistence

-- ============================================================================
-- 4. Graded Direct Sum ⨁_{n : Nat} V_n and Degree-(-1) Operators
-- ============================================================================

section FinSum

/-- Finite sum `∑_{i=0}^{N-1} f i` in any vector space over `K`. -/
def finSum (K : Type u) [Field K] {W : Type w} [VecSpace K W] (f : Nat → W) : Nat → W
  | 0 => (VecSpace.zero K)
  | N + 1 => VecSpace.add K (finSum K f N) (f N)

theorem finSum_add (K : Type u) [Field K] {W : Type w} [VecSpace K W] (f g : Nat → W) (N : Nat) :
    finSum K (fun i => VecSpace.add K (f i) (g i)) N = VecSpace.add K (finSum K f N) (finSum K g N) := by
  induction N with
  | zero => exact (VecSpace.zero_add (VecSpace.zero K : W)).symm
  | succ k ih =>
    simp only [finSum, ih]
    rw [VecSpace.add_assoc, ← VecSpace.add_assoc (finSum K g k), VecSpace.add_comm (finSum K g k) (f k),
        VecSpace.add_assoc (f k), ← VecSpace.add_assoc (finSum K f k)]

theorem finSum_smul (K : Type u) [Field K] {W : Type w} [VecSpace K W] (c : K) (f : Nat → W) (N : Nat) :
    finSum K (fun i => VecSpace.smul c (f i)) N = VecSpace.smul c (finSum K f N) := by
  induction N with
  | zero => exact (v_smul_zero c (V := W)).symm
  | succ k ih => simp only [finSum, ih, VecSpace.smul_add]

theorem finSum_map (K : Type u) [Field K] {W₁ : Type w} {W₂ : Type z} [VecSpace K W₁] [VecSpace K W₂]
    (h : LinearMap K W₁ W₂) (f : Nat → W₁) (N : Nat) :
    h (finSum K f N) = finSum K (fun i => h (f i)) N := by
  induction N with
  | zero => exact h.map_zero
  | succ k ih => simp only [finSum, h.map_add, ih]

theorem finSum_eq_zero_of_lt (K : Type u) [Field K] {W : Type w} [VecSpace K W] (f : Nat → W) (N : Nat)
    (hz : ∀ m, m < N → f m = (VecSpace.zero K)) : finSum K f N = (VecSpace.zero K) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun m hm => hz m (by omega)), hz k (Nat.lt_succ_self k), VecSpace.zero_add]

theorem finSum_single (K : Type u) [Field K] {W : Type w} [VecSpace K W] (f : Nat → W) (n N : Nat)
    (hn : n < N) (hz : ∀ m, m ≠ n → f m = (VecSpace.zero K)) :
    finSum K f N = f n := by
  induction N with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [finSum]
    by_cases hkn : n = k
    · subst hkn
      have h0 : finSum K f n = (VecSpace.zero K) :=
        finSum_eq_zero_of_lt K f n (fun m hm => hz m (by omega))
      rw [h0, VecSpace.zero_add]
    · have hlt : n < k := by omega
      rw [ih hlt, hz k (Ne.symm hkn), v_add_zero]

theorem finSum_eq_of_bound (K : Type u) [Field K] {W : Type w} [VecSpace K W] (f : Nat → W)
    {M N : Nat} (hM : ∀ m, M ≤ m → f m = (VecSpace.zero K)) (hMN : M ≤ N) :
    finSum K f N = finSum K f M := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
    subst hM0; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · have hk : M ≤ k := Nat.le_of_lt_succ hlt
      simp only [finSum, ih hk, hM k hk, v_add_zero]

end FinSum

/-- Graded direct sum `⨁_{n ∈ ℕ} V_n` as finitely supported sequences. -/
structure FinSupp (K : Type u) [Field K] (V : Nat → Type v) [∀ n, VecSpace K (V n)] where
  toFun : ∀ n : Nat, V n
  support_bound : ∃ N : Nat, ∀ n : Nat, N ≤ n → toFun n = (VecSpace.zero K)

namespace FinSupp

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

@[ext]
theorem ext {x y : FinSupp K V} (h : ∀ n, x.toFun n = y.toFun n) : x = y := by
  cases x; cases y; congr; funext n; exact h n

instance instVecSpace : VecSpace K (FinSupp K V) where
  zero := ⟨fun _ => (VecSpace.zero K), ⟨0, fun _ _ => rfl⟩⟩
  add x y := ⟨fun n => VecSpace.add K (x.toFun n) (y.toFun n), by
    obtain ⟨Nx, hx⟩ := x.support_bound
    obtain ⟨Ny, hy⟩ := y.support_bound
    refine ⟨Nat.max Nx Ny, fun n hn => ?_⟩
    rw [hx n (Nat.le_trans (Nat.le_max_left _ _) hn),
        hy n (Nat.le_trans (Nat.le_max_right _ _) hn), VecSpace.zero_add]⟩
  neg x := ⟨fun n => VecSpace.neg K (x.toFun n), by
    obtain ⟨Nx, hx⟩ := x.support_bound
    refine ⟨Nx, fun n hn => ?_⟩
    rw [hx n hn, v_neg_zero]⟩
  sub x y := ⟨fun n => VecSpace.sub K (x.toFun n) (y.toFun n), by
    obtain ⟨Nx, hx⟩ := x.support_bound
    obtain ⟨Ny, hy⟩ := y.support_bound
    refine ⟨Nat.max Nx Ny, fun n hn => ?_⟩
    rw [hx n (Nat.le_trans (Nat.le_max_left _ _) hn),
        hy n (Nat.le_trans (Nat.le_max_right _ _) hn), VecSpace.sub_eq_add_neg,
        v_neg_zero, VecSpace.zero_add]⟩
  smul c x := ⟨fun n => VecSpace.smul c (x.toFun n), by
    obtain ⟨Nx, hx⟩ := x.support_bound
    refine ⟨Nx, fun n hn => ?_⟩
    rw [hx n hn, v_smul_zero]⟩
  add_assoc x y z := by ext n; exact VecSpace.add_assoc _ _ _
  add_comm x y := by ext n; exact VecSpace.add_comm _ _
  zero_add x := by ext n; exact VecSpace.zero_add _
  neg_add_cancel x := by ext n; exact VecSpace.neg_add_cancel _
  sub_eq_add_neg x y := by ext n; exact VecSpace.sub_eq_add_neg _ _
  smul_add c x y := by ext n; exact VecSpace.smul_add _ _ _
  add_smul a b x := by ext n; exact VecSpace.add_smul _ _ _
  mul_smul a b x := by ext n; exact VecSpace.mul_smul _ _ _
  one_smul x := by ext n; exact VecSpace.one_smul _

@[simp] theorem zero_toFun (n : Nat) : (VecSpace.zero K : FinSupp K V).toFun n = (VecSpace.zero K) := rfl
@[simp] theorem add_toFun (x y : FinSupp K V) (n : Nat) :
    (VecSpace.add K x y).toFun n = VecSpace.add K (x.toFun n) (y.toFun n) := rfl
@[simp] theorem neg_toFun (x : FinSupp K V) (n : Nat) :
    (VecSpace.neg K x).toFun n = VecSpace.neg K (x.toFun n) := rfl
@[simp] theorem sub_toFun (x y : FinSupp K V) (n : Nat) :
    (VecSpace.sub K x y).toFun n = VecSpace.sub K (x.toFun n) (y.toFun n) := rfl
@[simp] theorem smul_toFun (c : K) (x : FinSupp K V) (n : Nat) :
    (VecSpace.smul c x).toFun n = VecSpace.smul c (x.toFun n) := rfl

/-- Canonical inclusion `V n →ₗ[K] FinSupp K V`. -/
def of (n : Nat) : LinearMap K (V n) (FinSupp K V) where
  toFun v := {
    toFun := fun m => if h : m = n then h ▸ v else (VecSpace.zero K)
    support_bound := ⟨n + 1, fun m hm => by
      have hne : m ≠ n := by omega
      simp [hne]⟩
  }
  map_add' x y := by
    ext m
    by_cases hm : m = n
    · subst hm; simp
    · simp [hm, VecSpace.zero_add]
  map_smul' c x := by
    ext m
    by_cases hm : m = n
    · subst hm; simp
    · simp [hm, v_smul_zero]

@[simp] theorem of_toFun_same (n : Nat) (v : V n) :
    (of (K := K) n v).toFun n = v := by
  simp [of]

@[simp] theorem of_toFun_ne {n m : Nat} (hne : m ≠ n) (v : V n) :
    (of (K := K) n v).toFun m = (VecSpace.zero K) := by
  simp [of, hne]

theorem of_injective (n : Nat) {v w : V n} (h : of (K := K) n v = of (K := K) n w) : v = w := by
  have h1 := congrArg (fun z : FinSupp K V => z.toFun n) h
  simpa [of] using h1

theorem finSum_toFun (x : FinSupp K V) (N : Nat) (m : Nat) :
    (finSum K (fun n => of (K := K) n (x.toFun n)) N).toFun m =
      if m < N then x.toFun m else (VecSpace.zero K) := by
  induction N with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, add_toFun, ih]
    by_cases hmk : m = k
    · subst hmk
      simp only [Nat.lt_irrefl, ite_false, of_toFun_same (K := K), VecSpace.zero_add, Nat.lt_succ_self, ite_true]
    · have h1 : (m < k + 1) ↔ (m < k) := by omega
      simp only [of_toFun_ne (K := K) hmk, v_add_zero, h1]

theorem eq_finSum (x : FinSupp K V) {N : Nat} (hN : ∀ n, N ≤ n → x.toFun n = VecSpace.zero K) :
    x = finSum K (fun n => of (K := K) n (x.toFun n)) N := by
  ext m
  rw [finSum_toFun]
  by_cases hm : m < N
  · simp [hm]
  · simp [hm, hN m (Nat.le_of_not_lt hm)]

/-- Universal property of `FinSupp K V`: assemble a family of linear maps `V n →ₗ[K] W`
    into a single linear map `FinSupp K V →ₗ[K] W`. -/
noncomputable def toLinearMap {W : Type w} [VecSpace K W]
    (g : ∀ n : Nat, LinearMap K (V n) W) : LinearMap K (FinSupp K V) W where
  toFun x := finSum K (fun n => g n (x.toFun n)) (Classical.choose x.support_bound)
  map_add' x y := by
    let Nx := Classical.choose x.support_bound
    let hx := Classical.choose_spec x.support_bound
    let Ny := Classical.choose y.support_bound
    let hy := Classical.choose_spec y.support_bound
    let Nxy := Classical.choose (VecSpace.add K x y).support_bound
    let hxy := Classical.choose_spec (VecSpace.add K x y).support_bound
    let M := Nat.max (Nat.max Nx Ny) Nxy
    have h1 : finSum K (fun n => g n ((VecSpace.add K x y).toFun n)) Nxy =
        finSum K (fun n => g n ((VecSpace.add K x y).toFun n)) M :=
      (finSum_eq_of_bound K _ (fun m hm => by rw [hxy m hm, (g m).map_zero])
        (Nat.le_max_right _ _)).symm
    have h2 : finSum K (fun n => g n (x.toFun n)) Nx =
        finSum K (fun n => g n (x.toFun n)) M :=
      (finSum_eq_of_bound K _ (fun m hm => by rw [hx m hm, (g m).map_zero])
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))).symm
    have h3 : finSum K (fun n => g n (y.toFun n)) Ny =
        finSum K (fun n => g n (y.toFun n)) M :=
      (finSum_eq_of_bound K _ (fun m hm => by rw [hy m hm, (g m).map_zero])
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))).symm
    rw [h1, h2, h3, ← finSum_add K]
    congr; funext n
    rw [add_toFun, (g n).map_add]
  map_smul' c x := by
    let Nx := Classical.choose x.support_bound
    let hx := Classical.choose_spec x.support_bound
    let Ncx := Classical.choose (VecSpace.smul c x).support_bound
    let hcx := Classical.choose_spec (VecSpace.smul c x).support_bound
    let M := Nat.max Nx Ncx
    have h1 : finSum K (fun n => g n ((VecSpace.smul c x).toFun n)) Ncx =
        finSum K (fun n => g n ((VecSpace.smul c x).toFun n)) M :=
      (finSum_eq_of_bound K _ (fun m hm => by rw [hcx m hm, (g m).map_zero])
        (Nat.le_max_right _ _)).symm
    have h2 : finSum K (fun n => g n (x.toFun n)) Nx =
        finSum K (fun n => g n (x.toFun n)) M :=
      (finSum_eq_of_bound K _ (fun m hm => by rw [hx m hm, (g m).map_zero])
        (Nat.le_max_left _ _)).symm
    rw [h1, h2, ← finSum_smul K]
    congr; funext n
    rw [smul_toFun, (g n).map_smul]

@[simp] theorem toLinearMap_of {W : Type w} [VecSpace K W]
    (g : ∀ n : Nat, LinearMap K (V n) W) (n : Nat) (v : V n) :
    toLinearMap g (of n v) = g n v := by
  dsimp [toLinearMap]
  let N := Classical.choose (of (K := K) n v).support_bound
  let hN := Classical.choose_spec (of (K := K) n v).support_bound
  let M := Nat.max N (n + 1)
  have heqM : finSum K (fun m => g m ((of (K := K) n v).toFun m)) N =
      finSum K (fun m => g m ((of (K := K) n v).toFun m)) M :=
    (finSum_eq_of_bound K _ (fun m hm => by rw [hN m hm, (g m).map_zero])
      (Nat.le_max_left _ _)).symm
  rw [heqM]
  have hsingle : finSum K (fun m => g m ((of (K := K) n v).toFun m)) M = g n ((of (K := K) n v).toFun n) :=
    finSum_single K _ n M (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right _ _))
      (fun m hm => by rw [of_toFun_ne (K := K) hm, (g m).map_zero])
  rw [hsingle, of_toFun_same (K := K)]

theorem toLinearMap_ext {W : Type w} [VecSpace K W]
    {f g : LinearMap K (FinSupp K V) W}
    (h : ∀ n (v : V n), f (of n v) = g (of n v)) : f = g := by
  ext x
  obtain ⟨N, hN⟩ := x.support_bound
  have hx := eq_finSum x hN
  rw [hx, finSum_map K, finSum_map K]
  congr; funext n
  exact h n (x.toFun n)

theorem ind_on {P : FinSupp K V → Prop}
    (h0 : P (VecSpace.zero K))
    (hadd : ∀ x y, P x → P y → P (VecSpace.add K x y))
    (hof : ∀ n (v : V n), P (of n v))
    (x : FinSupp K V) : P x := by
  obtain ⟨N, hN⟩ := x.support_bound
  rw [eq_finSum x hN]
  clear hN
  induction N with
  | zero => exact h0
  | succ k ih => exact hadd _ _ ih (hof k (x.toFun k))

end FinSupp

/-- A degree-`-1` graded linear operator on `V`: `D_0(V_0) = 0`, `D(V_{n+1}) ⊆ V_n`. -/
structure GradedLowerOp (K : Type u) [Field K] (V : Nat → Type v) [∀ n, VecSpace K (V n)] where
  map : ∀ n : Nat, LinearMap K (V (n + 1)) (V n)

namespace GradedLowerOp

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

/-- The total linear endomorphism `D_tot : ⨁ V_n →ₗ[K] ⨁ V_n` induced by `D`. -/
noncomputable def toTotal (D : GradedLowerOp K V) :
    LinearMap K (FinSupp K V) (FinSupp K V) :=
  FinSupp.toLinearMap fun n =>
    match n with
    | 0 => (VecSpace.zero K)
    | k + 1 => (FinSupp.of k).comp (D.map k)

@[simp] theorem toTotal_of_zero (D : GradedLowerOp K V) (v : V 0) :
    D.toTotal (FinSupp.of 0 v) = (VecSpace.zero K) := by
  simp [toTotal]

@[simp] theorem toTotal_of_succ (D : GradedLowerOp K V) (k : Nat) (v : V (k + 1)) :
    D.toTotal (FinSupp.of (k + 1) v) = FinSupp.of k (D.map k v) := by
  simp [toTotal]

theorem toTotal_toFun (D : GradedLowerOp K V) (x : FinSupp K V) (n : Nat) :
    (D.toTotal x).toFun n = D.map n (x.toFun (n + 1)) := by
  induction x using FinSupp.ind_on with
  | h0 => simp
  | hadd x y ihx ihy =>
    simp only [LinearMap.map_add, FinSupp.add_toFun, ihx, ihy]
  | hof m v =>
    cases m with
    | zero =>
      simp [toTotal_of_zero]
    | succ k =>
      by_cases hnk : n = k
      · subst hnk; simp
      · have hne : n + 1 ≠ k + 1 := by omega
        simp [toTotal_of_succ, FinSupp.of_toFun_ne (K := K) hnk, FinSupp.of_toFun_ne (K := K) hne]

theorem toTotal_iter_of_le (D : GradedLowerOp K V) (n j : Nat) (hj : j ≤ n) (v : V n) :
    ∃ w : V (n - j), D.toTotal.iter j (FinSupp.of n v) = FinSupp.of (n - j) w := by
  induction j generalizing n v with
  | zero => exact ⟨v, rfl⟩
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hj
    obtain ⟨w, hw⟩ := ih n hkn v
    have hpos : 0 < n - k := by omega
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    have hm' : m = n - (k + 1) := by omega
    subst hm'
    rw [LinearMap.iter_succ, hw]
    have hcast : ∀ (a b : Nat) (heq : a = b) (u : V a),
        D.toTotal (FinSupp.of a u) = D.toTotal (FinSupp.of b (heq ▸ u)) := by
      intro a b heq u; subst heq; rfl
    rw [hcast (n - k) (n - (k + 1) + 1) hm w, toTotal_of_succ]
    exact ⟨_, rfl⟩

theorem toTotal_iter_of_gt (D : GradedLowerOp K V) (n j : Nat) (hj : n < j) (v : V n) :
    D.toTotal.iter j (FinSupp.of n v) = (VecSpace.zero K) := by
  have h1 : j = (j - (n + 1)) + (n + 1) := by omega
  rw [h1, LinearMap.iter_add]
  have h0 : D.toTotal.iter (n + 1) (FinSupp.of n v) = (VecSpace.zero K) := by
    rw [LinearMap.iter_succ]
    obtain ⟨w, hw⟩ := D.toTotal_iter_of_le n n (Nat.le_refl n) v
    have hsub : n - n = 0 := Nat.sub_self n
    rw [hw]
    have hcast : ∀ (a : Nat) (heq : a = 0) (u : V a),
        D.toTotal (FinSupp.of a u) = D.toTotal (FinSupp.of 0 (heq ▸ u)) := by
      intro a heq u; subst heq; rfl
    rw [hcast (n - n) hsub w, toTotal_of_zero]
  rw [h0]
  clear h1 h0 hj
  generalize j - (n + 1) = r
  induction r with
  | zero => rfl
  | succ k ih => rw [LinearMap.iter_succ, ih, LinearMap.map_zero]

end GradedLowerOp

-- ============================================================================
-- 5. Graded Algebras and Derivations
-- ============================================================================

section AlgebraDefs

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

def IsGradedBilinear (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V))) : Prop :=
  ∀ i j (a : V i) (b : V j), ∃ c : V (i + j),
    M (FinSupp.of i a) (FinSupp.of j b) = FinSupp.of (i + j) c

def HasTwoSidedUnit (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (e : FinSupp K V) : Prop :=
  ∀ x : FinSupp K V, M e x = x ∧ M x e = x

def IsDerivationOf (D_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V))) : Prop :=
  ∀ x y : FinSupp K V,
    D_tot (M x y) = VecSpace.add K (M (D_tot x) y) (M x (D_tot y))

def IsAssociative (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V))) : Prop :=
  ∀ x y z : FinSupp K V, M (M x y) z = M x (M y z)

def IsCommutative (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V))) : Prop :=
  ∀ x y : FinSupp K V, M x y = M y x

end AlgebraDefs

-- ============================================================================
-- 6. Bilinear Extension Helpers and Degree-Zero Localization of Identity
-- ============================================================================

section BilinearHelpers

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

/-- Build a `K`-bilinear map `(⨁ V_i) →ₗ (⨁ V_j) →ₗ W` from homogeneous components. -/
noncomputable def toBilinear {W : Type w} [VecSpace K W]
    (B : ∀ i j : Nat, LinearMap K (V i) (LinearMap K (V j) W)) :
    LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) W) :=
  FinSupp.toLinearMap fun i =>
    {
      toFun := fun vi => FinSupp.toLinearMap fun j => B i j vi
      map_add' := fun a b => by
        apply FinSupp.toLinearMap_ext
        intro j vj
        simp [FinSupp.toLinearMap_of, LinearMap.map_add, LinearMap.add_apply]
      map_smul' := fun c a => by
        apply FinSupp.toLinearMap_ext
        intro j vj
        simp [FinSupp.toLinearMap_of, LinearMap.map_smul, LinearMap.smul_apply]
    }

@[simp] theorem toBilinear_of {W : Type w} [VecSpace K W]
    (B : ∀ i j : Nat, LinearMap K (V i) (LinearMap K (V j) W))
    (i j : Nat) (a : V i) (b : V j) :
    toBilinear B (FinSupp.of i a) (FinSupp.of j b) = B i j a b := by
  simp [toBilinear]

theorem unit_of_hom
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (e : FinSupp K V)
    (hl : ∀ n (v : V n), M e (FinSupp.of n v) = FinSupp.of n v)
    (hr : ∀ n (v : V n), M (FinSupp.of n v) e = FinSupp.of n v) :
    HasTwoSidedUnit M e := by
  intro x
  constructor
  · induction x using FinSupp.ind_on with
    | h0 => rw [(M e).map_zero]
    | hadd a b iha ihb => rw [(M e).map_add, iha, ihb]
    | hof n v => exact hl n v
  · induction x using FinSupp.ind_on with
    | h0 => rw [M.map_zero, LinearMap.zero_apply]
    | hadd a b iha ihb => rw [M.map_add, LinearMap.add_apply, iha, ihb]
    | hof n v => exact hr n v

theorem derivation_of_hom
    (D_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (hhom : ∀ i j (a : V i) (b : V j),
      D_tot (M (FinSupp.of i a) (FinSupp.of j b)) =
        VecSpace.add K (M (D_tot (FinSupp.of i a)) (FinSupp.of j b))
                       (M (FinSupp.of i a) (D_tot (FinSupp.of j b)))) :
    IsDerivationOf D_tot M := by
  intro x y
  induction x using FinSupp.ind_on generalizing y with
  | h0 =>
    simp only [LinearMap.map_zero, LinearMap.zero_apply, VecSpace.zero_add]
  | hadd x1 x2 ihx1 ihx2 =>
    simp only [LinearMap.map_add, LinearMap.add_apply, ihx1 y, ihx2 y]
    rw [VecSpace.add_assoc (K := K) (M (D_tot x1) y),
        ← VecSpace.add_assoc (K := K) (M x1 (D_tot y)) (M (D_tot x2) y),
        VecSpace.add_comm (K := K) (M x1 (D_tot y)) (M (D_tot x2) y),
        VecSpace.add_assoc (K := K) (M (D_tot x2) y),
        ← VecSpace.add_assoc (K := K) (M (D_tot x1) y)]
  | hof i a =>
    induction y using FinSupp.ind_on with
    | h0 =>
      simp only [LinearMap.map_zero, VecSpace.zero_add]
    | hadd y1 y2 ihy1 ihy2 =>
      simp only [LinearMap.map_add, ihy1, ihy2]
      rw [VecSpace.add_assoc (K := K) (M (D_tot (FinSupp.of i a)) y1),
          ← VecSpace.add_assoc (K := K) (M (FinSupp.of i a) (D_tot y1)) (M (D_tot (FinSupp.of i a)) y2),
          VecSpace.add_comm (K := K) (M (FinSupp.of i a) (D_tot y1)) (M (D_tot (FinSupp.of i a)) y2),
          VecSpace.add_assoc (K := K) (M (D_tot (FinSupp.of i a)) y2),
          ← VecSpace.add_assoc (K := K) (M (D_tot (FinSupp.of i a)) y1)]
    | hof j b => exact hhom i j a b

theorem commutative_of_hom
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (hhom : ∀ i j (a : V i) (b : V j), M (FinSupp.of i a) (FinSupp.of j b) = M (FinSupp.of j b) (FinSupp.of i a)) :
    IsCommutative M := by
  intro x y
  induction x using FinSupp.ind_on generalizing y with
  | h0 => rw [M.map_zero, LinearMap.zero_apply, (M y).map_zero]
  | hadd x1 x2 ihx1 ihx2 =>
    rw [M.map_add, LinearMap.add_apply, (M y).map_add, ihx1 y, ihx2 y]
  | hof i a =>
    induction y using FinSupp.ind_on with
    | h0 => rw [(M _).map_zero, M.map_zero, LinearMap.zero_apply]
    | hadd y1 y2 ihy1 ihy2 => rw [(M _).map_add, M.map_add, LinearMap.add_apply, ihy1, ihy2]
    | hof j b => exact hhom i j a b

theorem associative_of_hom
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (hhom : ∀ i j k (a : V i) (b : V j) (c : V k),
      M (M (FinSupp.of i a) (FinSupp.of j b)) (FinSupp.of k c) =
        M (FinSupp.of i a) (M (FinSupp.of j b) (FinSupp.of k c))) :
    IsAssociative M := by
  intro x y z
  induction x using FinSupp.ind_on generalizing y z with
  | h0 => simp only [M.map_zero, LinearMap.zero_apply]
  | hadd x1 x2 ihx1 ihx2 =>
    simp only [M.map_add, LinearMap.add_apply]
    rw [ihx1 y z, ihx2 y z]
  | hof i a =>
    induction y using FinSupp.ind_on generalizing z with
    | h0 => simp only [(M _).map_zero, M.map_zero, LinearMap.zero_apply]
    | hadd y1 y2 ihy1 ihy2 =>
      simp only [(M _).map_add, M.map_add, LinearMap.add_apply]
      rw [ihy1 z, ihy2 z]
    | hof j b =>
      induction z using FinSupp.ind_on with
      | h0 => simp only [(M _).map_zero]
      | hadd z1 z2 ihz1 ihz2 =>
        simp only [(M _).map_add]
        rw [ihz1, ihz2]
      | hof k c => exact hhom i j k a b c

end BilinearHelpers

section DegZeroUnit

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

theorem of_cast {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]
    {i j : Nat} (h : i = j) (v : V i) :
    FinSupp.of (K := K) i v = FinSupp.of (K := K) j (h ▸ v) := by
  subst h; rfl

/-- Theorem 1a: Any two-sided identity of a graded bilinear product lies purely in degree `0`. -/
theorem identity_in_deg_zero
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (hgr : IsGradedBilinear M) (e : FinSupp K V) (he : HasTwoSidedUnit M e) :
    ∃ e0 : V 0, e = FinSupp.of 0 e0 := by
  refine ⟨e.toFun 0, ?_⟩
  let e_deg0 : FinSupp K V := FinSupp.of 0 (e.toFun 0)
  have hmul : ∀ n (v : V n), M e_deg0 (FinSupp.of n v) = FinSupp.of n v := by
    intro n v
    obtain ⟨c0, hc0⟩ := hgr 0 n (e.toFun 0) v
    let c0' : V n := (Nat.zero_add n) ▸ c0
    have hc0' : M e_deg0 (FinSupp.of n v) = FinSupp.of n c0' := by
      exact hc0.trans (of_cast (Nat.zero_add n) c0)
    obtain ⟨N, hN⟩ := e.support_bound
    let M_b := Nat.max N 1
    have hMb : e = finSum K (fun i => FinSupp.of i (e.toFun i)) M_b :=
      FinSupp.eq_finSum e (fun m hm => hN m (Nat.le_trans (Nat.le_max_left _ _) hm))
    let ev : LinearMap K (FinSupp K V) (FinSupp K V) := {
      toFun := fun x => M x (FinSupp.of n v)
      map_add' := fun a b => by rw [M.map_add, LinearMap.add_apply]
      map_smul' := fun c a => by rw [M.map_smul, LinearMap.smul_apply]
    }
    have hsum : M e (FinSupp.of n v) =
        finSum K (fun i => M (FinSupp.of i (e.toFun i)) (FinSupp.of n v)) M_b := by
      calc
        M e (FinSupp.of n v) = ev e := rfl
        _ = ev (finSum K (fun i => FinSupp.of i (e.toFun i)) M_b) := congrArg ev hMb
        _ = finSum K (fun i => M (FinSupp.of i (e.toFun i)) (FinSupp.of n v)) M_b :=
            finSum_map K ev _ _
    have hdeg : (finSum K (fun i => M (FinSupp.of i (e.toFun i)) (FinSupp.of n v)) M_b).toFun n =
        (M e_deg0 (FinSupp.of n v)).toFun n := by
      have hsingle : finSum K (fun i => (M (FinSupp.of i (e.toFun i)) (FinSupp.of n v)).toFun n) M_b =
          (M (FinSupp.of 0 (e.toFun 0)) (FinSupp.of n v)).toFun n := by
        apply finSum_single K _ 0 M_b (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))
        intro m hm
        obtain ⟨cm, hcm⟩ := hgr m n (e.toFun m) v
        rw [hcm]
        have hne : n ≠ m + n := by omega
        exact FinSupp.of_toFun_ne (K := K) hne cm
      have htoFun : ∀ k (g : Nat → FinSupp K V),
          (finSum K g k).toFun n = finSum K (fun i => (g i).toFun n) k := by
        intro k g
        induction k with
        | zero => rfl
        | succ k ih => simp only [finSum, FinSupp.add_toFun, ih]
      rw [htoFun, hsingle]
    have hev : (M e (FinSupp.of n v)).toFun n = v := by
      rw [(he (FinSupp.of n v)).1, FinSupp.of_toFun_same (K := K)]
    rw [hsum, hdeg, hc0', FinSupp.of_toFun_same (K := K)] at hev
    rw [hc0', hev]
  have hid : M e_deg0 = LinearMap.id := by
    apply FinSupp.toLinearMap_ext
    intro n v
    exact hmul n v
  have h1 : M e_deg0 e = e := by rw [hid]; rfl
  have h2 : M e_deg0 e = e_deg0 := (he e_deg0).2
  exact h1.symm.trans h2

/-- Theorem 1b: If `V_0 = {0}` and `V ≠ {0}`, no unital graded bilinear product exists on `V`. -/
theorem no_unital_of_zero_deg0
    (hV0 : ∀ v : V 0, v = (VecSpace.zero K))
    (hVne : ∃ n : Nat, ∃ x : V n, x ≠ (VecSpace.zero K))
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (hgr : IsGradedBilinear M) (e : FinSupp K V) (he : HasTwoSidedUnit M e) : False := by
  obtain ⟨e0, he0⟩ := identity_in_deg_zero M hgr e he
  have he_zero : e = (VecSpace.zero K) := by
    rw [he0, hV0 e0, LinearMap.map_zero (FinSupp.of (K := K) 0)]
  obtain ⟨n, x, hx⟩ := hVne
  have hmul : FinSupp.of (K := K) n x = (VecSpace.zero K) := by
    have h1 := (he (FinSupp.of n x)).1
    rw [he_zero, LinearMap.map_zero M, LinearMap.zero_apply] at h1
    exact h1.symm
  rw [← LinearMap.map_zero (FinSupp.of (K := K) n)] at hmul
  exact hx (FinSupp.of_injective n hmul)

end DegZeroUnit

-- ============================================================================
-- 7. Surjectivity Propagation in Characteristic Zero (Theorem 2)
-- ============================================================================

section SurjectivityProp

private def altSign {K : Type u} [Field K] : Nat → K
  | 0 => Field.one
  | n + 1 => Field.neg (altSign n)

private noncomputable def teleCoeff {K : Type u} [Field K] (m : Nat) : K :=
  Field.mul (altSign m) (Field.inv (Field.ofNat (fact (m + 1))))

private theorem teleCoeff_zero {K : Type u} [Field K] :
    (teleCoeff 0 : K) = Field.one := by
  dsimp [teleCoeff, altSign]
  have hf1 : fact 1 = 1 := rfl
  rw [hf1, f_ofNat_one]
  have hinv : Field.mul (Field.one : K) (Field.inv (Field.one : K)) = Field.one :=
    Field.mul_inv_cancel Field.one Field.zero_ne_one.symm
  rw [Field.one_mul, ← Field.one_mul (Field.inv (Field.one : K)), hinv]

private theorem teleCoeff_succ_mul {K : Type u} [Field K] [CharZero K] (m : Nat) :
    Field.mul (teleCoeff (m + 1) : K) (Field.ofNat (m + 2)) = Field.neg (teleCoeff m) := by
  dsimp [teleCoeff, altSign]
  have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
  have hne2 : (Field.ofNat (m + 2) : K) ≠ Field.zero :=
    CharZero.ofNat_ne_zero (m + 2) (Nat.succ_ne_zero (m + 1))
  have hne1 : (Field.ofNat (fact (m + 1)) : K) ≠ Field.zero := charZero_fact_ne_zero (m + 1)
  have hfmul : (Field.ofNat (fact (m + 2)) : K) =
      Field.mul (Field.ofNat (m + 2)) (Field.ofNat (fact (m + 1))) := by
    rw [hf, f_ofNat_mul]
  have hinv : Field.mul (Field.inv (Field.ofNat (fact (m + 2)) : K)) (Field.ofNat (m + 2)) =
      Field.inv (Field.ofNat (fact (m + 1))) := by
    have hcancel2 : Field.mul (Field.inv (Field.ofNat (fact (m + 2)) : K))
        (Field.mul (Field.ofNat (m + 2)) (Field.ofNat (fact (m + 1)))) = Field.one := by
      rw [← hfmul]
      exact f_inv_mul_cancel (charZero_fact_ne_zero (m + 2))
    calc
      Field.mul (Field.inv (Field.ofNat (fact (m + 2)) : K)) (Field.ofNat (m + 2))
        = Field.mul (Field.mul (Field.inv (Field.ofNat (fact (m + 2)))) (Field.ofNat (m + 2)))
            (Field.mul (Field.ofNat (fact (m + 1))) (Field.inv (Field.ofNat (fact (m + 1))))) := by
              rw [Field.mul_inv_cancel _ hne1, f_mul_one]
      _ = Field.mul (Field.mul (Field.inv (Field.ofNat (fact (m + 2))))
              (Field.mul (Field.ofNat (m + 2)) (Field.ofNat (fact (m + 1)))))
            (Field.inv (Field.ofNat (fact (m + 1)))) := by
              rw [← Field.mul_assoc (Field.mul (Field.inv (Field.ofNat (fact (m + 2)))) (Field.ofNat (m + 2)))
                      (Field.ofNat (fact (m + 1))),
                  Field.mul_assoc (Field.inv (Field.ofNat (fact (m + 2)))) (Field.ofNat (m + 2))
                      (Field.ofNat (fact (m + 1)))]
      _ = Field.inv (Field.ofNat (fact (m + 1))) := by
              rw [hcancel2, Field.one_mul]
  rw [Field.mul_assoc, hinv, f_neg_mul]

/-- Theorem 2: In characteristic zero, if a graded bilinear unital product (possibly
    non-associative) makes `D` a derivation and `D_0 : V_1 → V_0` is surjective, then
    `D_n : V_{n+1} → V_n` is surjective for EVERY `n : Nat`. -/
theorem surjective_all_of_surjective_one
    {K : Type u} [Field K] [CharZero K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]
    (D : GradedLowerOp K V)
    (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
    (hgr : IsGradedBilinear M) (e : FinSupp K V) (he : HasTwoSidedUnit M e)
    (hder : IsDerivationOf D.toTotal M)
    (hsurj0 : ∀ v : V 0, ∃ u : V 1, D.map 0 u = v) :
    ∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v := by
  obtain ⟨e0, he0⟩ := identity_in_deg_zero M hgr e he
  obtain ⟨u1, hu1⟩ := hsurj0 e0
  let u_tot : FinSupp K V := FinSupp.of 1 u1
  have hDu : D.toTotal u_tot = e := by
    change D.toTotal (FinSupp.of 1 u1) = e
    rw [GradedLowerOp.toTotal_of_succ, hu1, ← he0]
  let L : LinearMap K (FinSupp K V) (FinSupp K V) := M u_tot
  let D_tot := D.toTotal
  have hDL : ∀ x : FinSupp K V, D_tot (L x) = VecSpace.add K x (L (D_tot x)) := by
    intro x
    change D.toTotal (M u_tot x) = VecSpace.add K x (M u_tot (D.toTotal x))
    rw [hder u_tot x, hDu, (he x).1]
  have hshift : ∀ k : Nat, ∀ x : FinSupp K V,
      D_tot (L.iter (k + 1) x) =
        VecSpace.add K (VecSpace.smul (Field.ofNat (k + 1) : K) (L.iter k x))
                       (L.iter (k + 1) (D_tot x)) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [LinearMap.iter_succ, LinearMap.iter_zero, hDL x, f_ofNat_one, VecSpace.one_smul]
      rfl
    | succ k ih =>
      intro x
      rw [LinearMap.iter_succ L (k + 1) x, hDL (L.iter (k + 1) x), ih x]
      rw [L.map_add, L.map_smul, ← LinearMap.iter_succ L (k + 1) (D_tot x),
          ← LinearMap.iter_succ L k x]
      rw [← VecSpace.add_assoc (K := K) (L.iter (k + 1) x)]
      congr 1
      have hsum : VecSpace.add K (L.iter (k + 1) x) (VecSpace.smul (Field.ofNat (k + 1) : K) (L.iter (k + 1) x)) =
          VecSpace.smul (Field.ofNat (k + 2) : K) (L.iter (k + 1) x) := by
        calc
          VecSpace.add K (L.iter (k + 1) x) (VecSpace.smul (Field.ofNat (k + 1) : K) (L.iter (k + 1) x))
            = VecSpace.add K (VecSpace.smul (Field.one : K) (L.iter (k + 1) x))
                (VecSpace.smul (Field.ofNat (k + 1) : K) (L.iter (k + 1) x)) := by
                  rw [VecSpace.one_smul]
          _ = VecSpace.smul (Field.add (Field.one : K) (Field.ofNat (k + 1))) (L.iter (k + 1) x) := by
                rw [← VecSpace.add_smul]
          _ = VecSpace.smul (Field.ofNat (k + 2) : K) (L.iter (k + 1) x) := by
                rw [Field.add_comm (Field.one : K), ← Field.ofNat_succ (k + 1)]
      exact hsum
  intro n w
  let x : FinSupp K V := FinSupp.of n w
  let term : Nat → FinSupp K V := fun m =>
    VecSpace.smul (teleCoeff (K := K) m) (L.iter (m + 1) (D_tot.iter m x))
  have htele : ∀ k : Nat,
      D_tot (finSum K term (k + 1)) =
        VecSpace.add K x (VecSpace.smul (teleCoeff (K := K) k) (L.iter (k + 1) (D_tot.iter (k + 1) x))) := by
    intro k
    induction k with
    | zero =>
      simp only [finSum, VecSpace.zero_add]
      dsimp [term]
      rw [D_tot.map_smul, hDL x, VecSpace.smul_add,
          teleCoeff_zero, VecSpace.one_smul]
    | succ k ih =>
      change D_tot (VecSpace.add K (finSum K term (k + 1)) (term (k + 1))) = _
      rw [D_tot.map_add, ih]
      have hstep : D_tot (term (k + 1)) =
          VecSpace.add K
            (VecSpace.smul (Field.neg (teleCoeff (K := K) k)) (L.iter (k + 1) (D_tot.iter (k + 1) x)))
            (VecSpace.smul (teleCoeff (K := K) (k + 1)) (L.iter (k + 2) (D_tot.iter (k + 2) x))) := by
        have hterm : term (k + 1) =
            VecSpace.smul (teleCoeff (K := K) (k + 1)) (L.iter (k + 2) (D_tot.iter (k + 1) x)) := rfl
        rw [hterm, D_tot.map_smul, hshift (k + 1) (D_tot.iter (k + 1) x), VecSpace.smul_add,
            ← VecSpace.mul_smul, teleCoeff_succ_mul k, ← LinearMap.iter_succ D_tot (k + 1) x]
      rw [hstep, VecSpace.add_assoc (K := K) x,
          ← VecSpace.add_assoc (K := K) (VecSpace.smul (teleCoeff (K := K) k) _),
          ← VecSpace.add_smul, f_add_neg_cancel, v_zero_smul, VecSpace.zero_add]
  let y : FinSupp K V := finSum K term (n + 1)
  have hDy : D_tot y = x := by
    dsimp [y]
    rw [htele n]
    have hzero : D_tot.iter (n + 1) x = (VecSpace.zero K) :=
      D.toTotal_iter_of_gt n (n + 1) (Nat.lt_succ_self n) w
    rw [hzero, (L.iter (n + 1)).map_zero, v_smul_zero, v_add_zero]
  refine ⟨y.toFun (n + 1), ?_⟩
  have hfun := congrArg (fun z : FinSupp K V => z.toFun n) hDy
  rw [D.toTotal_toFun y n, FinSupp.of_toFun_same (K := K)] at hfun
  exact hfun

end SurjectivityProp

-- ============================================================================
-- 8. Counterexample for Any Field of Characteristic ≠ 2 (Theorem 3)
-- ============================================================================

section CounterexampleNotCharTwo

/-- Two-degree truncated graded vector space `V_0 = K`, `V_1 = K`, `V_{n+2} = {0}`. -/
@[reducible] def TruncatedSpace (K : Type u) : Nat → Type u
  | 0 => K
  | 1 => K
  | _ + 2 => PUnit

instance instVecSpaceTruncated (K : Type u) [Field K] : ∀ n, VecSpace K (TruncatedSpace K n)
  | 0 => instVecSpaceSelf K
  | 1 => instVecSpaceSelf K
  | _ + 2 => instVecSpacePUnit K

/-- Operator `D` with `D_0 = id : K → K` and `D_{n+1} = 0`. -/
def truncatedOp (K : Type u) [Field K] : GradedLowerOp K (TruncatedSpace K) where
  map
    | 0 => LinearMap.id
    | _ + 1 => (VecSpace.zero K)

/-- Theorem 3 (Negative Answer to Problem 45): Over EVERY field `K` with `2 ≠ 0`,
    `(TruncatedSpace K, truncatedOp K)` admits NO graded bilinear unital product
    (even non-associative) for which `D` is a derivation. -/
theorem exists_counterexample_not_char_two
    {K : Type u} [Field K] (h2 : (Field.ofNat 2 : K) ≠ Field.zero) :
    ¬ ∃ (M : LinearMap K (FinSupp K (TruncatedSpace K))
            (LinearMap K (FinSupp K (TruncatedSpace K)) (FinSupp K (TruncatedSpace K))))
        (e : FinSupp K (TruncatedSpace K)),
        IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
          IsDerivationOf (truncatedOp K).toTotal M := by
  intro ⟨M, e, hgr, he, hder⟩
  obtain ⟨e0, he0⟩ := identity_in_deg_zero M hgr e he
  have haux : ∀ (e0k : K), e = FinSupp.of (K := K) (V := TruncatedSpace K) 0 e0k → False := by
    intro e0k he0k
    have he0_ne : e0k ≠ Field.zero := by
      intro h0
      have he_z : e = (VecSpace.zero K) := by
        have h0' : (e0k : TruncatedSpace K 0) = (VecSpace.zero K : TruncatedSpace K 0) := h0
        rw [he0k, h0', LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) 0)]
      have hone : M e (FinSupp.of (K := K) (V := TruncatedSpace K) 0 (Field.one : K)) =
          FinSupp.of (K := K) (V := TruncatedSpace K) 0 (Field.one : K) := (he _).1
      rw [he_z, LinearMap.map_zero M, LinearMap.zero_apply] at hone
      have hto := congrArg (fun z : FinSupp K (TruncatedSpace K) => z.toFun 0) hone
      rw [FinSupp.zero_toFun, FinSupp.of_toFun_same (K := K) (V := TruncatedSpace K) 0 (Field.one : K)] at hto
      change (Field.zero : K) = Field.one at hto
      exact Field.zero_ne_one hto
    let x : FinSupp K (TruncatedSpace K) :=
      FinSupp.of (K := K) (V := TruncatedSpace K) 1 (e0k : K)
    have hDx : (truncatedOp K).toTotal x = e := by
      dsimp [x]
      rw [GradedLowerOp.toTotal_of_succ (K := K) (V := TruncatedSpace K) (truncatedOp K) 0 (e0k : K)]
      exact he0k.symm
    obtain ⟨c2, hc2⟩ := hgr 1 1 (e0k : TruncatedSpace K 1) (e0k : TruncatedSpace K 1)
    have hc2_unit : c2 = PUnit.unit := rfl
    have hMxx : M x x = (VecSpace.zero K) := by
      change M (FinSupp.of (K := K) (V := TruncatedSpace K) 1 (e0k : TruncatedSpace K 1))
               (FinSupp.of (K := K) (V := TruncatedSpace K) 1 (e0k : TruncatedSpace K 1)) = _
      rw [hc2, hc2_unit]
      exact LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (1 + 1))
    have hDxx : (truncatedOp K).toTotal (M x x) = (VecSpace.zero K) := by
      rw [hMxx, LinearMap.map_zero]
    rw [hder x x, hDx, (he x).1, (he x).2] at hDxx
    have h2x : VecSpace.add K x x = VecSpace.smul (Field.ofNat 2 : K) x := by
      have h2def : (Field.ofNat 2 : K) = Field.add Field.one Field.one := by
        rw [Field.ofNat_succ 1, f_ofNat_one]
      rw [h2def, VecSpace.add_smul, VecSpace.one_smul]
    rw [h2x] at hDxx
    have hdeg1 := congrArg (fun z : FinSupp K (TruncatedSpace K) => z.toFun 1) hDxx
    have hx1 : x.toFun 1 = (e0k : TruncatedSpace K 1) := by
      dsimp [x]; exact FinSupp.of_toFun_same (K := K) (V := TruncatedSpace K) 1 (e0k : K)
    rw [FinSupp.smul_toFun, hx1, FinSupp.zero_toFun] at hdeg1
    change Field.mul (Field.ofNat 2) e0k = Field.zero at hdeg1
    exact f_mul_ne_zero h2 he0_ne hdeg1
  exact haux e0 he0

end CounterexampleNotCharTwo

-- ============================================================================
-- 9. Case 1: Positive Construction When `D_0 : V_1 → V_0` Is Not Surjective
-- ============================================================================

section SubHelpers

variable {K : Type u} [Field K] {V : Type v} [VecSpace K V]

theorem v_add4_swap (a b c d : V) :
    VecSpace.add K (VecSpace.add K a b) (VecSpace.add K c d) =
      VecSpace.add K (VecSpace.add K a c) (VecSpace.add K b d) := by
  rw [VecSpace.add_assoc (K := K) a b,
      ← VecSpace.add_assoc (K := K) b c d,
      VecSpace.add_comm (K := K) b c,
      VecSpace.add_assoc (K := K) c b d,
      ← VecSpace.add_assoc (K := K) a c]

theorem v_sub_add_distrib (x1 x2 y1 y2 : V) :
    VecSpace.sub K (VecSpace.add K x1 x2) (VecSpace.add K y1 y2) =
      VecSpace.add K (VecSpace.sub K x1 y1) (VecSpace.sub K x2 y2) := by
  rw [VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg, v_neg_add]
  exact v_add4_swap x1 x2 (VecSpace.neg K y1) (VecSpace.neg K y2)

theorem v_sub_smul_distrib (c : K) (x y : V) :
    VecSpace.smul c (VecSpace.sub K x y) =
      VecSpace.sub K (VecSpace.smul c x) (VecSpace.smul c y) :=
  v_smul_sub c x y

theorem v_add_sub_cancel_mid (a b : V) :
    VecSpace.sub K (VecSpace.add K a b) b = a := by
  rw [VecSpace.sub_eq_add_neg, VecSpace.add_assoc, v_add_neg_cancel, v_add_zero]

theorem v_sub_add_cancel_self (a b : V) :
    VecSpace.add K (VecSpace.sub K a b) b = a := by
  rw [VecSpace.sub_eq_add_neg, VecSpace.add_assoc, VecSpace.neg_add_cancel, v_add_zero]

theorem v_case1_assoc_L (a b c d : V) :
    VecSpace.sub K (VecSpace.add K (VecSpace.sub K (VecSpace.add K a c) d) b) d =
      VecSpace.sub K (VecSpace.add K (VecSpace.add K a b) c) (VecSpace.add K d d) := by
  rw [VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg, v_neg_add]
  rw [VecSpace.add_assoc (K := K) (VecSpace.add K a c),
      VecSpace.add_comm (K := K) (VecSpace.neg K d) b,
      ← VecSpace.add_assoc (K := K) (VecSpace.add K a c) b,
      VecSpace.add_assoc (K := K) a c b,
      VecSpace.add_comm (K := K) c b,
      ← VecSpace.add_assoc (K := K) a b c,
      VecSpace.add_assoc (K := K) (VecSpace.add K (VecSpace.add K a b) c)]

theorem v_case1_assoc_R (a b c d : V) :
    VecSpace.sub K (VecSpace.add K a (VecSpace.sub K (VecSpace.add K b c) d)) d =
      VecSpace.sub K (VecSpace.add K (VecSpace.add K a b) c) (VecSpace.add K d d) := by
  rw [VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg, VecSpace.sub_eq_add_neg, v_neg_add]
  rw [← VecSpace.add_assoc (K := K) a (VecSpace.add K b c) (VecSpace.neg K d),
      ← VecSpace.add_assoc (K := K) a b c,
      VecSpace.add_assoc (K := K) (VecSpace.add K (VecSpace.add K a b) c)]

end SubHelpers

section Case1NonSurjective

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

/-- Theorem 4: Over ANY field `K` (arbitrary characteristic), if `D_0 : V_1 → V_0` is NOT
    surjective, `V` admits a commutative, associative, unital graded algebra structure
    for which `D` is a derivation. -/
theorem exists_comm_assoc_of_not_surjective_one
    (D : GradedLowerOp K V)
    (hnsurj : ¬ ∀ v : V 0, ∃ u : V 1, D.map 0 u = v) :
    ∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
      (e : FinSupp K V),
      IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
        IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M := by
  have he0_ex : ∃ e0 : V 0, ¬ ∃ u : V 1, D.map 0 u = e0 := by
    apply Classical.byContradiction; intro h
    apply hnsurj
    intro v
    apply Classical.byContradiction; intro hv
    exact h ⟨v, hv⟩
  obtain ⟨e0, he0⟩ := he0_ex
  let R : Subspace K (V 0) := {
    mem := fun v => ∃ u : V 1, D.map 0 u = v
    zero_mem := ⟨(VecSpace.zero K), (D.map 0).map_zero⟩
    add_mem := fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ =>
      ⟨VecSpace.add K u1 u2, by rw [(D.map 0).map_add, hu1, hu2]⟩
    smul_mem := fun c _ ⟨u, hu⟩ =>
      ⟨VecSpace.smul c u, by rw [(D.map 0).map_smul, hu]⟩
  }
  obtain ⟨eps, heps_e0, heps_R⟩ := exists_linear_functional_separating R e0 he0
  let phi : LinearMap K (FinSupp K V) K :=
    FinSupp.toLinearMap fun n =>
      match n with
      | 0 => eps
      | _ + 1 => (VecSpace.zero K)
  let e : FinSupp K V := FinSupp.of 0 e0
  have hphi_zero : ∀ v : V 0, phi (FinSupp.of 0 v) = eps v := by
    intro v; dsimp [phi]; rw [FinSupp.toLinearMap_of]
  have hphi_succ : ∀ k (v : V (k + 1)), phi (FinSupp.of (k + 1) v) = Field.zero := by
    intro k v; dsimp [phi]; rw [FinSupp.toLinearMap_of]; rfl
  have hphi_e : phi e = Field.one := by
    dsimp [e]; rw [hphi_zero, heps_e0]
  have hphi_D : ∀ x : FinSupp K V, phi (D.toTotal x) = Field.zero := by
    intro x
    induction x using FinSupp.ind_on with
    | h0 => rw [D.toTotal.map_zero, phi.map_zero]; rfl
    | hadd a b iha ihb =>
      rw [D.toTotal.map_add, phi.map_add]
      change Field.add (phi (D.toTotal a)) (phi (D.toTotal b)) = Field.zero
      rw [iha, ihb, Field.zero_add]
    | hof n v =>
      cases n with
      | zero => rw [D.toTotal_of_zero, phi.map_zero]; rfl
      | succ k =>
        cases k with
        | zero =>
          rw [D.toTotal_of_succ, hphi_zero]
          exact heps_R _ ⟨v, rfl⟩
        | succ m =>
          rw [D.toTotal_of_succ, hphi_succ]
  let M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)) := {
    toFun := fun x => {
      toFun := fun y =>
        VecSpace.sub K
          (VecSpace.add K (VecSpace.smul (phi x) y) (VecSpace.smul (phi y) x))
          (VecSpace.smul (Field.mul (phi x) (phi y)) e)
      map_add' := fun y1 y2 => by
        rw [phi.map_add]
        change VecSpace.sub K
          (VecSpace.add K (VecSpace.smul (phi x) (VecSpace.add K y1 y2))
            (VecSpace.smul (Field.add (phi y1) (phi y2)) x))
          (VecSpace.smul (Field.mul (phi x) (Field.add (phi y1) (phi y2))) e) = _
        rw [VecSpace.smul_add, VecSpace.add_smul, v_add4_swap,
            Field.left_distrib, VecSpace.add_smul, v_sub_add_distrib]
      map_smul' := fun c y => by
        rw [phi.map_smul]
        change VecSpace.sub K
          (VecSpace.add K (VecSpace.smul (phi x) (VecSpace.smul c y))
            (VecSpace.smul (Field.mul c (phi y)) x))
          (VecSpace.smul (Field.mul (phi x) (Field.mul c (phi y))) e) = _
        have h1 : Field.mul (phi x) (Field.mul c (phi y)) =
            Field.mul c (Field.mul (phi x) (phi y)) := by
          rw [← Field.mul_assoc, Field.mul_comm (phi x) c, Field.mul_assoc]
        have h2 : VecSpace.smul (phi x) (VecSpace.smul c y) =
            VecSpace.smul c (VecSpace.smul (phi x) y) := by
          rw [← VecSpace.mul_smul, Field.mul_comm (phi x) c, VecSpace.mul_smul]
        rw [h1, h2, VecSpace.mul_smul, VecSpace.mul_smul, ← VecSpace.smul_add, ← v_smul_sub]
    }
    map_add' := fun x1 x2 => by
      apply LinearMap.ext; intro y
      rw [LinearMap.add_apply, phi.map_add]
      change VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (Field.add (phi x1) (phi x2)) y)
          (VecSpace.smul (phi y) (VecSpace.add K x1 x2)))
        (VecSpace.smul (Field.mul (Field.add (phi x1) (phi x2)) (phi y)) e) = _
      rw [VecSpace.add_smul, VecSpace.smul_add, v_add4_swap,
          f_right_distrib, VecSpace.add_smul, v_sub_add_distrib]
    map_smul' := fun c x => by
      apply LinearMap.ext; intro y
      rw [LinearMap.smul_apply, phi.map_smul]
      change VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (Field.mul c (phi x)) y)
          (VecSpace.smul (phi y) (VecSpace.smul c x)))
        (VecSpace.smul (Field.mul (Field.mul c (phi x)) (phi y)) e) = _
      have h1 : VecSpace.smul (phi y) (VecSpace.smul c x) =
          VecSpace.smul c (VecSpace.smul (phi y) x) := by
        rw [← VecSpace.mul_smul, Field.mul_comm (phi y) c, VecSpace.mul_smul]
      rw [Field.mul_assoc, h1, VecSpace.mul_smul, VecSpace.mul_smul,
          ← VecSpace.smul_add, ← v_smul_sub]
  }
  have hM_def : ∀ x y, M x y =
      VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (phi x) y) (VecSpace.smul (phi y) x))
        (VecSpace.smul (Field.mul (phi x) (phi y)) e) := fun _ _ => rfl
  have hcomm : IsCommutative M := by
    intro x y
    rw [hM_def x y, hM_def y x, VecSpace.add_comm (K := K) (VecSpace.smul (phi x) y),
        Field.mul_comm (phi x) (phi y)]
  have hunit : HasTwoSidedUnit M e := by
    intro x
    have hL : M e x = x := by
      rw [hM_def e x, hphi_e, VecSpace.one_smul, Field.one_mul, v_add_sub_cancel_mid]
    exact ⟨hL, (hcomm x e).trans hL⟩
  have hgr : IsGradedBilinear M := by
    intro i j a b
    cases i with
    | zero =>
      cases j with
      | zero =>
        refine ⟨VecSpace.sub K
          (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
          (VecSpace.smul (Field.mul (eps a) (eps b)) e0), ?_⟩
        rw [hM_def, hphi_zero, hphi_zero]
        dsimp [e]
        rw [LinearMap.map_sub (FinSupp.of (K := K) 0), LinearMap.map_add (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0), LinearMap.map_smul (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0)]
      | succ j' =>
        refine ⟨(Nat.zero_add (j' + 1)).symm ▸ VecSpace.smul (eps a) b, ?_⟩
        rw [hM_def, hphi_zero, hphi_succ]
        simp only [v_zero_smul, f_mul_zero, v_add_zero, VecSpace.sub_eq_add_neg, v_neg_zero]
        rw [← LinearMap.map_smul (FinSupp.of (K := K) (j' + 1))]
        exact of_cast (Nat.zero_add (j' + 1)).symm (VecSpace.smul (eps a) b)
    | succ i' =>
      cases j with
      | zero =>
        refine ⟨(Nat.add_zero (i' + 1)).symm ▸ VecSpace.smul (eps b) a, ?_⟩
        rw [hM_def, hphi_succ, hphi_zero]
        simp only [v_zero_smul, f_zero_mul, VecSpace.zero_add, VecSpace.sub_eq_add_neg, v_neg_zero, v_add_zero]
        rw [← LinearMap.map_smul (FinSupp.of (K := K) (i' + 1))]
      | succ j' =>
        refine ⟨(VecSpace.zero K), ?_⟩
        rw [hM_def, hphi_succ, hphi_succ]
        simp only [v_zero_smul, f_zero_mul, VecSpace.zero_add, VecSpace.sub_eq_add_neg, v_neg_zero]
        exact (LinearMap.map_zero (FinSupp.of (K := K) ((i' + 1) + (j' + 1)))).symm
  have hder : IsDerivationOf D.toTotal M := by
    intro x y
    have hDe : D.toTotal e = (VecSpace.zero K) := D.toTotal_of_zero e0
    rw [hM_def x y, D.toTotal.map_sub, D.toTotal.map_add, D.toTotal.map_smul, D.toTotal.map_smul,
        D.toTotal.map_smul, hDe, v_smul_zero, VecSpace.sub_eq_add_neg, v_neg_zero, v_add_zero]
    rw [hM_def (D.toTotal x) y, hM_def x (D.toTotal y), hphi_D x, hphi_D y]
    simp only [v_zero_smul, f_zero_mul, f_mul_zero, VecSpace.zero_add, v_add_zero,
               VecSpace.sub_eq_add_neg, v_neg_zero]
    exact VecSpace.add_comm _ _
  have hphi_M : ∀ x y, phi (M x y) = Field.mul (phi x) (phi y) := by
    intro x y
    rw [hM_def x y, phi.map_sub, phi.map_add, phi.map_smul, phi.map_smul, phi.map_smul, hphi_e]
    change Field.sub
      (Field.add (Field.mul (phi x) (phi y)) (Field.mul (phi y) (phi x)))
      (Field.mul (Field.mul (phi x) (phi y)) Field.one) = Field.mul (phi x) (phi y)
    rw [Field.mul_comm (phi y) (phi x), f_mul_one, Field.sub_eq_add_neg, Field.add_assoc,
        f_add_neg_cancel, f_add_zero]
  have hassoc : IsAssociative M := by
    intro x y z
    have hc3 : Field.mul (phi z) (Field.mul (phi x) (phi y)) =
        Field.mul (Field.mul (phi x) (phi y)) (phi z) := Field.mul_comm _ _
    have hLHS : M (M x y) z =
        VecSpace.sub K
          (VecSpace.add K
            (VecSpace.add K (VecSpace.smul (Field.mul (phi x) (phi y)) z)
                            (VecSpace.smul (Field.mul (phi y) (phi z)) x))
            (VecSpace.smul (Field.mul (phi x) (phi z)) y))
          (VecSpace.add K (VecSpace.smul (Field.mul (Field.mul (phi x) (phi y)) (phi z)) e)
                          (VecSpace.smul (Field.mul (Field.mul (phi x) (phi y)) (phi z)) e)) := by
      rw [hM_def (M x y) z, hphi_M x y, hM_def x y, v_smul_sub, VecSpace.smul_add,
          ← VecSpace.mul_smul, ← VecSpace.mul_smul, ← VecSpace.mul_smul]
      rw [Field.mul_comm (phi z) (phi x), Field.mul_comm (phi z) (phi y), hc3]
      rw [VecSpace.add_comm (K := K) (VecSpace.smul (Field.mul (phi x) (phi z)) y)
            (VecSpace.smul (Field.mul (phi y) (phi z)) x)]
      exact @v_case1_assoc_R K _ (FinSupp K V) _ _ _ _ _
    have hRHS : M x (M y z) =
        VecSpace.sub K
          (VecSpace.add K
            (VecSpace.add K (VecSpace.smul (Field.mul (phi x) (phi y)) z)
                            (VecSpace.smul (Field.mul (phi y) (phi z)) x))
            (VecSpace.smul (Field.mul (phi x) (phi z)) y))
          (VecSpace.add K (VecSpace.smul (Field.mul (Field.mul (phi x) (phi y)) (phi z)) e)
                          (VecSpace.smul (Field.mul (Field.mul (phi x) (phi y)) (phi z)) e)) := by
      rw [hM_def x (M y z), hphi_M y z, hM_def y z, v_smul_sub, VecSpace.smul_add,
          ← VecSpace.mul_smul, ← VecSpace.mul_smul, ← VecSpace.mul_smul]
      rw [← Field.mul_assoc (phi x) (phi y) (phi z)]
      exact @v_case1_assoc_L K _ (FinSupp K V) _ _ _ _ _
    exact hLHS.trans hRHS.symm
  exact ⟨M, e, hgr, hunit, hder, hassoc, hcomm⟩

end Case1NonSurjective

-- ============================================================================
-- 10. Case 2: Surjective Every Degree (Divided-Power Construction, Theorem 5)
-- ============================================================================

section Case2Surjective

variable {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]

private def scaleBilinear {A : Type v} {B : Type w} {C : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K C]
    (f : LinearMap K A K) (g : LinearMap K B C) :
    LinearMap K A (LinearMap K B C) where
  toFun a := VecSpace.smul (f a) g
  map_add' a1 a2 := by
    rw [f.map_add]; exact VecSpace.add_smul (f a1) (f a2) g
  map_smul' c a := by
    rw [f.map_smul]; exact VecSpace.mul_smul c (f a) g

private theorem scaleBilinear_apply {A : Type v} {B : Type w} {C : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K C]
    (f : LinearMap K A K) (g : LinearMap K B C) (a : A) (b : B) :
    scaleBilinear f g a b = VecSpace.smul (f a) (g b) := rfl

private def flipBilinear {A : Type v} {B : Type w} {C : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K C]
    (F : LinearMap K A (LinearMap K B C)) :
    LinearMap K B (LinearMap K A C) where
  toFun b := {
    toFun := fun a => F a b
    map_add' := fun a1 a2 => by rw [F.map_add, LinearMap.add_apply]
    map_smul' := fun c a => by rw [F.map_smul, LinearMap.smul_apply]
  }
  map_add' b1 b2 := by
    apply LinearMap.ext; intro a
    rw [LinearMap.add_apply, (F a).map_add]
  map_smul' c b := by
    apply LinearMap.ext; intro a
    rw [LinearMap.smul_apply, (F a).map_smul]

private theorem flipBilinear_apply {A : Type v} {B : Type w} {C : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K C]
    (F : LinearMap K A (LinearMap K B C)) (b : B) (a : A) :
    flipBilinear F b a = F a b := rfl

private def leftCompB {A : Type v} {A' : Type w} {B : Type z} {C : Type z}
    [VecSpace K A] [VecSpace K A'] [VecSpace K B] [VecSpace K C]
    (L : LinearMap K A A') (F : LinearMap K A' (LinearMap K B C)) :
    LinearMap K A (LinearMap K B C) :=
  F.comp L

private theorem leftCompB_apply {A : Type v} {A' : Type w} {B : Type z} {C : Type z}
    [VecSpace K A] [VecSpace K A'] [VecSpace K B] [VecSpace K C]
    (L : LinearMap K A A') (F : LinearMap K A' (LinearMap K B C)) (a : A) (b : B) :
    leftCompB L F a b = F (L a) b := rfl

private def rightCompB {A : Type v} {B : Type w} {B' : Type z} {C : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K B'] [VecSpace K C]
    (R : LinearMap K B B') (F : LinearMap K A (LinearMap K B' C)) :
    LinearMap K A (LinearMap K B C) where
  toFun a := (F a).comp R
  map_add' a1 a2 := by
    apply LinearMap.ext; intro b
    rw [LinearMap.comp_apply, LinearMap.add_apply, F.map_add, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.comp_apply]
  map_smul' c a := by
    apply LinearMap.ext; intro b
    rw [LinearMap.comp_apply, LinearMap.smul_apply, F.map_smul, LinearMap.smul_apply,
        LinearMap.comp_apply]

private theorem rightCompB_apply {A : Type v} {B : Type w} {B' : Type z} {C : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K B'] [VecSpace K C]
    (R : LinearMap K B B') (F : LinearMap K A (LinearMap K B' C)) (a : A) (b : B) :
    rightCompB R F a b = F a (R b) := rfl

private def postCompB {A : Type v} {B : Type w} {C : Type z} {D : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K C] [VecSpace K D]
    (P : LinearMap K C D) (F : LinearMap K A (LinearMap K B C)) :
    LinearMap K A (LinearMap K B D) where
  toFun a := P.comp (F a)
  map_add' a1 a2 := by
    apply LinearMap.ext; intro b
    rw [LinearMap.comp_apply, LinearMap.add_apply, F.map_add, LinearMap.add_apply, P.map_add,
        LinearMap.comp_apply, LinearMap.comp_apply]
  map_smul' c a := by
    apply LinearMap.ext; intro b
    rw [LinearMap.comp_apply, LinearMap.smul_apply, F.map_smul, LinearMap.smul_apply, P.map_smul,
        LinearMap.comp_apply]

private theorem postCompB_apply {A : Type v} {B : Type w} {C : Type z} {D : Type z}
    [VecSpace K A] [VecSpace K B] [VecSpace K C] [VecSpace K D]
    (P : LinearMap K C D) (F : LinearMap K A (LinearMap K B C)) (a : A) (b : B) :
    postCompB P F a b = P (F a b) := rfl

private def kerProj (D : GradedLowerOp K V)
    (U_tot : LinearMap K (FinSupp K V) (FinSupp K V)) (j : Nat) :
    LinearMap K (V (j + 1)) (FinSupp K V) :=
  VecSpace.sub K (FinSupp.of (j + 1)) (U_tot.comp ((FinSupp.of j).comp (D.map j)))

private theorem kerProj_apply (D : GradedLowerOp K V)
    (U_tot : LinearMap K (FinSupp K V) (FinSupp K V)) (j : Nat) (b : V (j + 1)) :
    kerProj D U_tot j b =
      VecSpace.sub K (FinSupp.of (j + 1) b) (U_tot (FinSupp.of j (D.map j b))) := rfl

private def mulDeg00 (eps : LinearMap K (V 0) K) (e0 : V 0) :
    LinearMap K (V 0) (LinearMap K (V 0) (FinSupp K V)) where
  toFun a := {
    toFun := fun b =>
      VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (eps a) (FinSupp.of 0 b))
                        (VecSpace.smul (eps b) (FinSupp.of 0 a)))
        (VecSpace.smul (Field.mul (eps a) (eps b)) (FinSupp.of 0 e0))
    map_add' := fun b1 b2 => by
      have hadd : (VecSpace.add K : K → K → K) = Field.add := rfl
      rw [eps.map_add, hadd, (FinSupp.of (K := K) 0).map_add]
      rw [VecSpace.smul_add, VecSpace.add_smul, v_add4_swap, Field.left_distrib, VecSpace.add_smul,
          v_sub_add_distrib]
    map_smul' := fun c b => by
      have hsmul : (VecSpace.smul : K → K → K) = Field.mul := rfl
      rw [eps.map_smul, hsmul, (FinSupp.of (K := K) 0).map_smul]
      have h1 : Field.mul (eps a) (Field.mul c (eps b)) =
          Field.mul c (Field.mul (eps a) (eps b)) := by
        rw [← Field.mul_assoc, Field.mul_comm (eps a) c, Field.mul_assoc]
      have h2 : VecSpace.smul (eps a) (VecSpace.smul c (FinSupp.of (K := K) 0 b)) =
          VecSpace.smul c (VecSpace.smul (eps a) (FinSupp.of (K := K) 0 b)) := by
        rw [← VecSpace.mul_smul, Field.mul_comm (eps a) c, VecSpace.mul_smul]
      rw [h1, h2, VecSpace.mul_smul, VecSpace.mul_smul, ← VecSpace.smul_add, ← v_smul_sub]
  }
  map_add' a1 a2 := by
    apply LinearMap.ext; intro b
    have heps : eps (VecSpace.add K a1 a2) = Field.add (eps a1) (eps a2) := eps.map_add a1 a2
    rw [LinearMap.add_apply]
    dsimp only
    rw [heps, (FinSupp.of (K := K) 0).map_add]
    rw [VecSpace.add_smul, VecSpace.smul_add, v_add4_swap, f_right_distrib, VecSpace.add_smul,
        v_sub_add_distrib]
  map_smul' c a := by
    apply LinearMap.ext; intro b
    have heps : eps (VecSpace.smul c a) = Field.mul c (eps a) := eps.map_smul c a
    rw [LinearMap.smul_apply]
    dsimp only
    rw [heps, (FinSupp.of (K := K) 0).map_smul]
    have h1 : VecSpace.smul (eps b) (VecSpace.smul c (FinSupp.of (K := K) 0 a)) =
        VecSpace.smul c (VecSpace.smul (eps b) (FinSupp.of (K := K) 0 a)) := by
      rw [← VecSpace.mul_smul, Field.mul_comm (eps b) c, VecSpace.mul_smul]
    rw [Field.mul_assoc, h1, VecSpace.mul_smul, VecSpace.mul_smul, ← VecSpace.smul_add, ← v_smul_sub]

private theorem mulDeg00_apply (eps : LinearMap K (V 0) K) (e0 : V 0) (a b : V 0) :
    mulDeg00 eps e0 a b =
      VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (eps a) (FinSupp.of 0 b))
                        (VecSpace.smul (eps b) (FinSupp.of 0 a)))
        (VecSpace.smul (Field.mul (eps a) (eps b)) (FinSupp.of 0 e0)) := rfl

private noncomputable def mulDeg (D : GradedLowerOp K V)
    (U_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (eps : LinearMap K (V 0) K) (e0 : V 0) :
    (i j : Nat) → LinearMap K (V i) (LinearMap K (V j) (FinSupp K V))
  | 0, 0 => mulDeg00 eps e0
  | 0, j + 1 =>
    VecSpace.add K
      (scaleBilinear eps (kerProj D U_tot j))
      (postCompB U_tot (rightCompB (D.map j) (mulDeg D U_tot eps e0 0 j)))
  | i + 1, 0 =>
    VecSpace.add K
      (flipBilinear (scaleBilinear eps (kerProj D U_tot i)))
      (postCompB U_tot (leftCompB (D.map i) (mulDeg D U_tot eps e0 i 0)))
  | i + 1, j + 1 =>
    postCompB U_tot
      (VecSpace.add K
        (leftCompB (D.map i) (mulDeg D U_tot eps e0 i (j + 1)))
        (rightCompB (D.map j) (mulDeg D U_tot eps e0 (i + 1) j)))
termination_by i j => i + j

private theorem mulDeg_00 (D : GradedLowerOp K V) (U_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (eps : LinearMap K (V 0) K) (e0 : V 0) (a b : V 0) :
    mulDeg D U_tot eps e0 0 0 a b = mulDeg00 eps e0 a b := by
  rw [mulDeg]

private theorem mulDeg_0_succ (D : GradedLowerOp K V) (U_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (eps : LinearMap K (V 0) K) (e0 : V 0) (j : Nat) (a : V 0) (b : V (j + 1)) :
    mulDeg D U_tot eps e0 0 (j + 1) a b =
      VecSpace.add K
        (VecSpace.smul (eps a) (kerProj D U_tot j b))
        (U_tot (mulDeg D U_tot eps e0 0 j a (D.map j b))) := by
  conv => lhs; rw [mulDeg]
  rfl

private theorem mulDeg_succ_0 (D : GradedLowerOp K V) (U_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (eps : LinearMap K (V 0) K) (e0 : V 0) (i : Nat) (a : V (i + 1)) (b : V 0) :
    mulDeg D U_tot eps e0 (i + 1) 0 a b =
      VecSpace.add K
        (VecSpace.smul (eps b) (kerProj D U_tot i a))
        (U_tot (mulDeg D U_tot eps e0 i 0 (D.map i a) b)) := by
  conv => lhs; rw [mulDeg]
  rfl

private theorem mulDeg_succ_succ (D : GradedLowerOp K V) (U_tot : LinearMap K (FinSupp K V) (FinSupp K V))
    (eps : LinearMap K (V 0) K) (e0 : V 0) (i j : Nat) (a : V (i + 1)) (b : V (j + 1)) :
    mulDeg D U_tot eps e0 (i + 1) (j + 1) a b =
      U_tot (VecSpace.add K
        (mulDeg D U_tot eps e0 i (j + 1) (D.map i a) b)
        (mulDeg D U_tot eps e0 (i + 1) j a (D.map j b))) := by
  conv => lhs; rw [mulDeg]
  rfl

/-- Helper giving the constructed algebra together with its linear section `U_tot`,
    used for both Theorem 5 (`exists_comm_assoc_of_surjective_all`) and
    Theorem 7 (`fomin_weyl_relation`). -/
theorem exists_comm_assoc_of_surjective_all_with_section
    (D : GradedLowerOp K V)
    (hV0 : ∃ e0 : V 0, e0 ≠ (VecSpace.zero K))
    (hsurj : ∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v) :
    ∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
      (e : FinSupp K V) (u1 : V 1),
      IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
        IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M ∧
        D.toTotal (FinSupp.of 1 u1) = e := by
  obtain ⟨e0, he0_ne⟩ := hV0
  have hU_all : ∀ n : Nat, ∃ Un : LinearMap K (V n) (V (n + 1)), ∀ v, D.map n (Un v) = v :=
    fun n => exists_linear_right_inverse (D.map n) (hsurj n)
  let U : ∀ n : Nat, LinearMap K (V n) (V (n + 1)) := fun n => Classical.choose (hU_all n)
  have hU_sec : ∀ n v, D.map n (U n v) = v := fun n => Classical.choose_spec (hU_all n)
  let U_tot : LinearMap K (FinSupp K V) (FinSupp K V) :=
    FinSupp.toLinearMap fun n => (FinSupp.of (n + 1)).comp (U n)
  have hU_of : ∀ n (v : V n), U_tot (FinSupp.of n v) = FinSupp.of (n + 1) (U n v) := by
    intro n v
    dsimp [U_tot]
    rw [FinSupp.toLinearMap_of]
    rfl
  have hDU : ∀ x : FinSupp K V, D.toTotal (U_tot x) = x := by
    intro x
    induction x using FinSupp.ind_on with
    | h0 => rw [U_tot.map_zero, D.toTotal.map_zero]
    | hadd a b iha ihb => rw [U_tot.map_add, D.toTotal.map_add, iha, ihb]
    | hof n v =>
      rw [hU_of, D.toTotal_of_succ, hU_sec]
  have hU_inj : ∀ {x y : FinSupp K V}, U_tot x = U_tot y → x = y := by
    intro x y h
    calc
      x = D.toTotal (U_tot x) := (hDU x).symm
      _ = D.toTotal (U_tot y) := congrArg D.toTotal h
      _ = y := hDU y
  let Z0 : Subspace K (V 0) := {
    mem := fun v => v = (VecSpace.zero K)
    zero_mem := rfl
    add_mem := fun ha hb => by subst ha; subst hb; exact VecSpace.zero_add _
    smul_mem := fun c _ hx => by subst hx; exact v_smul_zero c
  }
  have he0_not_Z0 : ¬ Z0.mem e0 := he0_ne
  obtain ⟨eps, heps_e0, _⟩ := exists_linear_functional_separating Z0 e0 he0_not_Z0
  let M := toBilinear (mulDeg D U_tot eps e0)
  let e : FinSupp K V := FinSupp.of 0 e0
  have hM_of : ∀ i j (a : V i) (b : V j),
      M (FinSupp.of i a) (FinSupp.of j b) = mulDeg D U_tot eps e0 i j a b := fun i j a b =>
    toBilinear_of _ i j a b
  have hker_deg : ∀ j (b : V (j + 1)),
      kerProj D U_tot j b = FinSupp.of (j + 1) (VecSpace.sub K b (U j (D.map j b))) := by
    intro j b
    rw [kerProj_apply, hU_of, LinearMap.map_sub (FinSupp.of (K := K) (j + 1))]
  have hgr_aux : ∀ N i j, i + j = N → ∀ (a : V i) (b : V j),
      ∃ c : V (i + j), mulDeg D U_tot eps e0 i j a b = FinSupp.of (i + j) c := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro i j hij a b
      cases i with
      | zero =>
        cases j with
        | zero =>
          refine ⟨VecSpace.sub K
            (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
            (VecSpace.smul (Field.mul (eps a) (eps b)) e0), ?_⟩
          rw [mulDeg_00, mulDeg00_apply]
          rw [LinearMap.map_sub (FinSupp.of (K := K) 0), LinearMap.map_add (FinSupp.of (K := K) 0),
              LinearMap.map_smul (FinSupp.of (K := K) 0), LinearMap.map_smul (FinSupp.of (K := K) 0),
              LinearMap.map_smul (FinSupp.of (K := K) 0)]
        | succ j' =>
          have hij' : 0 + j' < N := by omega
          obtain ⟨c0, hc0⟩ := ih (0 + j') hij' 0 j' rfl a (D.map j' b)
          let c0' : V j' := (Nat.zero_add j') ▸ c0
          have hc0' : mulDeg D U_tot eps e0 0 j' a (D.map j' b) = FinSupp.of j' c0' :=
            hc0.trans (of_cast (Nat.zero_add j') c0)
          let c_res : V (j' + 1) :=
            VecSpace.add K (VecSpace.smul (eps a) (VecSpace.sub K b (U j' (D.map j' b)))) (U j' c0')
          refine ⟨(Nat.zero_add (j' + 1)).symm ▸ c_res, ?_⟩
          rw [mulDeg_0_succ, hker_deg, hc0', hU_of,
              ← LinearMap.map_smul (FinSupp.of (K := K) (j' + 1)),
              ← LinearMap.map_add (FinSupp.of (K := K) (j' + 1))]
          exact of_cast (Nat.zero_add (j' + 1)).symm c_res
      | succ i' =>
        cases j with
        | zero =>
          have hij' : i' + 0 < N := by omega
          obtain ⟨c0, hc0⟩ := ih (i' + 0) hij' i' 0 rfl (D.map i' a) b
          let c0' : V i' := (Nat.add_zero i') ▸ c0
          have hc0' : mulDeg D U_tot eps e0 i' 0 (D.map i' a) b = FinSupp.of i' c0' :=
            hc0.trans (of_cast (Nat.add_zero i') c0)
          let c_res : V (i' + 1) :=
            VecSpace.add K (VecSpace.smul (eps b) (VecSpace.sub K a (U i' (D.map i' a)))) (U i' c0')
          refine ⟨(Nat.add_zero (i' + 1)).symm ▸ c_res, ?_⟩
          rw [mulDeg_succ_0, hker_deg, hc0', hU_of,
              ← LinearMap.map_smul (FinSupp.of (K := K) (i' + 1)),
              ← LinearMap.map_add (FinSupp.of (K := K) (i' + 1))]
        | succ j' =>
          have h1lt : i' + (j' + 1) < N := by omega
          have h2lt : (i' + 1) + j' < N := by omega
          obtain ⟨c1, hc1⟩ := ih (i' + (j' + 1)) h1lt i' (j' + 1) rfl (D.map i' a) b
          obtain ⟨c2, hc2⟩ := ih ((i' + 1) + j') h2lt (i' + 1) j' rfl a (D.map j' b)
          have heq1 : i' + (j' + 1) = i' + j' + 1 := by omega
          have heq2 : (i' + 1) + j' = i' + j' + 1 := by omega
          have heqt : i' + j' + 2 = (i' + 1) + (j' + 1) := by omega
          let c1' : V (i' + j' + 1) := heq1 ▸ c1
          let c2' : V (i' + j' + 1) := heq2 ▸ c2
          have hc1' : mulDeg D U_tot eps e0 i' (j' + 1) (D.map i' a) b =
              FinSupp.of (i' + j' + 1) c1' := hc1.trans (of_cast heq1 c1)
          have hc2' : mulDeg D U_tot eps e0 (i' + 1) j' a (D.map j' b) =
              FinSupp.of (i' + j' + 1) c2' := hc2.trans (of_cast heq2 c2)
          let c_res : V (i' + j' + 2) := U (i' + j' + 1) (VecSpace.add K c1' c2')
          refine ⟨heqt ▸ c_res, ?_⟩
          rw [mulDeg_succ_succ, hc1', hc2',
              ← LinearMap.map_add (FinSupp.of (K := K) (i' + j' + 1)), hU_of]
          exact of_cast heqt c_res
  have hgr : IsGradedBilinear M := fun i j a b => by
    rw [hM_of]
    exact hgr_aux (i + j) i j rfl a b
  have hcomm_aux : ∀ N i j, i + j = N → ∀ (a : V i) (b : V j),
      mulDeg D U_tot eps e0 i j a b = mulDeg D U_tot eps e0 j i b a := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro i j hij a b
      cases i with
      | zero =>
        cases j with
        | zero =>
          rw [mulDeg_00, mulDeg_00, mulDeg00_apply, mulDeg00_apply,
              VecSpace.add_comm (K := K) (VecSpace.smul (eps a) (FinSupp.of 0 b)),
              Field.mul_comm (eps a) (eps b)]
        | succ j' =>
          have hlt : 0 + j' < N := by omega
          rw [mulDeg_0_succ, mulDeg_succ_0, ih (0 + j') hlt 0 j' rfl a (D.map j' b)]
      | succ i' =>
        cases j with
        | zero =>
          have hlt : i' + 0 < N := by omega
          rw [mulDeg_succ_0, mulDeg_0_succ, ih (i' + 0) hlt i' 0 rfl (D.map i' a) b]
        | succ j' =>
          have h1lt : i' + (j' + 1) < N := by omega
          have h2lt : (i' + 1) + j' < N := by omega
          rw [mulDeg_succ_succ, mulDeg_succ_succ,
              ih (i' + (j' + 1)) h1lt i' (j' + 1) rfl (D.map i' a) b,
              ih ((i' + 1) + j') h2lt (i' + 1) j' rfl a (D.map j' b),
              VecSpace.add_comm]
  have hcomm : IsCommutative M := commutative_of_hom M fun i j a b => by
    rw [hM_of, hM_of]
    exact hcomm_aux (i + j) i j rfl a b
  have hunit_left_hom : ∀ n (v : V n), M e (FinSupp.of n v) = FinSupp.of n v := by
    intro n
    induction n with
    | zero =>
      intro v
      dsimp [e]
      rw [hM_of, mulDeg_00, mulDeg00_apply, heps_e0, VecSpace.one_smul, Field.one_mul,
          v_add_sub_cancel_mid]
    | succ k ih =>
      intro v
      dsimp [e]
      rw [hM_of, mulDeg_0_succ, heps_e0, VecSpace.one_smul, kerProj_apply]
      have hih : mulDeg D U_tot eps e0 0 k e0 (D.map k v) = FinSupp.of k (D.map k v) := by
        rw [← hM_of]; exact ih (D.map k v)
      rw [hih, v_sub_add_cancel_self]
  have hunit : HasTwoSidedUnit M e := unit_of_hom M e hunit_left_hom fun n v => by
    rw [hcomm, hunit_left_hom]
  have hder : IsDerivationOf D.toTotal M := derivation_of_hom D.toTotal M fun i j a b => by
    rw [hM_of]
    cases i with
    | zero =>
      cases j with
      | zero =>
        rw [mulDeg_00, mulDeg00_apply, D.toTotal_of_zero, D.toTotal_of_zero,
            LinearMap.map_zero M, LinearMap.zero_apply, LinearMap.map_zero (M _),
            VecSpace.zero_add]
        rw [D.toTotal.map_sub, D.toTotal.map_add, D.toTotal.map_smul, D.toTotal.map_smul,
            D.toTotal.map_smul, D.toTotal_of_zero, D.toTotal_of_zero, D.toTotal_of_zero]
        simp only [v_smul_zero, VecSpace.zero_add, VecSpace.sub_eq_add_neg, v_neg_zero]
      | succ j' =>
        rw [mulDeg_0_succ, D.toTotal_of_zero, LinearMap.map_zero M, LinearMap.zero_apply,
            VecSpace.zero_add, D.toTotal_of_succ, hM_of]
        have hDker : D.toTotal (kerProj D U_tot j' b) = (VecSpace.zero K) := by
          rw [kerProj_apply, D.toTotal.map_sub, D.toTotal_of_succ, hDU, v_sub_self]
        rw [D.toTotal.map_add, D.toTotal.map_smul, hDker, v_smul_zero, VecSpace.zero_add, hDU]
    | succ i' =>
      cases j with
      | zero =>
        rw [mulDeg_succ_0, D.toTotal_of_zero, LinearMap.map_zero (M _), v_add_zero,
            D.toTotal_of_succ, hM_of]
        have hDker : D.toTotal (kerProj D U_tot i' a) = (VecSpace.zero K) := by
          rw [kerProj_apply, D.toTotal.map_sub, D.toTotal_of_succ, hDU, v_sub_self]
        rw [D.toTotal.map_add, D.toTotal.map_smul, hDker, v_smul_zero, VecSpace.zero_add, hDU]
      | succ j' =>
        rw [mulDeg_succ_succ, D.toTotal_of_succ, D.toTotal_of_succ, hM_of, hM_of, hDU]
  have hM_zero_U : ∀ (a : V 0) (x : FinSupp K V),
      M (FinSupp.of 0 a) (U_tot x) = U_tot (M (FinSupp.of 0 a) x) := by
    intro a x
    induction x using FinSupp.ind_on with
    | h0 => rw [U_tot.map_zero, (M _).map_zero, U_tot.map_zero]
    | hadd x1 x2 ih1 ih2 => rw [U_tot.map_add, (M _).map_add, (M _).map_add, U_tot.map_add, ih1, ih2]
    | hof m v =>
      rw [hU_of, hM_of, hM_of, mulDeg_0_succ, kerProj_apply, hU_of, hU_sec, v_sub_self,
          v_smul_zero, VecSpace.zero_add]
  have hM_pos_pos : ∀ {i j : Nat} (_ : 0 < i) (_ : 0 < j) (a : V i) (b : V j),
      M (FinSupp.of i a) (FinSupp.of j b) =
        U_tot (VecSpace.add K (M (D.toTotal (FinSupp.of i a)) (FinSupp.of j b))
                              (M (FinSupp.of i a) (D.toTotal (FinSupp.of j b)))) := by
    intro i j hi hj a b
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hM_of, mulDeg_succ_succ, D.toTotal_of_succ, D.toTotal_of_succ, hM_of, hM_of]
  have heps_M00 : ∀ a b : V 0,
      eps ((M (FinSupp.of 0 a) (FinSupp.of 0 b)).toFun 0) = Field.mul (eps a) (eps b) := by
    intro a b
    have hpow : M (FinSupp.of 0 a) (FinSupp.of 0 b) =
        FinSupp.of 0 (VecSpace.sub K
          (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
          (VecSpace.smul (Field.mul (eps a) (eps b)) e0)) := by
      rw [hM_of, mulDeg_00, mulDeg00_apply,
          LinearMap.map_sub (FinSupp.of (K := K) 0), LinearMap.map_add (FinSupp.of (K := K) 0),
          LinearMap.map_smul (FinSupp.of (K := K) 0), LinearMap.map_smul (FinSupp.of (K := K) 0),
          LinearMap.map_smul (FinSupp.of (K := K) 0)]
    rw [hpow, FinSupp.of_toFun_same (K := K), eps.map_sub, eps.map_add, eps.map_smul,
        eps.map_smul, eps.map_smul, heps_e0]
    change Field.sub
      (Field.add (Field.mul (eps a) (eps b)) (Field.mul (eps b) (eps a)))
      (Field.mul (Field.mul (eps a) (eps b)) Field.one) = Field.mul (eps a) (eps b)
    rw [Field.mul_comm (eps b) (eps a), f_mul_one, Field.sub_eq_add_neg, Field.add_assoc,
        f_add_neg_cancel, f_add_zero]
  have hM_0_ker : ∀ (a : V 0) (k : Nat) (b : V (k + 1)), D.map k b = (VecSpace.zero K) →
      M (FinSupp.of 0 a) (FinSupp.of (k + 1) b) = VecSpace.smul (eps a) (FinSupp.of (k + 1) b) := by
    intro a k b hb
    rw [hM_of, mulDeg_0_succ, kerProj_apply, hb, LinearMap.map_zero (FinSupp.of (K := K) k),
        U_tot.map_zero, VecSpace.sub_eq_add_neg, v_neg_zero, v_add_zero]
    have hm0 : mulDeg D U_tot eps e0 0 k a (VecSpace.zero K) = (VecSpace.zero K) :=
      (mulDeg D U_tot eps e0 0 k a).map_zero
    rw [hm0, U_tot.map_zero, v_add_zero]
  have hassoc_00_any : ∀ n (a b : V 0) (c : V n),
      M (M (FinSupp.of 0 a) (FinSupp.of 0 b)) (FinSupp.of n c) =
        M (FinSupp.of 0 a) (M (FinSupp.of 0 b) (FinSupp.of n c)) := by
    intro n
    induction n with
    | zero =>
      intro a b c
      have hmab : M (FinSupp.of 0 a) (FinSupp.of 0 b) =
          FinSupp.of 0 (VecSpace.sub K
            (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
            (VecSpace.smul (Field.mul (eps a) (eps b)) e0)) := by
        rw [hM_of, mulDeg_00, mulDeg00_apply,
            LinearMap.map_sub (FinSupp.of (K := K) 0), LinearMap.map_add (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0), LinearMap.map_smul (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0)]
      have hmbc : M (FinSupp.of 0 b) (FinSupp.of 0 c) =
          FinSupp.of 0 (VecSpace.sub K
            (VecSpace.add K (VecSpace.smul (eps b) c) (VecSpace.smul (eps c) b))
            (VecSpace.smul (Field.mul (eps b) (eps c)) e0)) := by
        rw [hM_of, mulDeg_00, mulDeg00_apply,
            LinearMap.map_sub (FinSupp.of (K := K) 0), LinearMap.map_add (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0), LinearMap.map_smul (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0)]
      let ab := VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
        (VecSpace.smul (Field.mul (eps a) (eps b)) e0)
      let bc := VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (eps b) c) (VecSpace.smul (eps c) b))
        (VecSpace.smul (Field.mul (eps b) (eps c)) e0)
      have heps_ab : eps ab = Field.mul (eps a) (eps b) := by
        have := heps_M00 a b
        rw [hmab, FinSupp.of_toFun_same (K := K)] at this
        exact this
      have heps_bc : eps bc = Field.mul (eps b) (eps c) := by
        have := heps_M00 b c
        rw [hmbc, FinSupp.of_toFun_same (K := K)] at this
        exact this
      have hL : M (M (FinSupp.of 0 a) (FinSupp.of 0 b)) (FinSupp.of 0 c) =
          VecSpace.sub K
            (VecSpace.add K
              (VecSpace.add K (VecSpace.smul (Field.mul (eps a) (eps b)) (FinSupp.of 0 c))
                              (VecSpace.smul (Field.mul (eps b) (eps c)) (FinSupp.of 0 a)))
              (VecSpace.smul (Field.mul (eps a) (eps c)) (FinSupp.of 0 b)))
            (VecSpace.add K (VecSpace.smul (Field.mul (Field.mul (eps a) (eps b)) (eps c)) e)
                            (VecSpace.smul (Field.mul (Field.mul (eps a) (eps b)) (eps c)) e)) := by
        change M (M (FinSupp.of 0 a) (FinSupp.of 0 b)) (FinSupp.of 0 c) = _
        rw [hmab, hM_of, mulDeg_00, mulDeg00_apply, heps_ab]
        rw [← hmab, hM_of, mulDeg_00, mulDeg00_apply, v_smul_sub, VecSpace.smul_add,
            ← VecSpace.mul_smul, ← VecSpace.mul_smul, ← VecSpace.mul_smul]
        rw [Field.mul_comm (eps c) (eps a), Field.mul_comm (eps c) (eps b),
            Field.mul_comm (eps c) (Field.mul (eps a) (eps b))]
        rw [VecSpace.add_comm (K := K) (VecSpace.smul (Field.mul (eps a) (eps c)) (FinSupp.of 0 b))
              (VecSpace.smul (Field.mul (eps b) (eps c)) (FinSupp.of 0 a))]
        exact @v_case1_assoc_R K _ (FinSupp K V) _ _ _ _ _
      have hR : M (FinSupp.of 0 a) (M (FinSupp.of 0 b) (FinSupp.of 0 c)) =
          VecSpace.sub K
            (VecSpace.add K
              (VecSpace.add K (VecSpace.smul (Field.mul (eps a) (eps b)) (FinSupp.of 0 c))
                              (VecSpace.smul (Field.mul (eps b) (eps c)) (FinSupp.of 0 a)))
              (VecSpace.smul (Field.mul (eps a) (eps c)) (FinSupp.of 0 b)))
            (VecSpace.add K (VecSpace.smul (Field.mul (Field.mul (eps a) (eps b)) (eps c)) e)
                            (VecSpace.smul (Field.mul (Field.mul (eps a) (eps b)) (eps c)) e)) := by
        rw [hmbc, hM_of, mulDeg_00, mulDeg00_apply, heps_bc]
        rw [← hmbc, hM_of, mulDeg_00, mulDeg00_apply, v_smul_sub, VecSpace.smul_add,
            ← VecSpace.mul_smul, ← VecSpace.mul_smul, ← VecSpace.mul_smul]
        rw [← Field.mul_assoc (eps a) (eps b) (eps c)]
        exact @v_case1_assoc_L K _ (FinSupp K V) _ _ _ _ _
      exact hL.trans hR.symm
    | succ k' ihk =>
      intro a b c
      have hmab : M (FinSupp.of 0 a) (FinSupp.of 0 b) =
          FinSupp.of 0 (VecSpace.sub K
            (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
            (VecSpace.smul (Field.mul (eps a) (eps b)) e0)) := by
        rw [hM_of, mulDeg_00, mulDeg00_apply,
            LinearMap.map_sub (FinSupp.of (K := K) 0), LinearMap.map_add (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0), LinearMap.map_smul (FinSupp.of (K := K) 0),
            LinearMap.map_smul (FinSupp.of (K := K) 0)]
      let ab := VecSpace.sub K
        (VecSpace.add K (VecSpace.smul (eps a) b) (VecSpace.smul (eps b) a))
        (VecSpace.smul (Field.mul (eps a) (eps b)) e0)
      have heps_ab : eps ab = Field.mul (eps a) (eps b) := by
        have := heps_M00 a b
        rw [hmab, FinSupp.of_toFun_same (K := K)] at this
        exact this
      have hL : M (M (FinSupp.of 0 a) (FinSupp.of 0 b)) (FinSupp.of (k' + 1) c) =
          VecSpace.add K
            (VecSpace.smul (Field.mul (eps a) (eps b)) (kerProj D U_tot k' c))
            (U_tot (M (M (FinSupp.of 0 a) (FinSupp.of 0 b)) (FinSupp.of k' (D.map k' c)))) := by
        rw [hmab, hM_of, mulDeg_0_succ, heps_ab, ← hM_of, ← hmab]
      have hker_zero : D.map k' (VecSpace.sub K c (U k' (D.map k' c))) = (VecSpace.zero K) := by
        rw [(D.map k').map_sub, hU_sec, v_sub_self]
      have hker_mul : M (FinSupp.of 0 a) (kerProj D U_tot k' c) =
          VecSpace.smul (eps a) (kerProj D U_tot k' c) := by
        rw [hker_deg, hM_0_ker a k' _ hker_zero]
      have hR : M (FinSupp.of 0 a) (M (FinSupp.of 0 b) (FinSupp.of (k' + 1) c)) =
          VecSpace.add K
            (VecSpace.smul (Field.mul (eps a) (eps b)) (kerProj D U_tot k' c))
            (U_tot (M (FinSupp.of 0 a) (M (FinSupp.of 0 b) (FinSupp.of k' (D.map k' c))))) := by
        rw [hM_of 0 (k' + 1), mulDeg_0_succ, (M _).map_add, (M _).map_smul, hker_mul,
            ← VecSpace.mul_smul, Field.mul_comm (eps b) (eps a), ← hM_of 0 k', hM_zero_U]
      rw [hL, hR, ihk a b (D.map k' c)]
  have hassoc_zero_left : ∀ N i j, i + j = N → ∀ (a : V 0) (b : V i) (c : V j),
      M (M (FinSupp.of 0 a) (FinSupp.of i b)) (FinSupp.of j c) =
        M (FinSupp.of 0 a) (M (FinSupp.of i b) (FinSupp.of j c)) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro i j hij a b c
      cases i with
      | zero => exact hassoc_00_any j a b c
      | succ j' =>
        cases j with
        | zero =>
          calc
            M (M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b)) (FinSupp.of 0 c)
              = M (FinSupp.of 0 c) (M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b)) :=
                  hcomm _ _
            _ = M (M (FinSupp.of 0 c) (FinSupp.of 0 a)) (FinSupp.of (j' + 1) b) :=
                  (hassoc_00_any (j' + 1) c a b).symm
            _ = M (M (FinSupp.of 0 a) (FinSupp.of 0 c)) (FinSupp.of (j' + 1) b) := by
                  rw [hcomm (FinSupp.of 0 c) (FinSupp.of 0 a)]
            _ = M (FinSupp.of 0 a) (M (FinSupp.of 0 c) (FinSupp.of (j' + 1) b)) :=
                  hassoc_00_any (j' + 1) a c b
            _ = M (FinSupp.of 0 a) (M (FinSupp.of (j' + 1) b) (FinSupp.of 0 c)) := by
                  rw [hcomm (FinSupp.of 0 c) (FinSupp.of (j' + 1) b)]
        | succ k' =>
          obtain ⟨ab', hab'⟩ := hgr 0 (j' + 1) a b
          let ab'' : V (j' + 1) := (Nat.zero_add (j' + 1)) ▸ ab'
          have hab'' : M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b) = FinSupp.of (j' + 1) ab'' :=
            hab'.trans (of_cast (Nat.zero_add (j' + 1)) ab')
          have hL : M (M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b)) (FinSupp.of (k' + 1) c) =
              U_tot (VecSpace.add K
                (M (D.toTotal (M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b))) (FinSupp.of (k' + 1) c))
                (M (M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b)) (D.toTotal (FinSupp.of (k' + 1) c)))) := by
            rw [hab'', hM_pos_pos (Nat.succ_pos j') (Nat.succ_pos k')]
          have hDab : D.toTotal (M (FinSupp.of 0 a) (FinSupp.of (j' + 1) b)) =
              M (FinSupp.of 0 a) (FinSupp.of j' (D.map j' b)) := by
            rw [hder, D.toTotal_of_zero, LinearMap.map_zero M, LinearMap.zero_apply,
                VecSpace.zero_add, D.toTotal_of_succ]
          have hR : M (FinSupp.of 0 a) (M (FinSupp.of (j' + 1) b) (FinSupp.of (k' + 1) c)) =
              U_tot (VecSpace.add K
                (M (FinSupp.of 0 a) (M (FinSupp.of j' (D.map j' b)) (FinSupp.of (k' + 1) c)))
                (M (FinSupp.of 0 a) (M (FinSupp.of (j' + 1) b) (FinSupp.of k' (D.map k' c))))) := by
            rw [hM_pos_pos (Nat.succ_pos j') (Nat.succ_pos k'), hM_zero_U, (M _).map_add,
                D.toTotal_of_succ, D.toTotal_of_succ]
          rw [hL, hR, hDab, D.toTotal_of_succ,
              ih (j' + (k' + 1)) (by omega) j' (k' + 1) rfl a (D.map j' b) c,
              ih ((j' + 1) + k') (by omega) (j' + 1) k' rfl a b (D.map k' c)]
  have hassoc_hom : ∀ N i j k, i + j + k = N → ∀ (a : V i) (b : V j) (c : V k),
      M (M (FinSupp.of i a) (FinSupp.of j b)) (FinSupp.of k c) =
        M (FinSupp.of i a) (M (FinSupp.of j b) (FinSupp.of k c)) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro i j k hijk a b c
      cases i with
      | zero => exact hassoc_zero_left (j + k) j k rfl a b c
      | succ i' =>
        cases j with
        | zero =>
          calc
            M (M (FinSupp.of (i' + 1) a) (FinSupp.of 0 b)) (FinSupp.of k c)
              = M (M (FinSupp.of 0 b) (FinSupp.of (i' + 1) a)) (FinSupp.of k c) := by
                  rw [hcomm (FinSupp.of (i' + 1) a) (FinSupp.of 0 b)]
            _ = M (FinSupp.of 0 b) (M (FinSupp.of (i' + 1) a) (FinSupp.of k c)) :=
                  hassoc_zero_left ((i' + 1) + k) (i' + 1) k rfl b a c
            _ = M (FinSupp.of 0 b) (M (FinSupp.of k c) (FinSupp.of (i' + 1) a)) := by
                  rw [hcomm (FinSupp.of (i' + 1) a) (FinSupp.of k c)]
            _ = M (M (FinSupp.of 0 b) (FinSupp.of k c)) (FinSupp.of (i' + 1) a) :=
                  (hassoc_zero_left (k + (i' + 1)) k (i' + 1) rfl b c a).symm
            _ = M (FinSupp.of (i' + 1) a) (M (FinSupp.of 0 b) (FinSupp.of k c)) :=
                  hcomm _ _
        | succ j' =>
          cases k with
          | zero =>
            calc
              M (M (FinSupp.of (i' + 1) a) (FinSupp.of (j' + 1) b)) (FinSupp.of 0 c)
                = M (FinSupp.of 0 c) (M (FinSupp.of (i' + 1) a) (FinSupp.of (j' + 1) b)) :=
                    hcomm _ _
              _ = M (FinSupp.of 0 c) (M (FinSupp.of (j' + 1) b) (FinSupp.of (i' + 1) a)) := by
                    rw [hcomm (FinSupp.of (i' + 1) a) (FinSupp.of (j' + 1) b)]
              _ = M (M (FinSupp.of 0 c) (FinSupp.of (j' + 1) b)) (FinSupp.of (i' + 1) a) :=
                    (hassoc_zero_left ((j' + 1) + (i' + 1)) (j' + 1) (i' + 1) rfl c b a).symm
              _ = M (FinSupp.of (i' + 1) a) (M (FinSupp.of (j' + 1) b) (FinSupp.of 0 c)) := by
                    rw [hcomm _ (FinSupp.of (i' + 1) a), hcomm (FinSupp.of 0 c) (FinSupp.of (j' + 1) b)]
          | succ k' =>
            obtain ⟨ab, hab⟩ := hgr (i' + 1) (j' + 1) a b
            obtain ⟨bc, hbc⟩ := hgr (j' + 1) (k' + 1) b c
            have hL : M (M (FinSupp.of (i' + 1) a) (FinSupp.of (j' + 1) b)) (FinSupp.of (k' + 1) c) =
                U_tot (VecSpace.add K
                  (M (D.toTotal (M (FinSupp.of (i' + 1) a) (FinSupp.of (j' + 1) b))) (FinSupp.of (k' + 1) c))
                  (M (M (FinSupp.of (i' + 1) a) (FinSupp.of (j' + 1) b)) (D.toTotal (FinSupp.of (k' + 1) c)))) := by
              rw [hab]
              exact hM_pos_pos (by omega) (Nat.succ_pos k') ab c
            have hR : M (FinSupp.of (i' + 1) a) (M (FinSupp.of (j' + 1) b) (FinSupp.of (k' + 1) c)) =
                U_tot (VecSpace.add K
                  (M (D.toTotal (FinSupp.of (i' + 1) a)) (M (FinSupp.of (j' + 1) b) (FinSupp.of (k' + 1) c)))
                  (M (FinSupp.of (i' + 1) a) (D.toTotal (M (FinSupp.of (j' + 1) b) (FinSupp.of (k' + 1) c))))) := by
              rw [hbc]
              exact hM_pos_pos (Nat.succ_pos i') (by omega) a bc
            rw [hL, hR]
            apply congrArg U_tot
            rw [hder, hder, M.map_add, LinearMap.add_apply, (M _).map_add,
                D.toTotal_of_succ, D.toTotal_of_succ, D.toTotal_of_succ]
            rw [ih (i' + (j' + 1) + (k' + 1)) (by omega) i' (j' + 1) (k' + 1) rfl (D.map i' a) b c,
                ih ((i' + 1) + j' + (k' + 1)) (by omega) (i' + 1) j' (k' + 1) rfl a (D.map j' b) c,
                ih ((i' + 1) + (j' + 1) + k') (by omega) (i' + 1) (j' + 1) k' rfl a b (D.map k' c),
                VecSpace.add_assoc]
  have hassoc : IsAssociative M := associative_of_hom M fun i j k a b c =>
    hassoc_hom (i + j + k) i j k rfl a b c
  exact ⟨M, e, U 0 e0, hgr, hunit, hder, hassoc, hcomm, by
    rw [D.toTotal_of_succ, hU_sec 0 e0]⟩

/-- Theorem 5: Over ANY field `K` (arbitrary characteristic), if `V_0 ≠ {0}` and every
    `D_n : V_{n+1} → V_n` is surjective, `V` admits a commutative, associative, unital
    graded algebra structure for which `D` is a derivation. -/
theorem exists_comm_assoc_of_surjective_all
    (D : GradedLowerOp K V)
    (hV0 : ∃ e0 : V 0, e0 ≠ (VecSpace.zero K))
    (hsurj : ∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v) :
    ∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
      (e : FinSupp K V),
      IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
        IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M := by
  obtain ⟨M, e, _, hgr, hunit, hder, hassoc, hcomm, _⟩ :=
    exists_comm_assoc_of_surjective_all_with_section D hV0 hsurj
  exact ⟨M, e, hgr, hunit, hder, hassoc, hcomm⟩

end Case2Surjective

-- ============================================================================
-- 11. Main Classification, Fomin Weyl Relation, and Char-2 Separation (Theorems 6-8)
-- ============================================================================

section ClassificationAndCharTwo

/-- Theorem 6: Complete 4-way classification in characteristic zero (`V_0 ≠ {0}`). -/
theorem main_classification_charZero
    {K : Type u} [Field K] [CharZero K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]
    (D : GradedLowerOp K V)
    (hV0 : ∃ e0 : V 0, e0 ≠ (VecSpace.zero K)) :
    ((∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
       (e : FinSupp K V),
       IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
         IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M)
    ↔
    (∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
       (e : FinSupp K V),
       IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
         IsDerivationOf D.toTotal M ∧ IsAssociative M))
    ∧
    ((∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
       (e : FinSupp K V),
       IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
         IsDerivationOf D.toTotal M ∧ IsAssociative M)
    ↔
    (∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
       (e : FinSupp K V),
       IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
         IsDerivationOf D.toTotal M))
    ∧
    ((∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
       (e : FinSupp K V),
       IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
         IsDerivationOf D.toTotal M)
    ↔
    ((¬ ∀ v : V 0, ∃ u : V 1, D.map 0 u = v) ∨
     (∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v))) := by
  have h14 :
      (∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
         (e : FinSupp K V),
         IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
           IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M) →
      (¬ ∀ v : V 0, ∃ u : V 1, D.map 0 u = v) ∨
        (∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v) := by
    intro ⟨M, e, hgr, he, hder, _, _⟩
    cases Classical.em (∀ v : V 0, ∃ u : V 1, D.map 0 u = v) with
    | inl hs => exact Or.inr (surjective_all_of_surjective_one D M hgr e he hder hs)
    | inr hns => exact Or.inl hns
  have h41 :
      ((¬ ∀ v : V 0, ∃ u : V 1, D.map 0 u = v) ∨
        (∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v)) →
      ∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
        (e : FinSupp K V),
        IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
          IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M := by
    intro h
    rcases h with hns | hs
    · exact exists_comm_assoc_of_not_surjective_one D hns
    · exact exists_comm_assoc_of_surjective_all D hV0 hs
  have h34 :
      (∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
         (e : FinSupp K V),
         IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧ IsDerivationOf D.toTotal M) →
      ((¬ ∀ v : V 0, ∃ u : V 1, D.map 0 u = v) ∨
        (∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v)) := by
    intro ⟨M, e, hgr, he, hder⟩
    cases Classical.em (∀ v : V 0, ∃ u : V 1, D.map 0 u = v) with
    | inl hs => exact Or.inr (surjective_all_of_surjective_one D M hgr e he hder hs)
    | inr hns => exact Or.inl hns
  refine ⟨⟨fun ⟨M, e, h1, h2, h3, h4, _⟩ => ⟨M, e, h1, h2, h3, h4⟩, ?_⟩,
          ⟨fun ⟨M, e, h1, h2, h3, _⟩ => ⟨M, e, h1, h2, h3⟩, ?_⟩,
          ⟨h34, ?_⟩⟩
  · intro ⟨M, e, h1, h2, h3, _⟩
    exact h41 (h34 ⟨M, e, h1, h2, h3⟩)
  · intro h
    obtain ⟨M, e, h1, h2, h3, h4, _⟩ := h41 (h34 h)
    exact ⟨M, e, h1, h2, h3, h4⟩
  · intro h
    obtain ⟨M, e, h1, h2, h3, _, _⟩ := h41 h
    exact ⟨M, e, h1, h2, h3⟩

/-- Theorem 7 (Fomin's Weyl Commutation Relation): Under surjectivity of all `D_n` and `V_0 ≠ {0}`,
    left multiplication `U x := u · x` by `u = FinSupp.of 1 u1` with `D(u) = e` satisfies
    `D(U x) - U(D x) = x` for all `x ∈ ⨁ V_n` (`DU - UD = id`). -/
theorem fomin_weyl_relation
    {K : Type u} [Field K] {V : Nat → Type v} [∀ n, VecSpace K (V n)]
    (D : GradedLowerOp K V)
    (hV0 : ∃ e0 : V 0, e0 ≠ (VecSpace.zero K))
    (hsurj : ∀ n : Nat, ∀ v : V n, ∃ u : V (n + 1), D.map n u = v) :
    ∃ (M : LinearMap K (FinSupp K V) (LinearMap K (FinSupp K V) (FinSupp K V)))
      (e : FinSupp K V) (u : FinSupp K V),
      IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
        IsDerivationOf D.toTotal M ∧ IsAssociative M ∧ IsCommutative M ∧
        ∀ x : FinSupp K V,
          VecSpace.sub K (D.toTotal (M u x)) (M u (D.toTotal x)) = x := by
  obtain ⟨M, e, u1, hgr, hunit, hder, hassoc, hcomm, hDu⟩ :=
    exists_comm_assoc_of_surjective_all_with_section D hV0 hsurj
  refine ⟨M, e, FinSupp.of 1 u1, hgr, hunit, hder, hassoc, hcomm, fun x => ?_⟩
  rw [hder, hDu, (hunit x).1, v_add_sub_cancel_mid]

private def mulTrunc00 (K : Type u) [Field K] :
    LinearMap K (TruncatedSpace K 0) (LinearMap K (TruncatedSpace K 0) (FinSupp K (TruncatedSpace K))) where
  toFun a := {
    toFun := fun b => FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ a b)
    map_add' := fun b1 b2 => by
      change FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ a (@Field.add K _ b1 b2)) = _
      rw [@Field.left_distrib K _ a b1 b2]
      exact LinearMap.map_add (FinSupp.of (K := K) (V := TruncatedSpace K) 0)
        (@Field.mul K _ a b1) (@Field.mul K _ a b2)
    map_smul' := fun c b => by
      change FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ a (@Field.mul K _ c b)) = _
      have hm : @Field.mul K _ a (@Field.mul K _ c b) = @Field.mul K _ c (@Field.mul K _ a b) := by
        rw [← Field.mul_assoc, @Field.mul_comm K _ a c, Field.mul_assoc]
      rw [hm]
      exact LinearMap.map_smul (FinSupp.of (K := K) (V := TruncatedSpace K) 0) c (@Field.mul K _ a b)
  }
  map_add' a1 a2 := by
    apply LinearMap.ext; intro b
    change FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ (@Field.add K _ a1 a2) b) = _
    rw [f_right_distrib]
    exact LinearMap.map_add (FinSupp.of (K := K) (V := TruncatedSpace K) 0)
      (@Field.mul K _ a1 b) (@Field.mul K _ a2 b)
  map_smul' c a := by
    apply LinearMap.ext; intro b
    change FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ (@Field.mul K _ c a) b) = _
    rw [Field.mul_assoc]
    exact LinearMap.map_smul (FinSupp.of (K := K) (V := TruncatedSpace K) 0) c (@Field.mul K _ a b)

private def mulTrunc01 (K : Type u) [Field K] :
    LinearMap K (TruncatedSpace K 0) (LinearMap K (TruncatedSpace K 1) (FinSupp K (TruncatedSpace K))) where
  toFun a := {
    toFun := fun b => FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ a b)
    map_add' := fun b1 b2 => by
      change FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ a (@Field.add K _ b1 b2)) = _
      rw [@Field.left_distrib K _ a b1 b2]
      exact LinearMap.map_add (FinSupp.of (K := K) (V := TruncatedSpace K) 1)
        (@Field.mul K _ a b1) (@Field.mul K _ a b2)
    map_smul' := fun c b => by
      change FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ a (@Field.mul K _ c b)) = _
      have hm : @Field.mul K _ a (@Field.mul K _ c b) = @Field.mul K _ c (@Field.mul K _ a b) := by
        rw [← Field.mul_assoc, @Field.mul_comm K _ a c, Field.mul_assoc]
      rw [hm]
      exact LinearMap.map_smul (FinSupp.of (K := K) (V := TruncatedSpace K) 1) c (@Field.mul K _ a b)
  }
  map_add' a1 a2 := by
    apply LinearMap.ext; intro b
    change FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ (@Field.add K _ a1 a2) b) = _
    rw [f_right_distrib]
    exact LinearMap.map_add (FinSupp.of (K := K) (V := TruncatedSpace K) 1)
      (@Field.mul K _ a1 b) (@Field.mul K _ a2 b)
  map_smul' c a := by
    apply LinearMap.ext; intro b
    change FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ (@Field.mul K _ c a) b) = _
    rw [Field.mul_assoc]
    exact LinearMap.map_smul (FinSupp.of (K := K) (V := TruncatedSpace K) 1) c (@Field.mul K _ a b)

private def mulTrunc10 (K : Type u) [Field K] :
    LinearMap K (TruncatedSpace K 1) (LinearMap K (TruncatedSpace K 0) (FinSupp K (TruncatedSpace K))) :=
  flipBilinear (mulTrunc01 K)

/-- Theorem 8a: Over ANY field `K` with `2 = 0`, the exact same truncated space from Theorem 3
    DOES admit a commutative, associative, unital graded algebra structure (`K[x]/(x^2)`)
    with derivation `D`. -/
theorem char_two_separation
    {K : Type u} [Field K] (h2 : (Field.ofNat 2 : K) = Field.zero) :
    ∃ (M : LinearMap K (FinSupp K (TruncatedSpace K))
            (LinearMap K (FinSupp K (TruncatedSpace K)) (FinSupp K (TruncatedSpace K))))
      (e : FinSupp K (TruncatedSpace K)),
      IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
        IsDerivationOf (truncatedOp K).toTotal M ∧ IsAssociative M ∧ IsCommutative M := by
  let B : ∀ i j : Nat,
      LinearMap K (TruncatedSpace K i)
        (LinearMap K (TruncatedSpace K j) (FinSupp K (TruncatedSpace K))) := fun i j =>
    match i, j with
    | 0, 0 => mulTrunc00 K
    | 0, 1 => mulTrunc01 K
    | 1, 0 => mulTrunc10 K
    | _, _ => (VecSpace.zero K)
  let M := toBilinear B
  let e : FinSupp K (TruncatedSpace K) :=
    FinSupp.of (K := K) (V := TruncatedSpace K) 0 (Field.one : K)
  have hM00 : ∀ a b : TruncatedSpace K 0,
      M (FinSupp.of (K := K) (V := TruncatedSpace K) 0 a)
        (FinSupp.of (K := K) (V := TruncatedSpace K) 0 b) =
      FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ a b) :=
    fun _ _ => toBilinear_of B 0 0 _ _
  have hM01 : ∀ a : TruncatedSpace K 0, ∀ b : TruncatedSpace K 1,
      M (FinSupp.of (K := K) (V := TruncatedSpace K) 0 a)
        (FinSupp.of (K := K) (V := TruncatedSpace K) 1 b) =
      FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ a b) :=
    fun _ _ => toBilinear_of B 0 1 _ _
  have hM10 : ∀ a : TruncatedSpace K 1, ∀ b : TruncatedSpace K 0,
      M (FinSupp.of (K := K) (V := TruncatedSpace K) 1 a)
        (FinSupp.of (K := K) (V := TruncatedSpace K) 0 b) =
      FinSupp.of (K := K) (V := TruncatedSpace K) 1 (@Field.mul K _ b a) :=
    fun _ _ => toBilinear_of B 1 0 _ _
  have hM_zero_hi : ∀ i j (a : TruncatedSpace K i) (b : TruncatedSpace K j),
      2 ≤ i + j → M (FinSupp.of i a) (FinSupp.of j b) = (VecSpace.zero K) := by
    intro i j a b hij
    rw [toBilinear_of]
    match i, j with
    | 0, 0 => omega
    | 0, 1 => omega
    | 1, 0 => omega
    | 0, _ + 2 => rfl
    | 1, _ + 1 => rfl
    | _ + 2, _ => rfl
  have h2_self_zero : ∀ x : FinSupp K (TruncatedSpace K), VecSpace.add K x x = (VecSpace.zero K) := by
    intro x
    have h2def : VecSpace.add K x x = VecSpace.smul (Field.ofNat 2 : K) x := by
      have h2f : (Field.ofNat 2 : K) = Field.add Field.one Field.one := by
        rw [Field.ofNat_succ 1, f_ofNat_one]
      rw [h2f, VecSpace.add_smul, VecSpace.one_smul]
    rw [h2def, h2, v_zero_smul]
  have hgr : IsGradedBilinear M := by
    intro i j a b
    let z : ∀ d : Nat, TruncatedSpace K d := fun d =>
      match d with
      | 0 => Field.zero
      | 1 => Field.zero
      | _ + 2 => PUnit.unit
    have hz : ∀ d : Nat, FinSupp.of (K := K) (V := TruncatedSpace K) d (z d) = (VecSpace.zero K) := by
      intro d
      match d with
      | 0 => exact LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) 0)
      | 1 => exact LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) 1)
      | m + 2 => exact LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 2))
    match i, j with
    | 0, 0 => exact ⟨@Field.mul K _ a b, hM00 a b⟩
    | 0, 1 => exact ⟨@Field.mul K _ a b, hM01 a b⟩
    | 1, 0 => exact ⟨@Field.mul K _ b a, hM10 a b⟩
    | 0, m + 2 =>
      refine ⟨z (0 + (m + 2)), ?_⟩
      rw [hM_zero_hi 0 (m + 2) a b (by omega), hz]
    | 1, m + 1 =>
      refine ⟨z (1 + (m + 1)), ?_⟩
      rw [hM_zero_hi 1 (m + 1) a b (by omega), hz]
    | m + 2, j =>
      refine ⟨z (m + 2 + j), ?_⟩
      rw [hM_zero_hi (m + 2) j a b (by omega), hz]
  have hcomm : IsCommutative M := commutative_of_hom M fun i j a b => by
    match i, j with
    | 0, 0 => rw [hM00, hM00, @Field.mul_comm K _ a b]
    | 0, 1 => rw [hM01, hM10]
    | 1, 0 => rw [hM10, hM01]
    | 0, m + 2 => rw [hM_zero_hi 0 (m + 2) a b (by omega), hM_zero_hi (m + 2) 0 b a (by omega)]
    | 1, m + 1 => rw [hM_zero_hi 1 (m + 1) a b (by omega), hM_zero_hi (m + 1) 1 b a (by omega)]
    | m + 2, j => rw [hM_zero_hi (m + 2) j a b (by omega), hM_zero_hi j (m + 2) b a (by omega)]
  have hunit : HasTwoSidedUnit M e := unit_of_hom M e
    (fun n v => by
      match n with
      | 0 => dsimp [e]; rw [hM00, @Field.one_mul K _ v]
      | 1 => dsimp [e]; rw [hM01, @Field.one_mul K _ v]
      | m + 2 =>
        have hv : v = PUnit.unit := rfl
        dsimp [e]
        rw [hv, hM_zero_hi 0 (m + 2) (Field.one : K) PUnit.unit (by omega),
            LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 2))])
    (fun n v => by
      rw [hcomm]
      match n with
      | 0 => dsimp [e]; rw [hM00, @Field.one_mul K _ v]
      | 1 => dsimp [e]; rw [hM01, @Field.one_mul K _ v]
      | m + 2 =>
        have hv : v = PUnit.unit := rfl
        dsimp [e]
        rw [hv, hM_zero_hi 0 (m + 2) (Field.one : K) PUnit.unit (by omega),
            LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 2))])
  have hder : IsDerivationOf (truncatedOp K).toTotal M := derivation_of_hom _ M fun i j a b => by
    match i, j with
    | 0, 0 =>
      rw [hM00, GradedLowerOp.toTotal_of_zero, GradedLowerOp.toTotal_of_zero,
          GradedLowerOp.toTotal_of_zero, LinearMap.map_zero M, LinearMap.zero_apply,
          LinearMap.map_zero (M _), VecSpace.zero_add]
    | 0, 1 =>
      rw [hM01, GradedLowerOp.toTotal_of_zero, GradedLowerOp.toTotal_of_succ,
          LinearMap.map_zero M, LinearMap.zero_apply, VecSpace.zero_add]
      change FinSupp.of (K := K) (V := TruncatedSpace K) 0 (@Field.mul K _ a b) = _
      rw [GradedLowerOp.toTotal_of_succ]
      exact (hM00 a b).symm
    | 0, m + 2 =>
      have hb : b = PUnit.unit := rfl
      rw [hb, hM_zero_hi 0 (m + 2) a PUnit.unit (by omega),
          (truncatedOp K).toTotal.map_zero, GradedLowerOp.toTotal_of_zero,
          GradedLowerOp.toTotal_of_succ, LinearMap.map_zero M, LinearMap.zero_apply,
          VecSpace.zero_add]
      change (VecSpace.zero K) = M (FinSupp.of (K := K) (V := TruncatedSpace K) 0 a)
        (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 1) (VecSpace.zero K))
      rw [LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 1)),
          LinearMap.map_zero (M _)]
    | 1, 0 =>
      rw [hM10, GradedLowerOp.toTotal_of_zero, LinearMap.map_zero (M _), v_add_zero,
          GradedLowerOp.toTotal_of_succ, GradedLowerOp.toTotal_of_succ]
      exact (hM00 b a).symm.trans (hcomm (FinSupp.of (K := K) (V := TruncatedSpace K) 0 b)
        (FinSupp.of (K := K) (V := TruncatedSpace K) 0 a))
    | 1, 1 =>
      rw [hM_zero_hi 1 1 a b (by omega), (truncatedOp K).toTotal.map_zero,
          GradedLowerOp.toTotal_of_succ, GradedLowerOp.toTotal_of_succ]
      change (VecSpace.zero K) =
        VecSpace.add K (M (FinSupp.of (K := K) (V := TruncatedSpace K) 0 a)
                          (FinSupp.of (K := K) (V := TruncatedSpace K) 1 b))
                       (M (FinSupp.of (K := K) (V := TruncatedSpace K) 1 a)
                          (FinSupp.of (K := K) (V := TruncatedSpace K) 0 b))
      rw [hM01 a b, hM10 a b, @Field.mul_comm K _ b a, h2_self_zero]
    | 1, m + 2 =>
      have hb : b = PUnit.unit := rfl
      rw [hb, hM_zero_hi 1 (m + 2) a PUnit.unit (by omega),
          (truncatedOp K).toTotal.map_zero, GradedLowerOp.toTotal_of_succ,
          GradedLowerOp.toTotal_of_succ]
      change (VecSpace.zero K) =
        VecSpace.add K
          (M (FinSupp.of (K := K) (V := TruncatedSpace K) 0 a)
             (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 2) PUnit.unit))
          (M (FinSupp.of (K := K) (V := TruncatedSpace K) 1 a)
             (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 1) (VecSpace.zero K)))
      rw [hM_zero_hi 0 (m + 2) a PUnit.unit (by omega),
          LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 1)),
          LinearMap.map_zero (M _), VecSpace.zero_add]
    | m + 2, j =>
      have ha : a = PUnit.unit := rfl
      rw [ha, hM_zero_hi (m + 2) j PUnit.unit b (by omega),
          (truncatedOp K).toTotal.map_zero, GradedLowerOp.toTotal_of_succ]
      have hmap0 : (truncatedOp K).map (m + 1) PUnit.unit =
          @VecSpace.zero K ‹Field K› (TruncatedSpace K (m + 1)) (instVecSpaceTruncated K (m + 1)) := rfl
      have h1 : M (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 1) ((truncatedOp K).map (m + 1) PUnit.unit))
                  (FinSupp.of (K := K) (V := TruncatedSpace K) j b) = (VecSpace.zero K) := by
        rw [hmap0, LinearMap.map_zero (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 1)),
            LinearMap.map_zero M, LinearMap.zero_apply]
      have h2d : M (FinSupp.of (K := K) (V := TruncatedSpace K) (m + 2) PUnit.unit)
                   ((truncatedOp K).toTotal (FinSupp.of j b)) = (VecSpace.zero K) := by
        match j with
        | 0 => rw [GradedLowerOp.toTotal_of_zero, LinearMap.map_zero (M _)]
        | j' + 1 =>
          rw [GradedLowerOp.toTotal_of_succ,
              hM_zero_hi (m + 2) j' PUnit.unit ((truncatedOp K).map j' b) (by omega)]
      rw [h1, h2d, VecSpace.zero_add]
  have hassoc : IsAssociative M := associative_of_hom M fun i j k a b c => by
    match i, j, k with
    | 0, 0, 0 => rw [hM00, hM00, hM00, hM00, @Field.mul_assoc K _ a b c]
    | 0, 0, 1 => rw [hM00, hM01, hM01, hM01, @Field.mul_assoc K _ a b c]
    | 0, 0, m + 2 =>
      have hc : c = PUnit.unit := rfl
      rw [hc, hM00, hM_zero_hi 0 (m + 2) _ PUnit.unit (by omega),
          hM_zero_hi 0 (m + 2) _ PUnit.unit (by omega), LinearMap.map_zero (M _)]
    | 0, 1, 0 =>
      rw [hM01, hM10, hM10, hM01, ← @Field.mul_assoc K _ c a b, @Field.mul_comm K _ c a,
          @Field.mul_assoc K _ a c b]
    | 0, 1, m + 1 =>
      rw [hM01, hM_zero_hi 1 (m + 1) _ c (by omega),
          hM_zero_hi 1 (m + 1) b c (by omega), LinearMap.map_zero (M _)]
    | 0, m + 2, k =>
      have hb : b = PUnit.unit := rfl
      rw [hb, hM_zero_hi 0 (m + 2) a PUnit.unit (by omega),
          hM_zero_hi (m + 2) k PUnit.unit c (by omega),
          LinearMap.map_zero M, LinearMap.zero_apply, LinearMap.map_zero (M _)]
    | 1, 0, 0 =>
      rw [hM10, hM10, hM00, hM10, ← @Field.mul_assoc K _ c b a, @Field.mul_comm K _ c b]
    | 1, 0, 1 =>
      rw [hM10, hM01, hM_zero_hi 1 1 _ c (by omega), hM_zero_hi 1 1 a _ (by omega)]
    | 1, 0, m + 2 =>
      rw [hM10, hM_zero_hi 1 (m + 2) _ c (by omega),
          hM_zero_hi 0 (m + 2) b c (by omega), LinearMap.map_zero (M _)]
    | 1, 1, 0 =>
      rw [hM_zero_hi 1 1 a b (by omega), LinearMap.map_zero M, LinearMap.zero_apply,
          hM10, hM_zero_hi 1 1 a _ (by omega)]
    | 1, m + 2, 0 =>
      rw [hM_zero_hi 1 (m + 2) a b (by omega), LinearMap.map_zero M, LinearMap.zero_apply,
          hM_zero_hi (m + 2) 0 b c (by omega), LinearMap.map_zero (M _)]
    | 1, m + 1, k' + 1 =>
      rw [hM_zero_hi 1 (m + 1) a b (by omega), LinearMap.map_zero M, LinearMap.zero_apply,
          hM_zero_hi (m + 1) (k' + 1) b c (by omega), LinearMap.map_zero (M _)]
    | m + 2, j, k =>
      have ha : a = PUnit.unit := rfl
      rw [ha, hM_zero_hi (m + 2) j PUnit.unit b (by omega),
          LinearMap.map_zero M, LinearMap.zero_apply]
      obtain ⟨bc, hbc⟩ := hgr j k b c
      rw [hbc, hM_zero_hi (m + 2) (j + k) PUnit.unit bc (by omega)]
  exact ⟨M, e, hgr, hunit, hder, hassoc, hcomm⟩

/-- Concrete 2-element field `GF(2)` realizing Theorem 8 without any external imports. -/
inductive GF2 : Type
  | zero : GF2
  | one : GF2

instance instFieldGF2 : Field GF2 where
  zero := GF2.zero
  one := GF2.one
  add a b := match a, b with
    | GF2.zero, y => y
    | x, GF2.zero => x
    | GF2.one, GF2.one => GF2.zero
  neg x := x
  sub a b := match a, b with
    | GF2.zero, y => y
    | x, GF2.zero => x
    | GF2.one, GF2.one => GF2.zero
  mul a b := match a, b with
    | GF2.one, GF2.one => GF2.one
    | _, _ => GF2.zero
  inv x := x
  ofNat n := if n % 2 = 0 then GF2.zero else GF2.one
  ofNat_zero := rfl
  ofNat_succ n := by
    cases h : n % 2 with
    | zero =>
      have h1 : (n + 1) % 2 = 1 := by omega
      simp [h1]
    | succ k =>
      have h1 : k = 0 := by omega
      subst h1
      have h2 : (n + 1) % 2 = 0 := by omega
      simp [h2]
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_ne_one := fun h => GF2.noConfusion h
  mul_inv_cancel a ha := by cases a <;> first | rfl | exact absurd rfl ha

theorem GF2_char_two : (Field.ofNat 2 : GF2) = Field.zero := rfl

/-- Theorem 8b: Concrete instantiation on `GF(2)` proving Problem 45's positive answer for
    `(TruncatedSpace GF2, truncatedOp GF2)`. -/
theorem gf2_example :
    ∃ (M : LinearMap GF2 (FinSupp GF2 (TruncatedSpace GF2))
            (LinearMap GF2 (FinSupp GF2 (TruncatedSpace GF2)) (FinSupp GF2 (TruncatedSpace GF2))))
      (e : FinSupp GF2 (TruncatedSpace GF2)),
      IsGradedBilinear M ∧ HasTwoSidedUnit M e ∧
        IsDerivationOf (truncatedOp GF2).toTotal M ∧ IsAssociative M ∧ IsCommutative M :=
  char_two_separation GF2_char_two

end ClassificationAndCharTwo

end ARXM30092Problem45
