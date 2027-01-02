/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Tactic
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Group.Action.Pow

/-!
# Quantum factorials and divided powers

This file defines the quantum factorial `[n]_q! = [1]_q [2]_q ⋯ [n]_q` of the symmetric quantum
integers `[r]_q = (q^r - q^(-r)) / (q - q⁻¹)` in a field, the quantum divided powers
`x^(n) = x^n / [n]_q!` in an algebra over that field, and the corresponding Laurent polynomial
`[n]_v! ∈ ℤ[v, v⁻¹]`.

Quantum factorials are the denominators of the divided powers `x^(n) = x^n / [n]_q!` of the
Chevalley generators of a quantized enveloping algebra. Their nonvanishing is the genericity
hypothesis under which those divided powers exist: `[n]_q! ≠ 0` for every `n` exactly when `q` is
nonzero and not a root of unity. At a root of unity, with `q²` of order `ℓ`, the quantum factorial
`[n]_q!` is nonzero exactly for `n < ℓ`. The field convention makes every quantum integer vanish
when `q - q⁻¹ = 0`, so `[n]_(±1)! = 0` for `n ≥ 1`; the Laurent quantum factorial instead
specializes to `n!` at `v = 1`.

## Main definitions

* `TauCeti.quantumFactorial q n`: the quantum factorial `[n]_q!` in a field.
* `TauCeti.quantumDividedPower q x n`: the quantum divided power `x^(n) = [n]_q!⁻¹ • x^n` in an
  algebra over a field.
* `TauCeti.laurentQuantumFactorial n`: the quantum factorial `[n]_v!` in `ℤ[v, v⁻¹]`.

## Main results

* `TauCeti.quantumInteger_eq_zero_iff_dvd`: if `q ≠ 0` and `q²` is a primitive `ℓ`-th root of
  unity, then `[r]_q = 0` iff `ℓ ∣ r`.
* `TauCeti.forall_quantumFactorial_ne_zero_iff`: `[n]_q! ≠ 0` for all `n` iff `q` is a generic
  quantum parameter, that is, nonzero and not a root of unity.
* `TauCeti.quantumFactorial_ne_zero_iff_lt`: if `q²` is a primitive `ℓ`-th root of unity with
  `ℓ > 0`, then `[n]_q! ≠ 0` iff `n < ℓ`.
* `TauCeti.quantumBinomial_mul_quantumFactorial_mul_quantumFactorial`: for `k ≤ n`,
  `[n choose k]_q [k]_q! [n - k]_q! = [n]_q!`, with no hypothesis on `q`.
* `TauCeti.quantumBinomial_ne_zero_of_quantumFactorial_ne_zero`: if `[n]_q! ≠ 0`, then
  `[n choose k]_q ≠ 0` for `k ≤ n`.
* `TauCeti.inv_quantumFactorial_smul_add_pow` and `TauCeti.quantumDividedPower_add`: the
  divided-power form of the `q`-binomial theorem, `(x + y)^(n) = ∑_k q^(k(n-k)) x^(k) y^(n-k)`
  when `y x = q² x y` and `[n]_q! ≠ 0`.
* `TauCeti.quantumDividedPower_mul_quantumDividedPower`:
  `x^(a) x^(b) = [a + b choose a]_q x^(a + b)` when `[a + b]_q! ≠ 0`.
* `TauCeti.laurentEval_laurentQuantumFactorial` and
  `TauCeti.laurentEval_one_laurentQuantumFactorial`: `[n]_v!` specializes to `[n]_q!` at `v = q`
  in a field when `q - q⁻¹ ≠ 0`, and to `n!` at `v = 1` in any ring; in particular `[n]_v! ≠ 0`
  (`TauCeti.laurentQuantumFactorial_ne_zero`).
* `RingHom.map_laurentEval_laurentQuantumFactorial`: a ring homomorphism `f` to a field with
  `f u - (f u)⁻¹ ≠ 0` sends the value of `[n]_v!` at a unit `u` of a ring to `[n]_(f u)!`.
* `TauCeti.algebraMap_laurentEval_laurentQuantumFactorial`: the image of `[n]!` in `v^d` under
  `ℤ[v, v⁻¹] → K` is `[n]!` in `q^d`, when the latter is nonzero.
* `TauCeti.algebraMap_laurentEval_laurentQuantumFactorial_two`: the image of `[2]!` in the parameter
  `v^d` in a ring `R`, not necessarily commutative, with a `ℤ[v, v⁻¹]`-algebra structure; it is
  zero if `v^(2d) = -1` in `R`
  (`TauCeti.algebraMap_laurentEval_laurentQuantumFactorial_two_eq_zero`).
* `TauCeti.algebraMap_laurentEval_laurentQuantumFactorial_of_algebraMap_T_eq_one`: the image of
  `[n]!` in the parameter `v^d` in such a ring `R` is `n!` if `v^d = 1` in `R`.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, Chapter 0, for
  quantum factorials and the symmetric normalization.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Section 1.3, for
  quantum factorials and divided powers.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-! ### Vanishing of quantum integers at roots of unity -/

/-- If `q ≠ 0` and `q²` is a primitive `ℓ`-th root of unity, then the quantum integer `[r]_q`
vanishes exactly when `ℓ ∣ r`. For `ℓ = 1`, that is `q = ±1`, every quantum integer vanishes by
the field convention. -/
theorem quantumInteger_eq_zero_iff_dvd {q : K} (hq : q ≠ 0) {ℓ : ℕ}
    (h : IsPrimitiveRoot (q ^ 2) ℓ) (r : ℤ) :
    quantumInteger q r = 0 ↔ (ℓ : ℤ) ∣ r := by
  have hu : IsPrimitiveRoot (Units.mk0 (q ^ 2) (pow_ne_zero 2 hq)) ℓ :=
    IsPrimitiveRoot.coe_units_iff.mp h
  rw [← hu.zpow_eq_one_iff_dvd]
  simp only [← Units.val_eq_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  simpa [zpow_mul] using quantumInteger_eq_zero_iff hq r

/-! ### Quantum factorials in a field -/

/-- The quantum factorial `[n]_q! = [1]_q [2]_q ⋯ [n]_q` of the symmetric quantum integers. -/
noncomputable def quantumFactorial (q : K) (n : ℕ) : K :=
  ∏ j ∈ range n, quantumInteger q (j + 1)

/-- The defining product formula for the quantum factorial. -/
theorem quantumFactorial_def (q : K) (n : ℕ) :
    quantumFactorial q n = ∏ j ∈ range n, quantumInteger q (j + 1) :=
  (rfl)

/-- `[0]_q! = 1`. -/
@[simp]
theorem quantumFactorial_zero (q : K) : quantumFactorial q 0 = 1 := by
  simp [quantumFactorial_def]

/-- `[n + 1]_q! = [n]_q! [n + 1]_q`. -/
theorem quantumFactorial_succ (q : K) (n : ℕ) :
    quantumFactorial q (n + 1) = quantumFactorial q n * quantumInteger q (n + 1) := by
  simp [quantumFactorial_def, prod_range_succ]

/-- `[1]_q! = [1]_q`, which is `1` when `q - q⁻¹ ≠ 0`. -/
@[simp]
theorem quantumFactorial_one (q : K) : quantumFactorial q 1 = quantumInteger q 1 := by
  simp [quantumFactorial_def]

/-- Replacing the parameter by its inverse leaves every quantum factorial unchanged. -/
@[simp]
theorem quantumFactorial_inv (q : K) (n : ℕ) : quantumFactorial q⁻¹ n = quantumFactorial q n := by
  simp [quantumFactorial_def]

/-- The quantum factorial `[n]_q!` vanishes exactly when one of its factors `[j + 1]_q`,
`j < n`, does. -/
theorem quantumFactorial_eq_zero_iff {q : K} {n : ℕ} :
    quantumFactorial q n = 0 ↔ ∃ j < n, quantumInteger q (j + 1) = 0 := by
  simp [quantumFactorial_def, prod_eq_zero_iff]

/-- Nonvanishing of quantum factorials passes to smaller indices: if `[n]_q! ≠ 0` and `m ≤ n`,
then `[m]_q! ≠ 0`. -/
theorem quantumFactorial_ne_zero_of_le {q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : quantumFactorial q n ≠ 0) : quantumFactorial q m ≠ 0 := by
  rw [ne_eq, quantumFactorial_eq_zero_iff] at hn ⊢
  rintro ⟨j, hj, h⟩
  exact hn ⟨j, hj.trans_le hmn, h⟩

/-- Every positive integer index bounded by a nonvanishing quantum factorial has a nonzero
quantum integer. -/
theorem quantumInteger_ne_zero_of_quantumFactorial_ne_zero {q : K} {m : ℕ}
    (hq : quantumFactorial q m ≠ 0) {k : ℤ} (h1 : 1 ≤ k) (hk : k ≤ m) :
    quantumInteger q k ≠ 0 := by
  intro hzero
  apply hq
  refine quantumFactorial_eq_zero_iff.mpr ⟨k.toNat - 1, by omega, ?_⟩
  have hkcast : ((k.toNat - 1 : ℕ) : ℤ) + 1 = k := by omega
  rwa [hkcast]

/-- A nonzero quantum factorial `[n]_q!` with `n ≥ 1` forces the defining denominator
`q - q⁻¹` of the quantum integers to be nonzero. -/
theorem sub_inv_ne_zero_of_quantumFactorial_ne_zero {q : K} {n : ℕ} (hn₀ : n ≠ 0)
    (hn : quantumFactorial q n ≠ 0) : q - q⁻¹ ≠ 0 := by
  intro hd
  refine quantumFactorial_ne_zero_of_le (Nat.one_le_iff_ne_zero.mpr hn₀) hn ?_
  simp [quantumInteger_def, hd]

/-- A nonzero quantum factorial `[n]_q!` with `n ≥ 1` forces `q ≠ 0`. -/
theorem ne_zero_of_quantumFactorial_ne_zero {q : K} {n : ℕ} (hn₀ : n ≠ 0)
    (hn : quantumFactorial q n ≠ 0) : q ≠ 0 :=
  ne_zero_of_sub_inv_ne_zero (sub_inv_ne_zero_of_quantumFactorial_ne_zero hn₀ hn)

/-- A nonzero quantum factorial `[n]_q!` with `n ≥ 1` forces `q² ≠ 1`. -/
theorem sq_ne_one_of_quantumFactorial_ne_zero {q : K} {n : ℕ} (hn₀ : n ≠ 0)
    (hn : quantumFactorial q n ≠ 0) : q ^ 2 ≠ 1 :=
  (sub_inv_eq_zero_iff (ne_zero_of_quantumFactorial_ne_zero hn₀ hn)).not.1
    (sub_inv_ne_zero_of_quantumFactorial_ne_zero hn₀ hn)

/-- `[2]_q! = q + q⁻¹` when `q² ≠ 1`. -/
theorem quantumFactorial_two {q : K} (hq : q ^ 2 ≠ 1) : quantumFactorial q 2 = q + q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | h0
  · simp [quantumFactorial_succ, quantumInteger_def]
  · have h : q - q⁻¹ ≠ 0 := (sub_inv_eq_zero_iff h0).not.2 hq
    simp [quantumFactorial_succ, one_add_one_eq_two, quantumInteger_one h, quantumInteger_two h]

/-- If `[2]_q! ≠ 0`, then no `u` with `u + u⁻¹ = q + q⁻¹` is zero. -/
theorem ne_zero_of_add_inv_eq_of_quantumFactorial_two_ne_zero {q u : K}
    (h2 : quantumFactorial q 2 ≠ 0) (hu : u + u⁻¹ = q + q⁻¹) : u ≠ 0 := by
  rintro rfl
  rw [quantumFactorial_two (sq_ne_one_of_quantumFactorial_ne_zero two_ne_zero h2), ← hu,
    inv_zero, add_zero] at h2
  exact h2 rfl

/-- A nonzero quantum factorial `[n + 1]_q!` forces its last factor `[n + 1]_q` to be nonzero. -/
theorem quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero {q : K} {n : ℕ}
    (hn : quantumFactorial q (n + 1) ≠ 0) : quantumInteger q ((n : ℤ) + 1) ≠ 0 := by
  rw [quantumFactorial_succ] at hn; exact_mod_cast right_ne_zero_of_mul hn

/-- If `[n + 1]_q! ≠ 0`, then `(∑ k ≤ n, q^(-2k)) / [n + 1]_q = q⁻ⁿ`. -/
theorem sum_range_zpow_neg_two_pow_div_quantumInteger {q : K} {n : ℕ}
    (hn : quantumFactorial q (n + 1) ≠ 0) :
    (∑ k ∈ range (n + 1), (q ^ (-2 : ℤ)) ^ k) / quantumInteger q (n + 1) = q ^ (-n : ℤ) := by
  rw [sum_range_zpow_neg_two_pow_eq_zpow_neg_mul_quantumInteger
    (sub_inv_ne_zero_of_quantumFactorial_ne_zero n.succ_ne_zero hn),
    mul_div_cancel_right₀ _ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hn)]

/-- Quantum factorials do not vanish at a generic quantum parameter. -/
@[simp] theorem quantumFactorial_ne_zero {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    quantumFactorial q n ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => quantumInteger_ne_zero hq (by omega)

/-- **Genericity through quantum factorials**: all quantum factorials `[n]_q!` are nonzero exactly
when `q` is a generic quantum parameter, that is, nonzero and not a root of unity. -/
theorem forall_quantumFactorial_ne_zero_iff {q : K} :
    (∀ n, quantumFactorial q n ≠ 0) ↔ IsGenericQuantumParameter q := by
  refine ⟨fun h => ?_, quantumFactorial_ne_zero⟩
  have hq := ne_zero_of_sub_inv_ne_zero
    (sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero (h 1))
  refine isGenericQuantumParameter_iff.mpr ⟨hq, fun n hn hpow => h n ?_⟩
  -- The factor `[n]_q` of `[n]_q!` vanishes, because `q^(2n) = (q^n)^2 = 1`.
  refine quantumFactorial_eq_zero_iff.mpr ⟨n - 1, by omega, ?_⟩
  rw [Nat.cast_pred (by omega), sub_add_cancel, quantumInteger_eq_zero_iff hq]
  simp [mul_comm, zpow_mul, hpow]

/-- **Quantum factorials at a root of unity**: if `q²` is a primitive `ℓ`-th root of unity with
`ℓ > 0`, then `[n]_q! ≠ 0` exactly when `n < ℓ`. -/
theorem quantumFactorial_ne_zero_iff_lt {q : K} {ℓ : ℕ} (h : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 0 < ℓ) {n : ℕ} : quantumFactorial q n ≠ 0 ↔ n < ℓ := by
  have hq : q ≠ 0 := fun hq => by simpa [hq, hℓ.ne'] using h.pow_eq_one
  have key (j : ℕ) : quantumInteger q (j + 1) = 0 ↔ ℓ ∣ j + 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_add_one]
    exact quantumInteger_eq_zero_iff_dvd hq h _
  simp only [ne_eq, quantumFactorial_eq_zero_iff, key, not_exists, not_and]
  refine ⟨fun hn => ?_, fun hn j hj hdvd => ?_⟩
  · by_contra! hle
    exact hn (ℓ - 1) (by omega) (by rw [Nat.sub_add_cancel hℓ])
  · exact absurd (Nat.le_of_dvd j.succ_pos hdvd) (by omega)

/-- Ring homomorphisms between fields commute with the quantum factorials. -/
@[simp]
theorem _root_.RingHom.map_quantumFactorial {L : Type*} [Field L] (φ : K →+* L) (q : K) (n : ℕ) :
    φ (quantumFactorial q n) = quantumFactorial (φ q) n := by
  simp [quantumFactorial_def]

-- At `q = 2` over `ℚ`: `[3]_2! = 1 · 5/2 · 21/4 = 105/8`.
example : quantumFactorial (2 : ℚ) 3 = 105 / 8 := by
  norm_num [quantumFactorial_def, prod_range_succ, quantumInteger_def]

-- At `q = 1` the field convention gives `[1]_1 = 0/0 = 0`, so `[1]_1! = 0`.
example : quantumFactorial (1 : ℚ) 1 = 0 := by
  simp [quantumInteger_def]

/-! ### Quantum binomial coefficients as quotients of quantum factorials -/

/-- The quantum binomial coefficient times the two complementary quantum factorials is the
quantum factorial: `[n choose k]_q [k]_q! [n - k]_q! = [n]_q!` for `k ≤ n`. This holds for every
parameter `q`, including those at which quantum factorials vanish. -/
theorem quantumBinomial_mul_quantumFactorial_mul_quantumFactorial (q : K) {n k : ℕ}
    (hk : k ≤ n) :
    quantumBinomial q n k * quantumFactorial q k * quantumFactorial q (n - k) =
      quantumFactorial q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- Absorb the factor `[k + 1]_q` into the binomial, and extract `[n - k]_q` from
    -- `[n - k]_q!`.
    have habs := quantumBinomial_succ_right_eq q n k
    have hfac := quantumFactorial_succ q (n - (k + 1))
    rw [show n - (k + 1) + 1 = n - k by omega, Nat.cast_sub (by omega : k + 1 ≤ n),
      show ((n : ℤ) - (k + 1 : ℕ) + 1) = n - k by push_cast; ring] at hfac
    rw [← ih (by omega), quantumFactorial_succ, hfac]
    linear_combination quantumFactorial q k * quantumFactorial q (n - (k + 1)) * habs

/-- `[r]! [j choose r] [j - r] = [r + 1]! [j choose r + 1]`, for every `j` and `r`: the step from
the `r`th to the `(r + 1)`st power of an operator lowering a degree `j` by `[j]`. -/
theorem quantumFactorial_mul_quantumBinomial_mul_quantumInteger (q : K) (j r : ℕ) :
    quantumFactorial q r * quantumBinomial q j r * quantumInteger q ((j - r : ℕ) : ℤ) =
      quantumFactorial q (r + 1) * quantumBinomial q j (r + 1) := by
  rcases lt_or_ge j r with h | h
  · simp [quantumBinomial_eq_zero_of_lt q h,
      quantumBinomial_eq_zero_of_lt q (h.trans r.lt_succ_self)]
  rw [Nat.cast_sub h, quantumFactorial_succ]
  linear_combination -quantumFactorial q r * quantumBinomial_succ_right_eq q j r

/-- When `[n]_q! ≠ 0`, the quantum binomial coefficient is the quotient of quantum factorials
`[n choose k]_q = [n]_q! / ([k]_q! [n - k]_q!)` for `k ≤ n`. -/
theorem quantumBinomial_eq_div {q : K} {n k : ℕ} (hn : quantumFactorial q n ≠ 0) (hk : k ≤ n) :
    quantumBinomial q n k =
      quantumFactorial q n / (quantumFactorial q k * quantumFactorial q (n - k)) := by
  rw [eq_div_iff (mul_ne_zero (quantumFactorial_ne_zero_of_le hk hn)
      (quantumFactorial_ne_zero_of_le (Nat.sub_le n k) hn)), ← mul_assoc,
    quantumBinomial_mul_quantumFactorial_mul_quantumFactorial q hk]

/-- If `[n]_q! ≠ 0`, the quantum binomial coefficients `[n choose k]_q` with `k ≤ n` are nonzero. -/
theorem quantumBinomial_ne_zero_of_quantumFactorial_ne_zero {q : K} {n k : ℕ}
    (hn : quantumFactorial q n ≠ 0) (hk : k ≤ n) : quantumBinomial q n k ≠ 0 := by
  rw [quantumBinomial_eq_div hn hk]
  exact div_ne_zero hn (mul_ne_zero (quantumFactorial_ne_zero_of_le hk hn)
    (quantumFactorial_ne_zero_of_le (Nat.sub_le _ _) hn))

/-- **The divided-power `q`-binomial theorem**: if `y x = q² x y` and `[n]_q! ≠ 0`, then the
divided power `(x + y)^(n) = (x + y)^n / [n]_q!` expands as
`∑_k q^(k(n-k)) x^(k) y^(n-k)`, with `x^(k) = x^k / [k]_q!`. -/
theorem inv_quantumFactorial_smul_add_pow {A : Type*} [Semiring A] [Algebra K A] {q : K}
    {x y : A} (h : y * x = q ^ 2 • (x * y)) {n : ℕ} (hn : quantumFactorial q n ≠ 0) :
    (quantumFactorial q n)⁻¹ • (x + y) ^ n = ∑ k ∈ range (n + 1),
      q ^ (k * (n - k)) •
        ((quantumFactorial q k)⁻¹ • x ^ k * (quantumFactorial q (n - k))⁻¹ • y ^ (n - k)) := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  have hq := ne_zero_of_sub_inv_ne_zero (sub_inv_ne_zero_of_quantumFactorial_ne_zero hn₀ hn)
  rw [add_pow_of_mul_eq_smul_mul hq h, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [smul_mul_smul_comm, smul_smul, smul_smul, quantumBinomial_eq_div hn hkn]
  congr 1
  have := quantumFactorial_ne_zero_of_le hkn hn
  have := quantumFactorial_ne_zero_of_le (Nat.sub_le n k) hn
  field_simp

/-! ### Quantum divided powers in an algebra -/

section DividedPower

variable {A : Type*} [Semiring A] [Algebra K A]

/-- The quantum divided power `x^(n) = [n]_q!⁻¹ • x^n` of an element `x` in a `K`-algebra. -/
noncomputable def quantumDividedPower (q : K) (x : A) (n : ℕ) : A :=
  (quantumFactorial q n)⁻¹ • x ^ n

theorem quantumDividedPower_def (q : K) (x : A) (n : ℕ) :
    quantumDividedPower q x n = (quantumFactorial q n)⁻¹ • x ^ n := (rfl)

/-- `x^(n + 1) = [n + 1]_q⁻¹ x x^(n)` for every `q`: if `[n + 1]_q! = 0`, both sides are `0`. -/
theorem quantumDividedPower_succ (q : K) (x : A) (n : ℕ) : quantumDividedPower q x (n + 1) =
    (quantumInteger q ((n : ℤ) + 1))⁻¹ • (x * quantumDividedPower q x n) := by
  simp only [quantumDividedPower_def, quantumFactorial_succ, pow_succ', mul_smul_comm, smul_smul,
    mul_inv_rev]

@[simp] theorem quantumDividedPower_zero (q : K) (x : A) : quantumDividedPower q x 0 = 1 := by
  simp [quantumDividedPower_def]
@[simp] theorem quantumDividedPower_one {q : K} (hq : q - q⁻¹ ≠ 0) (x : A) :
    quantumDividedPower q x 1 = x := by simp [quantumDividedPower_def, hq]
@[simp] theorem quantumDividedPower_zero_elem (q : K) {n : ℕ} (hn : n ≠ 0) :
    quantumDividedPower q (0 : A) n = 0 := by simp [quantumDividedPower_def, zero_pow hn]
@[simp] theorem quantumDividedPower_inv (q : K) (x : A) (n : ℕ) :
    quantumDividedPower q⁻¹ x n = quantumDividedPower q x n := by simp [quantumDividedPower_def]
@[simp] theorem quantumDividedPower_smul (q c : K) (x : A) (n : ℕ) :
    quantumDividedPower q (c • x) n = c ^ n • quantumDividedPower q x n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, smul_pow, smul_comm]
/-- An element of a module killed by `x^N` is killed by the divided powers `x^(n)`, `n ≥ N`. -/
theorem quantumDividedPower_smul_eq_zero_of_le {M : Type*} [AddCommMonoid M] [Module K M]
    [Module A M] [IsScalarTower K A M] {x : A} {m : M} {N n : ℕ} (h : x ^ N • m = 0) (hn : N ≤ n)
    (q : K) : quantumDividedPower q x n • m = 0 := by
  rw [quantumDividedPower_def, smul_assoc, pow_smul_eq_zero_of_le hn h, smul_zero]
@[simp] theorem map_quantumDividedPower {B F : Type*} [Semiring B] [Algebra K B]
    [FunLike F A B] [AlgHomClass F K A B] (f : F) (q : K) (x : A) (n : ℕ) :
    f (quantumDividedPower q x n) = quantumDividedPower q (f x) n := by
  simp [quantumDividedPower_def]

/-- A multiplicative map that is semilinear along `σ : K →+* L` sends the quantum divided powers of
`x` at a parameter `t` to the quantum divided powers of the image of `x` at `σ t`. -/
theorem _root_.RingHom.map_quantumDividedPower_of_map_smul {L B F : Type*} [Field L]
    [Semiring B] [Algebra L B] [FunLike F A B] [MonoidHomClass F A B] (σ : K →+* L) (f : F)
    (hf : ∀ (c : K) (x : A), f (c • x) = σ c • f x) (t : K) (x : A) (n : ℕ) :
    f (quantumDividedPower t x n) = quantumDividedPower (σ t) (f x) n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, hf, map_pow, map_inv₀,
    RingHom.map_quantumFactorial]

@[simp] theorem op_quantumDividedPower (q : K) (x : A) (n : ℕ) :
    MulOpposite.op (quantumDividedPower q x n) = quantumDividedPower q (MulOpposite.op x) n := by
  simp [quantumDividedPower_def, MulOpposite.op_pow]
@[simp] theorem unop_quantumDividedPower (q : K) (x : Aᵐᵒᵖ) (n : ℕ) :
    MulOpposite.unop (quantumDividedPower q x n) =
      quantumDividedPower q (MulOpposite.unop x) n := by simp [quantumDividedPower_def]

/-- For any `K`-scalar-closed `SetLike.GradedMonoid` family `𝒜 : ι → S` (`[SMulMemClass S K A]`,
without requiring an internal direct-sum decomposition), the `n`-th quantum divided power of an
element in `𝒜 c` lies in `𝒜 (n • c)` for any parameter `u : K`, even when `[n]_u! = 0` (where
the divided power vanishes). -/
theorem quantumDividedPower_mem_graded {ι S : Type*} [AddMonoid ι]
    [SetLike S A] [SMulMemClass S K A] {𝒜 : ι → S} [SetLike.GradedMonoid 𝒜]
    (u : K) {c : ι} {x : A} (hx : x ∈ 𝒜 c) (n : ℕ) :
    quantumDividedPower u x n ∈ 𝒜 (n • c) := by
  rw [quantumDividedPower_def]
  exact SMulMemClass.smul_mem _ (SetLike.pow_mem_graded n hx)

/-- A subalgebra contains the quantum divided powers of its elements. -/
theorem _root_.Subalgebra.quantumDividedPower_mem (S : Subalgebra K A) {x : A} (hx : x ∈ S)
    (q : K) (n : ℕ) : quantumDividedPower q x n ∈ S := by
  rw [quantumDividedPower_def]; exact S.smul_mem (S.pow_mem hx n) _

/-- The `n`-th quantum divided power of a homogeneous direct-sum injection
`DirectSum.of (fun c => 𝒜 c) c x` equals the direct-sum injection of the underlying divided power
`quantumDividedPower u (x : A) n` into degree `n • c`. -/
@[simp]
theorem quantumDividedPower_of {Γ : Type*} [AddMonoid Γ] [DecidableEq Γ]
    {𝒜 : Γ → Submodule K A} [SetLike.GradedMonoid 𝒜]
    (u : K) (c : Γ) (x : 𝒜 c) (n : ℕ) :
    quantumDividedPower u (DirectSum.of (fun c => 𝒜 c) c x) n =
      DirectSum.of (fun c => 𝒜 c) (n • c)
        ⟨quantumDividedPower u (x : A) n, quantumDividedPower_mem_graded u x.property n⟩ := by
  simp only [quantumDividedPower_def, DirectSum.ofPow, ← DirectSum.of_smul]
  exact congrArg (DirectSum.of (fun c => ↥(𝒜 c)) (n • c))
    (Subtype.ext (by simp only [SetLike.val_smul, SetLike.coe_gnpow]))

open scoped TensorProduct in
/-- The quantum divided power of a pure tensor `u ⊗ₜ[K] v` in `A ⊗[K] B`, placing the divided
power on the left factor: `(u ⊗ₜ v)^(n) = u^(n) ⊗ₜ v^n`. -/
theorem quantumDividedPower_tmul_left {B : Type*} [Semiring B] [Algebra K B]
    (q : K) (u : A) (v : B) (n : ℕ) :
    quantumDividedPower q (u ⊗ₜ[K] v) n = quantumDividedPower q u n ⊗ₜ[K] (v ^ n) := by
  rw [quantumDividedPower_def, Algebra.TensorProduct.tmul_pow, TensorProduct.smul_tmul',
    ← quantumDividedPower_def]

open scoped TensorProduct in
/-- The quantum divided power of a pure tensor `u ⊗ₜ[K] v` in `A ⊗[K] B`, placing the divided
power on the right factor: `(u ⊗ₜ v)^(n) = u^n ⊗ₜ v^(n)`. -/
theorem quantumDividedPower_tmul_right {B : Type*} [Semiring B] [Algebra K B]
    (q : K) (u : A) (v : B) (n : ℕ) :
    quantumDividedPower q (u ⊗ₜ[K] v) n = (u ^ n) ⊗ₜ[K] quantumDividedPower q v n := by
  rw [quantumDividedPower_def, Algebra.TensorProduct.tmul_pow, ← TensorProduct.tmul_smul,
    ← quantumDividedPower_def]

theorem quantumFactorial_smul_quantumDividedPower {q : K} {n : ℕ}
    (hn : quantumFactorial q n ≠ 0) (x : A) :
    quantumFactorial q n • quantumDividedPower q x n = x ^ n := by
  rw [quantumDividedPower_def, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- The divided powers `x^(n)` are `0` if `[n]_q! = 0`, by the convention `0⁻¹ = 0`. -/
theorem quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero {q : K} {n : ℕ}
    (h : quantumFactorial q n = 0) (x : A) : quantumDividedPower q x n = 0 := by
  rw [quantumDividedPower_def, h, inv_zero, zero_smul]

/-- Let `x` and `y` be elements of algebras over `K`. Either one of `x^(a)` and `y^(b)` is `0`, or
`[max a b]_q! ≠ 0`. So an identity for a product of divided powers that is proved for
`[max a b]_q! ≠ 0` can be used in all cases. -/
theorem quantumDividedPower_cases {B : Type*} [Semiring B] [Algebra K B] (q : K) (x : A) (y : B)
    (a b : ℕ) : quantumDividedPower q x a = 0 ∨ quantumDividedPower q y b = 0 ∨
      quantumFactorial q (max a b) ≠ 0 := by
  by_cases ha : quantumFactorial q a = 0
  · exact .inl (quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero ha x)
  by_cases hb : quantumFactorial q b = 0
  · exact .inr (.inl (quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero hb y))
  · exact .inr (.inr (by rcases max_choice a b with h | h <;> rwa [h]))

/-- An element of a module killed by the divided power `x^(N)` is killed by the divided powers
`x^(n)`, `n ≥ N`. This includes the case `[N]_q! = 0`, in which all of them are `0`. -/
theorem quantumDividedPower_smul_eq_zero_mono {M : Type*} [AddCommMonoid M] [Module K M]
    [Module A M] [IsScalarTower K A M] {q : K} {x : A} {m : M} {N n : ℕ}
    (h : quantumDividedPower q x N • m = 0) (hn : N ≤ n) : quantumDividedPower q x n • m = 0 := by
  by_cases h0 : quantumFactorial q n = 0
  · rw [quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero h0, zero_smul]
  · refine quantumDividedPower_smul_eq_zero_of_le ?_ hn q
    rw [← quantumFactorial_smul_quantumDividedPower (quantumFactorial_ne_zero_of_le hn h0) x,
      smul_assoc, h, smul_zero]

/-- Divided powers of an element commuting with `y` commute with `y`. -/
theorem _root_.Commute.quantumDividedPower_left {x y : A} (h : Commute x y) (q : K) (n : ℕ) :
    Commute (quantumDividedPower q x n) y := by
  rw [quantumDividedPower_def]; exact (h.pow_left n).smul_left _

/-- At `q = 0` every divided power of positive order vanishes, since `[1]_0 = 0`. -/
theorem quantumDividedPower_zero_left_of_ne_zero (x : A) {m : ℕ} (hm : m ≠ 0) :
    quantumDividedPower (0 : K) x m = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  simp [quantumDividedPower_def, quantumFactorial_succ, quantumInteger_def]

/-- `q^(-2n) qᵐ = q^(m - 2n)` as factors of a divided power `x^(n)`. For `q = 0` and `n ≠ 0` the
two numbers can differ, but then `x^(n) = 0`. -/
theorem zpow_mul_zpow_smul_quantumDividedPower (q : K) (x : A) (m : ℤ) (n : ℕ) :
    (q ^ (-2 * n : ℤ) * q ^ m) • quantumDividedPower q x n =
      q ^ (m - 2 * n) • quantumDividedPower q x n := by
  rcases eq_or_ne q 0 with rfl | hq
  · cases n with
    | zero => simp
    | succ n => simp [quantumDividedPower_zero_left_of_ne_zero x n.succ_ne_zero]
  · rw [← zpow_add₀ hq]
    congr 2; ring

/-- Commuting an element past a quantum divided power under `u x = c • (x u)`. -/
theorem mul_quantumDividedPower_of_mul_eq_smul_mul (q : K) {c : K} {u x : A}
    (h : u * x = c • (x * u)) (n : ℕ) :
    u * quantumDividedPower q x n = c ^ n • (quantumDividedPower q x n * u) := by
  rw [quantumDividedPower_def, mul_smul_comm, mul_pow_of_mul_eq_smul_mul h,
    smul_mul_assoc, smul_comm]

theorem quantumDividedPower_mul_of_mul_eq_smul_mul (q : K) {c : K} {u x : A}
    (h : x * u = c • (u * x)) (n : ℕ) :
    quantumDividedPower q x n * u = c ^ n • (u * quantumDividedPower q x n) := by
  rw [quantumDividedPower_def, smul_mul_assoc, pow_mul_of_mul_eq_smul_mul h, mul_smul_comm,
    smul_comm]

/-- If `x * y = c • (y * x)`, their quantum divided powers commute up to the factor
`c ^ (m * n)`, even for independent parameters `u` and `v`. -/
theorem quantumDividedPower_mul_quantumDividedPower_of_mul_eq_smul_mul (u v : K)
    {c : K} {x y : A} (h : x * y = c • (y * x)) (m n : ℕ) :
    quantumDividedPower u x m * quantumDividedPower v y n =
      c ^ (m * n) • (quantumDividedPower v y n * quantumDividedPower u x m) := by
  rw [mul_quantumDividedPower_of_mul_eq_smul_mul v
    (quantumDividedPower_mul_of_mul_eq_smul_mul u h m), pow_mul]

theorem quantumDividedPower_mul_of_mul_eq_sq_smul_mul (q : K) {r : K} {u x : A}
    (h : x * u = r ^ 2 • (u * x)) (n : ℕ) :
    quantumDividedPower q (u * x) n = r ^ (n * (n - 1)) • (u ^ n * quantumDividedPower q x n) := by
  rw [quantumDividedPower_def, mul_pow_of_mul_eq_sq_smul_mul h, quantumDividedPower_def,
    mul_smul_comm, smul_comm]

theorem quantumDividedPower_mul_of_mul_eq_sq_smul_mul' (q : K) {r : K} {u x : A}
    (h : u * x = r ^ 2 • (x * u)) (n : ℕ) :
    quantumDividedPower q (x * u) n = r ^ (n * (n - 1)) • (quantumDividedPower q x n * u ^ n) := by
  apply MulOpposite.op_injective
  have hop : MulOpposite.op x * MulOpposite.op u = r ^ 2 • (MulOpposite.op u * MulOpposite.op x) :=
    by simpa only [← MulOpposite.op_mul, MulOpposite.op_smul] using congrArg MulOpposite.op h
  simpa only [MulOpposite.op_mul, MulOpposite.op_smul, ← MulOpposite.op_pow,
    op_quantumDividedPower] using quantumDividedPower_mul_of_mul_eq_sq_smul_mul q hop n

/-- A product of three divided powers is the product of the powers, divided by the product of the
three quantum factorials. -/
theorem quantumDividedPower_mul_mul_eq_smul (q : K) (a b c : A) (x y z : ℕ) :
    quantumDividedPower q a x * quantumDividedPower q b y * quantumDividedPower q c z =
      (quantumFactorial q x * quantumFactorial q y * quantumFactorial q z)⁻¹ •
        (a ^ x * b ^ y * c ^ z) := by
  simp only [quantumDividedPower_def, smul_mul_smul_comm, mul_inv]

/-- Product of two quantum divided powers of the same element:
`x^(a) x^(b) = [a + b choose a]_q • x^(a + b)` when `[a + b]_q! ≠ 0`. -/
theorem quantumDividedPower_mul_quantumDividedPower {q : K} (x : A) {a b : ℕ}
    (hab : quantumFactorial q (a + b) ≠ 0) :
    quantumDividedPower q x a * quantumDividedPower q x b =
      quantumBinomial q (a + b) a • quantumDividedPower q x (a + b) := by
  have := quantumFactorial_ne_zero_of_le (Nat.le_add_right a b) hab
  have := quantumFactorial_ne_zero_of_le (Nat.le_add_left b a) hab
  rw [quantumDividedPower_def, quantumDividedPower_def, quantumDividedPower_def,
    smul_mul_smul_comm, ← pow_add, smul_smul,
    quantumBinomial_eq_div hab (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  congr 1; field_simp

/-- A power of a divided power: `(x^(n))^m = (∏_{j < m} [(j + 1) n choose n]) x^(m n)`, when
`[m n]! ≠ 0`. -/
theorem quantumDividedPower_pow {q : K} (x : A) {m n : ℕ}
    (h : quantumFactorial q (m * n) ≠ 0) :
    quantumDividedPower q x n ^ m =
      (∏ j ∈ range m, quantumBinomial q ((j + 1) * n) n) • quantumDividedPower q x (m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at h
    have hs := quantumBinomial_symm q (Nat.le_add_left n (m * n))
    rw [Nat.add_sub_cancel] at hs
    rw [pow_succ, ih (quantumFactorial_ne_zero_of_le (Nat.le_add_right _ _) h), smul_mul_assoc,
      quantumDividedPower_mul_quantumDividedPower x h, hs, smul_smul, prod_range_succ,
      Nat.succ_mul]

/-- `z z^(m) = [m + 1]_q z^(m + 1)` when `[m + 1]_q! ≠ 0`. -/
theorem mul_quantumDividedPower_self {q : K} (z : A) {m : ℕ}
    (hm : quantumFactorial q (m + 1) ≠ 0) :
    z * quantumDividedPower q z m = quantumInteger q (m + 1) • quantumDividedPower q z (m + 1) := by
  have hq : q - q⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero m) hm
  have h := quantumDividedPower_mul_quantumDividedPower (q := q) z (a := 1) (b := m)
    (by rwa [add_comm])
  rw [quantumDividedPower_one hq, add_comm 1 m] at h
  rw [h, add_comm m 1, quantumBinomial_one_right hq]
  push_cast; ring_nf


/-- `z^(m) z = [m + 1]_q z^(m + 1)` when `[m + 1]_q! ≠ 0`. -/
theorem quantumDividedPower_mul_self {q : K} (z : A) {m : ℕ}
    (hm : quantumFactorial q (m + 1) ≠ 0) :
    quantumDividedPower q z m * z = quantumInteger q (m + 1) • quantumDividedPower q z (m + 1) := by
  rw [quantumDividedPower_def, smul_mul_assoc, ← pow_succ, pow_succ', ← mul_smul_comm,
    ← quantumDividedPower_def, mul_quantumDividedPower_self z hm]

/-- **The divided-power `q`-binomial theorem**, in `quantumDividedPower` form: if `y x = q² x y`
and `[n]_q! ≠ 0`, then `(x + y)^(n) = ∑_k q^(k(n-k)) • (x^(k) * y^(n-k))`. -/
theorem quantumDividedPower_add {q : K} {x y : A} (h : y * x = q ^ 2 • (x * y)) {n : ℕ}
    (hn : quantumFactorial q n ≠ 0) :
    quantumDividedPower q (x + y) n = ∑ k ∈ range (n + 1),
      q ^ (k * (n - k)) • (quantumDividedPower q x k * quantumDividedPower q y (n - k)) :=
  inv_quantumFactorial_smul_add_pow h hn

/-- Taking `MulOpposite.unop` of the alternating divided-power sum
`∑ r ∈ range (m + 1), (-1)^r • (op(u)^(r) * op(z) * op(u)^(m - r))` reverses the sum and
multiplies by `(-1)^m`. -/
theorem unop_sum_neg_one_pow_smul_quantumDividedPower_mul_mul (q : K) (m : ℕ) (u z : A) :
    MulOpposite.unop (∑ r ∈ range (m + 1), (-1 : K) ^ r •
      (quantumDividedPower q (MulOpposite.op u) r * MulOpposite.op z *
        quantumDividedPower q (MulOpposite.op u) (m - r))) =
    (-1 : K) ^ m • ∑ r ∈ range (m + 1),
      (-1 : K) ^ r • (quantumDividedPower q u r * z * quantumDividedPower q u (m - r)) := by
  rw [Finset.unop_sum, ← sum_range_reflect, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hsign : (-1 : K) ^ (m - r) = (-1 : K) ^ m * (-1 : K) ^ r := by
    rw [← Nat.sub_add_cancel hrm, pow_add, mul_assoc, ← mul_pow]; simp
  simp only [MulOpposite.unop_smul, MulOpposite.unop_mul, unop_quantumDividedPower,
    MulOpposite.unop_op, Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hrm, ← mul_assoc,
    smul_smul, hsign]

end DividedPower

theorem prod_range_zpow_sub_zpow_neg_eq (u : K) (n : ℕ) :
    ∏ s ∈ range n, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1))) =
      (u - u⁻¹) ^ n * quantumFactorial u n := by
  by_cases hu : u - u⁻¹ = 0
  · cases n with
    | zero => simp
    | succ n => rw [prod_range_succ', hu, zero_pow n.succ_ne_zero, zero_mul]; simp [hu]
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : (u - u⁻¹) * quantumInteger u ((n : ℤ) + 1) =
        u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) := by
      rw [quantumInteger_def]; exact mul_div_cancel₀ _ hu
    rw [prod_range_succ, ih, quantumFactorial_succ, ← hq]
    ring

/-- `∏_(s < n) (1 - u^(-2(s + 1))) · ∏_(s < n) u^s = (1 - u⁻²)^n [n]_u!` for `u ≠ 0`. -/
theorem prod_range_one_sub_zpow_mul_prod_range_pow {u : K} (hu : u ≠ 0) (n : ℕ) :
    (∏ s ∈ range n, (1 - u ^ (-2 * ((s : ℤ) + 1)))) * ∏ s ∈ range n, u ^ s =
      (1 - (u ^ 2)⁻¹) ^ n * quantumFactorial u n := by
  have h1 : u - u⁻¹ = u * (1 - (u ^ 2)⁻¹) := by field_simp
  have h2 (s : ℕ) : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) =
      u * ((1 - u ^ (-2 * ((s : ℤ) + 1))) * u ^ s) := by
    rw [show -((s : ℤ) + 1) = -2 * ((s : ℤ) + 1) + ((s : ℤ) + 1) by ring,
      zpow_add₀ hu (-2 * ((s : ℤ) + 1)), zpow_add_one₀ hu, zpow_natCast]
    ring
  have h := prod_range_zpow_sub_zpow_neg_eq u n
  simp only [h1, h2, prod_mul_distrib, prod_const, card_range, mul_pow, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero n hu) h

theorem zpow_sub_zpow_neg_ne_zero {u : K} (hu : IsGenericQuantumParameter u) (n : ℕ) :
    u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) ≠ 0 :=
  sub_ne_zero.mpr fun h => by have := hu.zpow_injective h; omega

theorem ne_zero_of_zpow_sub_zpow_neg_ne_zero {u : K} {n : ℕ}
    (hn : u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact hn (by rw [zero_zpow _ (by omega), zero_zpow _ (by omega), sub_zero])

end Field

/-! ### The Laurent quantum factorial -/

/-- The quantum factorial `[n]_v! = [1]_v [2]_v ⋯ [n]_v` of the Laurent quantum integers in
`ℤ[v, v⁻¹]`. -/
noncomputable def laurentQuantumFactorial (n : ℕ) : ℤ[T;T⁻¹] :=
  ∏ j ∈ range n, laurentQuantumInteger (j + 1)

/-- The defining product formula for the Laurent quantum factorial. -/
theorem laurentQuantumFactorial_def (n : ℕ) :
    laurentQuantumFactorial n = ∏ j ∈ range n, laurentQuantumInteger (j + 1) :=
  (rfl)

/-- The symmetric quantum factorial is invariant under inversion of the Laurent variable. -/
@[simp]
theorem invert_laurentQuantumFactorial (n : ℕ) :
    invert (laurentQuantumFactorial n) = laurentQuantumFactorial n := by
  simp [laurentQuantumFactorial_def]

/-- `[0]_v! = 1`. -/
@[simp]
theorem laurentQuantumFactorial_zero : laurentQuantumFactorial 0 = 1 := by
  simp [laurentQuantumFactorial_def]

/-- `[n + 1]_v! = [n]_v! [n + 1]_v`. -/
theorem laurentQuantumFactorial_succ (n : ℕ) :
    laurentQuantumFactorial (n + 1) =
      laurentQuantumFactorial n * laurentQuantumInteger (n + 1) := by
  simp [laurentQuantumFactorial_def, prod_range_succ]

/-- At a unit `q` of a field with `q - q⁻¹ ≠ 0`, the Laurent quantum factorial `[n]_v!` takes the
value `[n]_q!`. -/
theorem laurentEval_laurentQuantumFactorial {K : Type*} [Field K] {u : Kˣ}
    (hu : (u : K) - (u : K)⁻¹ ≠ 0) (n : ℕ) :
    laurentEval u (laurentQuantumFactorial n) = quantumFactorial (u : K) n := by
  simp [laurentQuantumFactorial_def, quantumFactorial_def, laurentEval_laurentQuantumInteger hu]

/-- Let `u` be a unit of `A` and `f : A →+* K` a homomorphism to a field with `f u - (f u)⁻¹ ≠ 0`.
Then `f` sends the value of `[n]_v!` at `u` to the quantum factorial `[n]_(f u)!`. -/
theorem _root_.RingHom.map_laurentEval_laurentQuantumFactorial {A K : Type*} [Ring A]
    [h : Algebra ℤ A] [Field K] (f : A →+* K) {u : Aˣ} (hu : f u - (f u)⁻¹ ≠ 0) (n : ℕ) :
    f (laurentEval u (laurentQuantumFactorial n)) = quantumFactorial (f u) n := by
  -- All `ℤ`-algebra structures on `A` are equal, and `f.toIntAlgHom` is for the canonical one.
  obtain rfl : h = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have h := DFunLike.congr_fun (comp_laurentEval f.toIntAlgHom u) (laurentQuantumFactorial n)
  rw [AlgHom.comp_apply, RingHom.toIntAlgHom_apply] at h
  rw [h, laurentEval_laurentQuantumFactorial (u := Units.map (f.toIntAlgHom : A →* K) u)
    (by simpa using hu)]
  simp

/-- Let `K` be a field with a `ℤ[v, v⁻¹]`-algebra structure `v ↦ q`. The quantum factorial `[n]!` in
`v^d`, as an element of `ℤ[v, v⁻¹]`, maps to the quantum factorial in `q^d`, if the latter is not
zero. -/
theorem algebraMap_laurentEval_laurentQuantumFactorial {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
    {d n : ℕ} (hn : quantumFactorial (laurentParameter K ^ d) n ≠ 0) :
    algebraMap ℤ[T;T⁻¹] K
        (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial n)) =
      quantumFactorial (laurentParameter K ^ d) n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  have hu : algebraMap ℤ[T;T⁻¹] K (genericUnit ℤ ^ d : ℤ[T;T⁻¹]ˣ) =
      laurentParameter K ^ d := by simp
  rw [RingHom.map_laurentEval_laurentQuantumFactorial _
    (by rw [hu]; exact sub_inv_ne_zero_of_quantumFactorial_ne_zero hn₀ hn), hu]

/-- At `v = 1` the Laurent quantum factorial `[n]_v!` is the factorial `n!`. -/
@[simp]
theorem laurentEval_one_laurentQuantumFactorial {A : Type*} [Ring A] (n : ℕ) :
    laurentEval (1 : Aˣ) (laurentQuantumFactorial n) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [laurentQuantumFactorial_succ, ih, Nat.factorial_succ, Nat.mul_comm (n + 1)]

/-- The Laurent quantum factorial `[n]_v!` is nonzero, since its value at `v = 1` is `n!`. -/
theorem laurentQuantumFactorial_ne_zero (n : ℕ) : laurentQuantumFactorial n ≠ 0 := fun h => by
  simpa [n.factorial_ne_zero] using congrArg (laurentEval (1 : ℤˣ)) h

/-- `[2]_v! = v + v⁻¹`. -/
theorem laurentQuantumFactorial_two : laurentQuantumFactorial 2 = T 1 + T (-1) := by
  have h := laurentQuantumInteger_add 1 1
  simp only [laurentQuantumInteger_one, mul_one] at h
  simpa [laurentQuantumFactorial_def, prod_range_succ] using h

section AlgebraMap

variable {R : Type*} [Ring R] [Algebra ℤ[T;T⁻¹] R]

/-- The image in `R` of `[2]!` in the parameter `v^d` is `v^d + v^(-d)`. -/
theorem algebraMap_laurentEval_laurentQuantumFactorial_two (d : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial 2)) =
      algebraMap ℤ[T;T⁻¹] R (T d) + algebraMap ℤ[T;T⁻¹] R (T (-d)) := by
  rw [laurentQuantumFactorial_two, map_add, laurentEval_T, laurentEval_T, ← map_add]
  congr 1
  rw [zpow_one, ← zpow_natCast, ← zpow_mul, genericUnit_zpow_val, genericUnit_zpow_val, mul_neg_one]

/-- If `v^(2d) = -1` in `R`, then `[2]!` in the parameter `v^d` is zero in `R`. -/
theorem algebraMap_laurentEval_laurentQuantumFactorial_two_eq_zero {d : ℕ}
    (hR : algebraMap ℤ[T;T⁻¹] R (T d) ^ 2 = -1) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial 2)) = 0 := by
  have h : (T d + T (-d) : ℤ[T;T⁻¹]) = T (-d) * (T d ^ 2 + 1) := by
    rw [mul_add, pow_two, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, mul_one]
  rw [algebraMap_laurentEval_laurentQuantumFactorial_two, ← map_add, h, map_mul, map_add, map_pow,
    hR, map_one, neg_add_cancel, mul_zero]

/-- If `v^d = 1` in `R`, then `[n]!` in the parameter `v^d` is `n!` in `R`. -/
theorem algebraMap_laurentEval_laurentQuantumFactorial_of_algebraMap_T_eq_one {d : ℕ}
    (hR : algebraMap ℤ[T;T⁻¹] R (T d) = 1) (n : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial n)) =
      n.factorial := by
  have hu : Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (genericUnit ℤ ^ d) = 1 := by
    ext
    rw [Units.coe_map, ← zpow_natCast, genericUnit_zpow_val, MonoidHom.coe_ofClass, hR,
      Units.val_one]
  rw [RingHom.map_laurentEval, hu, laurentEval_one_laurentQuantumFactorial]

end AlgebraMap

end TauCeti
