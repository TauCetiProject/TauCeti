/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import TauCeti.NumberTheory.LSeries.HalaszClass
import TauCeti.NumberTheory.LSeries.CompletelyMultiplicative
import TauCeti.NumberTheory.LSeries.Liouville

/-!
# Completely multiplicative functions in the logarithmic-derivative coefficient class

A completely multiplicative arithmetic function `f` with `‖f n‖ ≤ 1` for every `n` belongs to the
class `C(1)` of Granville, Harper and Soundararajan (`TauCeti.HalaszCoefficientClass 1 f`), and its
logarithmic-derivative coefficient is `Λ_f = f Λ`; at a prime power, `Λ_f(p ^ j) = f(p) ^ j log p`.
These are the basic members of `C(1)`: the class `C(1)` is where Halász's theorem is stated, and
a general multiplicative function is reduced to a completely multiplicative one. The Liouville
function is an example.

The two analytic inputs, the exponential identity for the `L`-series of `f` and the identity for
its logarithmic derivative, are in `TauCeti.NumberTheory.LSeries.CompletelyMultiplicative`.

## Main results

* `ArithmeticFunction.IsCompletelyMultiplicative.halaszCoefficientClass`: `f ∈ C(1)`.
* `ArithmeticFunction.IsCompletelyMultiplicative.halaszCoeff_apply`: `Λ_f(n) = f(n) Λ(n)`.
* `ArithmeticFunction.IsCompletelyMultiplicative.halaszCoeff_apply_prime_pow`:
  `Λ_f(p ^ j) = f(p) ^ j log p` for a prime `p` and `j ≥ 1`.
* `TauCeti.halaszCoefficientClass_zeta`, `TauCeti.halaszCoeff_zeta`: the function `ζ` (equal to
  `1` at every `n ≥ 1`) belongs to `C(1)`, with `Λ_ζ = Λ`.
* `TauCeti.halaszCoefficientClass_liouville`, `TauCeti.halaszCoeff_liouville`: the Liouville
  function belongs to `C(1)`, with `Λ_λ = λ Λ`.

## References

* A. Granville, A. J. Harper, K. Soundararajan, *A new proof of Halász's theorem, and its
  consequences*, Compos. Math. 155 (2019), 126–163, §1.
-/

public section

open ArithmeticFunction Complex TauCeti
open scoped ArithmeticFunction.zeta

namespace ArithmeticFunction.IsCompletelyMultiplicative

variable {f : ArithmeticFunction ℂ}

/-- For a completely multiplicative `f` bounded by `1`, the function `n ↦ f n * Λ n` is its
logarithmic-derivative coefficient, with constant `1`. -/
theorem isHalaszCoefficient (hf : f.IsCompletelyMultiplicative) (hbound : ∀ n, ‖f n‖ ≤ 1) :
    IsHalaszCoefficient 1 f ⟨fun n ↦ f n * (Λ n : ℂ), by simp⟩ where
  norm_le n := by
    rw [coe_mk, norm_mul, norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_right (hbound n) vonMangoldt_nonneg
  summable hs := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hbound n) hs
  summable_coeff hs := LSeriesSummable_mul_vonMangoldt <|
    (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ hbound n⟩).trans_lt (mod_cast hs)
  summable_div_log hs := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
    rw [coe_mk, norm_div, norm_mul, norm_real, norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact div_le_one_of_le₀ ((mul_le_of_le_one_left vonMangoldt_nonneg (hbound n)).trans
      (vonMangoldt_le_log.trans (le_abs_self _))) (abs_nonneg _)
  eq_exp hs := (hf.LSeries_eq_exp_LSeries
    (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hbound n) hs)).symm
  neg_deriv_div hs := (hf.LSeries_mul_vonMangoldt_eq <|
    (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ hbound n⟩).trans_lt (mod_cast hs)).symm

/-- **Completely multiplicative functions bounded by one are in `C(1)`.** -/
theorem halaszCoefficientClass (hf : f.IsCompletelyMultiplicative) (hbound : ∀ n, ‖f n‖ ≤ 1) :
    HalaszCoefficientClass 1 f :=
  (hf.isHalaszCoefficient hbound).halaszCoefficientClass one_pos hf.isMultiplicative

/-- The logarithmic-derivative coefficient of a completely multiplicative `f` bounded by `1` is
`Λ_f(n) = f(n) Λ(n)`. -/
theorem halaszCoeff_apply (hf : f.IsCompletelyMultiplicative) (hbound : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    halaszCoeff f n = f n * Λ n := by
  rw [(hf.isHalaszCoefficient hbound).halaszCoeff_eq, coe_mk]

/-- For a completely multiplicative `f` bounded by `1`, a prime `p` and `j ≥ 1`,
`Λ_f(p ^ j) = f(p) ^ j log p`. -/
theorem halaszCoeff_apply_prime_pow (hf : f.IsCompletelyMultiplicative)
    (hbound : ∀ n, ‖f n‖ ≤ 1) {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    halaszCoeff f (p ^ j) = f p ^ j * Real.log p := by
  rw [hf.halaszCoeff_apply hbound, hf.map_pow, vonMangoldt_apply_pow hj,
    vonMangoldt_apply_prime hp]

end ArithmeticFunction.IsCompletelyMultiplicative

namespace TauCeti

/-! ### The constant function one -/

/-- The function `ζ`, equal to `1` at every `n ≥ 1`, is bounded by `1`. -/
private theorem norm_coe_zeta_le_one (n : ℕ) : ‖(ζ : ArithmeticFunction ℂ) n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

/-- The von Mangoldt function is the logarithmic-derivative coefficient of `ζ`, the arithmetic
function equal to `1` at every `n ≥ 1`, with constant `1`. -/
theorem isHalaszCoefficient_zeta :
    IsHalaszCoefficient 1 (ζ : ArithmeticFunction ℂ) ⟨fun n ↦ (Λ n : ℂ), by simp⟩ := by
  -- The general coefficient `n ↦ ζ n * Λ n` is `Λ`, since `ζ n = 1` for `n ≠ 0` and `Λ 0 = 0`.
  have hcoeff : (⟨fun n ↦ (ζ : ArithmeticFunction ℂ) n * (Λ n : ℂ), by simp⟩ :
      ArithmeticFunction ℂ) = ⟨fun n ↦ (Λ n : ℂ), by simp⟩ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  rw [← hcoeff]
  exact isCompletelyMultiplicative_zeta.natCast.isHalaszCoefficient norm_coe_zeta_le_one

/-- **The constant function one is in `C(1)`.** The arithmetic function `ζ`, equal to `1` at
every `n ≥ 1` and to `0` at `0`, belongs to `C(1)`. -/
@[simp]
theorem halaszCoefficientClass_zeta : HalaszCoefficientClass 1 (ζ : ArithmeticFunction ℂ) :=
  isCompletelyMultiplicative_zeta.natCast.halaszCoefficientClass norm_coe_zeta_le_one

/-- The logarithmic-derivative coefficient of `ζ` is the von Mangoldt function. -/
@[simp]
theorem halaszCoeff_zeta (n : ℕ) : halaszCoeff (ζ : ArithmeticFunction ℂ) n = Λ n := by
  rw [isHalaszCoefficient_zeta.halaszCoeff_eq, coe_mk]

/-! ### The Liouville function -/

/-- The cast of the Liouville function to `ArithmeticFunction ℂ` is bounded by `1`. -/
private theorem norm_coe_liouville_le_one (n : ℕ) :
    ‖((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) n‖ ≤ 1 := by
  rw [intCoe_apply]
  exact norm_liouville_le_one n

/-- **The Liouville function is in `C(1)`.** -/
@[simp]
theorem halaszCoefficientClass_liouville :
    HalaszCoefficientClass 1 ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) :=
  isCompletelyMultiplicative_liouville.intCast.halaszCoefficientClass norm_coe_liouville_le_one

/-- The logarithmic-derivative coefficient of the Liouville function `λ` is `λ Λ`. -/
@[simp]
theorem halaszCoeff_liouville (n : ℕ) :
    halaszCoeff ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) n =
      liouville n * Λ n := by
  rw [isCompletelyMultiplicative_liouville.intCast.halaszCoeff_apply norm_coe_liouville_le_one,
    intCoe_apply]

/-! ### Examples -/

/-- At the prime `2`, `Λ_λ(2) = -log 2`. -/
example : halaszCoeff ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) 2 =
    -Real.log 2 := by
  rw [halaszCoeff_liouville, vonMangoldt_apply_prime Nat.prime_two,
    liouville_apply two_ne_zero, cardFactors_apply_prime Nat.prime_two]
  simp

end TauCeti
