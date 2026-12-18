/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.Complex.Poisson.InverseSquare
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Symmetry
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Unitarity relations of the matrix elements `𝔓^τ_{mn}(cosh t)`

The functions `𝔓^τ_{n+k,n}(cosh t)`, `k ∈ ℤ`, are the Fourier coefficients of
`θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}` (`TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`), where
`A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`. The modulus of that function is `|A_t(θ)|^{2 Re τ}`, so
Parseval's identity computes the row sums of squares for every degree:
`Σ_k |𝔓^τ_{n+k,n}(cosh t)|² = Re 𝔓^{2 Re τ}_{00}(cosh t)`. On the line `Re τ = -1/2` of the
principal series the right side is `𝔓^{-1}_{00}(cosh t) = 1`, the mean over the circle of the
Poisson kernel `1 / |A_t(θ)|² = 1 / (cosh t + sinh t cos θ)`. This gives the unitarity relation of
the rows of the principal series, and the bound `|𝔓^τ_{n+k,n}(cosh t)| ≤ 1` on `Re τ = -1/2`;
at `n = k = 0` that is the bound `|P_{-1/2+iρ}(cosh t)| ≤ 1` of the conical functions. The weight
`n` is any real number, not only a weight `n ∈ -e/2 + ℤ` of the principal series.

The reflection `𝔓^{-τ-1}_{n+k,n} = (-1)^k 𝔓^τ_{n,n+k}`
(`TauCeti.SU11.boostMatrixElement_reflect_swap`) turns the columns of degree `τ` into the rows of
degree `-τ-1`, so the column sums are row sums:
`Σ_k |𝔓^τ_{n,n+k}(cosh t)|² = Re 𝔓^{-2 Re τ - 2}_{00}(cosh t)`, which is `1` on `Re τ = -1/2`.

## Main declarations

* `TauCeti.SU11.boostMatrixElement_neg_one_zero_zero`: `𝔓^{-1}_{00}(cosh t) = 1`.
* `TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row_re_zero_zero`: for every `τ ∈ ℂ`,
  `Σ_k |𝔓^τ_{n+k,n}(cosh t)|² = Re 𝔓^{2 Re τ}_{00}(cosh t)`.
* `TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row`: `Σ_k |𝔓^τ_{n+k,n}(cosh t)|² = 1` for
  `Re τ = -1/2`.
* `TauCeti.SU11.norm_boostMatrixElement_le_one`: `|𝔓^τ_{n+k,n}(cosh t)| ≤ 1` for `Re τ = -1/2`.
* `TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_column_re_zero_zero`: for every `τ ∈ ℂ`,
  `Σ_k |𝔓^τ_{n,n+k}(cosh t)|² = Re 𝔓^{-2 Re τ - 2}_{00}(cosh t)`.
* `TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_column`: `Σ_k |𝔓^τ_{n,n+k}(cosh t)|² = 1` for
  `Re τ = -1/2`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1 (8).
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, (5.161), (5.168)–(5.170).
-/

public section

noncomputable section

open Complex MeasureTheory Set intervalIntegral
open scoped Real ComplexConjugate

namespace TauCeti.SU11

/-- `𝔓^{-1}_{00}(cosh t) = 1`: the integrand is `1 / |A_t(θ)|² = 1 / (cosh t + sinh t cos θ)`,
and `A_t(θ)` runs over the circle of radius `sinh(t/2)` about `cosh(t/2)`, which avoids `0`, so
the mean of `1 / |A_t(θ)|²` is `1 / (cosh²(t/2) - sinh²(t/2)) = 1`. -/
theorem boostMatrixElement_neg_one_zero_zero (t : ℝ) : boostMatrixElement (-1) 0 0 t = 1 := by
  have hw : (0 : ℂ) ∉ Metric.closedBall (Real.cosh (t / 2) : ℂ) |Real.sinh (t / 2)| := by
    simp only [Metric.mem_closedBall, dist_zero_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _), not_le]
    exact abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq_sub_sinh_sq (t / 2)])
      (Real.cosh_pos _).le
  have h := circleAverage_inv_norm_sub_sq_of_notMem_closedBall hw
  -- The mean of `1 / |z|²` over that circle is `1 / (cosh²(t/2) - sinh²(t/2)) = 1`.
  simp only [zero_sub, norm_neg, norm_real, Real.norm_eq_abs, sq_abs, Real.cosh_sq_sub_sinh_sq,
    inv_one] at h
  rw [Real.circleAverage_def, smul_eq_mul] at h
  -- On that circle, `|A_t(θ)|² = A_t(θ) A_t(-θ)`.
  have hA (θ : ℝ) : ((‖circleMap (Real.cosh (t / 2) : ℂ) (Real.sinh (t / 2)) θ‖ ^ 2 : ℝ) : ℂ) =
      boostFactor t θ * boostFactor t (-θ) := by
    rw [ofReal_pow, ← mul_conj', ← conj_boostFactor, boostFactor_def, circleMap]
  refine Eq.trans ?_ ((congrArg ofReal h).trans ofReal_one)
  rw [ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal,
    boostMatrixElement_zero_zero_eq_integral]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [ofReal_inv, sub_zero, hA, cpow_neg_one, mul_inv]

/-- `|A_t(-θ)^{τ+n} A_t(θ)^{τ-n}|² = A_t(θ)^{2 Re τ} A_t(-θ)^{2 Re τ}`: the imaginary parts of the
exponents cancel against the reflected angle. -/
private theorem norm_sq_boostFactor_cpow_mul (τ : ℂ) (n t θ : ℝ) :
    ((‖boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)‖ ^ 2 : ℝ) : ℂ) =
      boostFactor t θ ^ ((2 * τ.re : ℝ) : ℂ) * boostFactor t (-θ) ^ ((2 * τ.re : ℝ) : ℂ) := by
  -- Conjugation swaps the two bases and conjugates the exponents.
  have hconj : conj (boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)) =
      boostFactor t θ ^ (conj τ + n) * boostFactor t (-θ) ^ (conj τ - n) := by
    simp [conj_boostFactor_cpow]
  rw [ofReal_pow, ← mul_conj', hconj]
  -- Group the two powers of each base, whose exponents add up to `τ + conj τ = 2 Re τ`.
  calc _ = boostFactor t θ ^ (τ - n) * boostFactor t θ ^ (conj τ + n) *
        (boostFactor t (-θ) ^ (τ + n) * boostFactor t (-θ) ^ (conj τ - n)) := by ring
    _ = _ := by
      rw [← cpow_add _ _ (boostFactor_ne_zero t θ), ← cpow_add _ _ (boostFactor_ne_zero t (-θ)),
        ← add_conj]
      congr 2 <;> ring

/-- **Row sums of squares.** For every degree `τ`, real `n` and `t`,
`Σ_{k ∈ ℤ} |𝔓^τ_{n+k,n}(cosh t)|² = Re 𝔓^{2 Re τ}_{00}(cosh t)`. This is Parseval's identity
for `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, whose Fourier coefficients are the
`𝔓^τ_{n+k,n}(cosh t)` and whose squared modulus is `A_t(θ)^{2 Re τ} A_t(-θ)^{2 Re τ}`. -/
theorem hasSum_norm_sq_boostMatrixElement_row_re_zero_zero (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ (n + k) n t‖ ^ 2)
      (boostMatrixElement (2 * τ.re : ℝ) 0 0 t).re := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos
    ((contDiff_boostFactor_cpow_mul τ n t (k := 0)).continuous.memLp_restrict_Ioc 2)
  simp only [fourierCoeffOn_boostFactor_cpow_mul] at h
  have hval : (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      ‖boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)‖ ^ 2 : ℝ) : ℂ) =
        boostMatrixElement (2 * τ.re : ℝ) 0 0 t := by
    rw [ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal,
      boostMatrixElement_zero_zero_eq_integral]
    congr 1
    exact integral_congr fun θ _ => norm_sq_boostFactor_cpow_mul τ n t θ
  rwa [sub_zero, smul_eq_mul, ← ofReal_re (_ * _), hval] at h

/-- **Unitarity relation of the rows of the principal series.** For `Re τ = -1/2` and real `n`,
`Σ_{k ∈ ℤ} |𝔓^τ_{n+k,n}(cosh t)|² = 1`. -/
theorem hasSum_norm_sq_boostMatrixElement_row {τ : ℂ} (hτ : τ.re = -1 / 2) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ (n + k) n t‖ ^ 2) 1 := by
  have h := hasSum_norm_sq_boostMatrixElement_row_re_zero_zero τ n t
  rwa [hτ, show ((2 * (-1 / 2) : ℝ) : ℂ) = -1 by norm_num, boostMatrixElement_neg_one_zero_zero,
    one_re] at h

/-- **Bound on the principal series.** `|𝔓^τ_{n+k,n}(cosh t)| ≤ 1` for `Re τ = -1/2`, real `n`
and `k ∈ ℤ`. At `n = k = 0` this bounds the conical function
`𝔓^{-1/2+iρ}_{00}(cosh t) = P_{-1/2+iρ}(cosh t)` by `1`. -/
theorem norm_boostMatrixElement_le_one {τ : ℂ} (hτ : τ.re = -1 / 2) (n : ℝ) (k : ℤ) (t : ℝ) :
    ‖boostMatrixElement τ (n + k) n t‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp <|
    le_hasSum (hasSum_norm_sq_boostMatrixElement_row hτ n t) k fun _ _ => by positivity

/-- **Column sums of squares.** For every degree `τ`, real `n` and `t`,
`Σ_{k ∈ ℤ} |𝔓^τ_{n,n+k}(cosh t)|² = Re 𝔓^{-2 Re τ - 2}_{00}(cosh t)`: by the reflection
`𝔓^{-τ-1}_{n+k,n} = (-1)^k 𝔓^τ_{n,n+k}` the column of degree `τ` has the moduli of the row of
degree `-τ-1`. -/
theorem hasSum_norm_sq_boostMatrixElement_column_re_zero_zero (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ n (n + k) t‖ ^ 2)
      (boostMatrixElement (-2 * τ.re - 2 : ℝ) 0 0 t).re := by
  have h := hasSum_norm_sq_boostMatrixElement_row_re_zero_zero (-τ - 1) n t
  have hre : 2 * (-τ - 1).re = -2 * τ.re - 2 := by
    simp only [sub_re, neg_re, one_re]
    ring
  rw [hre] at h
  have hk (k : ℤ) : ‖boostMatrixElement τ n (n + k) t‖ ^ 2 =
      ‖boostMatrixElement (-τ - 1) (n + k) n t‖ ^ 2 := by
    rw [boostMatrixElement_reflect_swap, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul]
  simpa only [hk] using h

/-- **Unitarity relation of the columns of the principal series.** For `Re τ = -1/2` and real
`n`, `Σ_{k ∈ ℤ} |𝔓^τ_{n,n+k}(cosh t)|² = 1`. -/
theorem hasSum_norm_sq_boostMatrixElement_column {τ : ℂ} (hτ : τ.re = -1 / 2) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ n (n + k) t‖ ^ 2) 1 := by
  have h := hasSum_norm_sq_boostMatrixElement_column_re_zero_zero τ n t
  rwa [hτ, show ((-2 * (-1 / 2) - 2 : ℝ) : ℂ) = -1 by norm_num,
    boostMatrixElement_neg_one_zero_zero, one_re] at h

end TauCeti.SU11
