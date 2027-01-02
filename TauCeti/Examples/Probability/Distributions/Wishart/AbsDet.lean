/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Wishart.AbsDet
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The mean absolute determinant of a standard Gaussian matrix in small dimensions

Let `Z` be a random `p × p` matrix whose entries are independent standard normal variables, that
is, whose rows are independent with law `stdGaussian`. By
`TauCeti.Probability.integral_abs_det_gaussian`,

`E |det Z| = √(2 ^ p) Γ((p + 1) / 2) / √π`.

We evaluate it in dimensions `1` to `4`, where it is `√(2 / π)`, `1`, `2 √(2 / π)` and `3`. In
dimension `1` this is the mean absolute value `E |ξ| = √(2 / π)` of a standard normal variable.
For rows with a common covariance `S` the mean absolute determinant is `√(det S)` times these
numbers; it is the conditional mean of the Jacobian in the Kac–Rice formula for the common zeros of
`p` independent, identically distributed Gaussian functions of `p` variables.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer.
  Math. Soc. (N.S.) 32 (1995), 1–37, §7.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The mean absolute determinant of a standard Gaussian matrix, in closed form. -/
private theorem integral_abs_det_stdGaussian {p : ℕ} {X : Fin p → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : ∀ r, HasLaw (X r) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (hind : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P = √(2 ^ p) * Gamma ((p + 1) / 2) / √π := by
  simpa using integral_abs_det_gaussian (S := 1) Matrix.PosSemidef.one
    (by simpa using hX) hind

/-- In dimension `1` the mean absolute determinant of a standard Gaussian matrix is `√(2 / π)`, the
mean absolute value of a standard normal variable. -/
theorem integral_abs_det_stdGaussian_fin_one {X : Fin 1 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : ∀ r, HasLaw (X r) (stdGaussian (EuclideanSpace ℝ (Fin 1))) P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P = √(2 / π) := by
  have := (hX 0).isProbabilityMeasure
  rw [integral_abs_det_stdGaussian hX .of_subsingleton, sqrt_div zero_le_two]
  norm_num

/-- In dimension `2` the mean absolute determinant of a standard Gaussian matrix is `1`. -/
theorem integral_abs_det_stdGaussian_fin_two {X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ r, HasLaw (X r) (stdGaussian (EuclideanSpace ℝ (Fin 2))) P) (hind : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P = 1 := by
  rw [integral_abs_det_stdGaussian hX hind, show √((2 : ℝ) ^ 2) = 2 from sqrt_sq zero_le_two]
  norm_num [Gamma_three_halves]
  field_simp [(sqrt_pos.2 pi_pos).ne']

/-- In dimension `3` the mean absolute determinant of a standard Gaussian matrix is
`2 √(2 / π)`. -/
theorem integral_abs_det_stdGaussian_fin_three {X : Fin 3 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hX : ∀ r, HasLaw (X r) (stdGaussian (EuclideanSpace ℝ (Fin 3))) P) (hind : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P = 2 * √(2 / π) := by
  rw [integral_abs_det_stdGaussian hX hind, sqrt_div zero_le_two,
    show √((2 : ℝ) ^ 3) = 2 * √2 by
      rw [pow_succ, sqrt_mul (by positivity), sqrt_sq zero_le_two]]
  norm_num
  ring

/-- In dimension `4` the mean absolute determinant of a standard Gaussian matrix is `3`. -/
theorem integral_abs_det_stdGaussian_fin_four {X : Fin 4 → Ω → EuclideanSpace ℝ (Fin 4)}
    (hX : ∀ r, HasLaw (X r) (stdGaussian (EuclideanSpace ℝ (Fin 4))) P) (hind : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P = 3 := by
  rw [integral_abs_det_stdGaussian hX hind,
    show √((2 : ℝ) ^ 4) = 4 by rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)],
    show ((4 : ℕ) + 1 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_three_halves]
  field_simp [(sqrt_pos.2 pi_pos).ne']
  ring

end TauCeti.Probability
