/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.ThinShell.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.ThinShell.Product

/-!
# The thin-shell variance of the Gaussian measure and of the cube

In dimension `n`, the thin-shell variance is `2 n` for the standard Gaussian measure and `4 n / 5`
for the uniform measure on the cube `[-√3, √3]ⁿ`, whose coordinates have variance `1`. Independent
centred exponential coordinates give the larger value `8 n`
(`TauCeti.thinShellVar_centeredExpProduct`).
-/

public section

open MeasureTheory ProbabilityTheory Module

namespace TauCeti.Examples.ThinShell

/-- The thin-shell variance of the standard Gaussian measure in dimension `n` is `2 n`. -/
theorem thinShellVar_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).thinShellVar = 2 * finrank ℝ E := by
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using Probability.integral_sq_gaussianReal 0 1
  have h4 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [← Measure.thinShellVar_map_linearIsometryEquiv _ (stdOrthonormalBasis ℝ E).repr,
    stdGaussian_map, ← map_pi_eq_stdGaussian,
    thinShellVar_map_toLp_pi (fun _ ↦ h2) fun _ ↦ .of_integral_ne_zero (by simp [h4])]
  norm_num [h4, mul_comm]

/-- The thin-shell variance of the uniform measure on the cube `[-√3, √3]ⁿ` is `4 n / 5`. -/
theorem thinShellVar_cube (ι : Type*) [Fintype ι] :
    ((Measure.pi fun _ ↦ Probability.uniformMeasure (-√3) √3).map
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).thinShellVar = 4 / 5 * Fintype.card ι := by
  have h3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have h5 : √3 ^ 5 = 9 * √3 := by
    rw [show 5 = 2 * 2 + 1 by rfl, pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < √3 := by positivity
  have := Probability.isProbabilityMeasure_uniformMeasure (neg_lt_self hpos)
  have h2 : ∫ x, x ^ 2 ∂Probability.uniformMeasure (-√3) √3 = 1 := by
    rw [Probability.integral_uniformMeasure (by linarith), integral_pow]
    norm_num [Odd.neg_pow (show Odd 3 by decide), h3]
    field_simp
  have h4 : ∫ x, x ^ 4 ∂Probability.uniformMeasure (-√3) √3 = 9 / 5 := by
    rw [Probability.integral_uniformMeasure (by linarith), integral_pow]
    norm_num [Odd.neg_pow (show Odd 5 by decide), h5]
    field_simp
  rw [thinShellVar_map_toLp_pi (fun _ ↦ h2) fun _ ↦ .of_integral_ne_zero (by simp [h4])]
  norm_num [h4, mul_comm]

end TauCeti.Examples.ThinShell
