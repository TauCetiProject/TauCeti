/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Laplace
import TauCeti.InformationTheory.DifferentialEntropy.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Worked examples: the differential entropy of the standard Laplace law

The standard Laplace law, of density `exp (-|x|) / 2`, has mean `0` and variance `2`. These examples
check the normalization of `TauCeti.differentialEntropy`, its behaviour under scaling, and the
comparison with Gaussian laws on a law that is not Gaussian.

* Its entropy is `1 + log 2 = 1.6931…`, and that of its image under `x ↦ 2 x` is larger by `log 2`.
* Its divergence from `N(0, 2)` is `(log π - 1) / 2 = 0.0723…`, and its divergence from `N(-1, 3)`
  is `(1/2) log (6π) + 1/2 - (1 + log 2) = 0.2751…`.
* Its entropy is strictly below the Gaussian maximum `(1/2) log (4πe) = 1.7655…` for variance `2`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability

namespace TauCeti.Examples.DifferentialEntropy

/-- The standard Laplace law has differential entropy `1 + log 2`. -/
example : differentialEntropy (laplaceMeasure 0 1) = ((1 + Real.log 2 : ℝ) : EReal) := by
  simpa using differentialEntropy_laplaceMeasure one_pos 0

/-- Doubling a standard Laplace variable adds `log 2` to its differential entropy. -/
example : differentialEntropy ((laplaceMeasure 0 1).map (2 * ·)) =
    ((1 + Real.log 2 + Real.log 2 : ℝ) : EReal) := by
  have := isProbabilityMeasure_laplaceMeasure one_pos 0
  have h := differentialEntropy_map_smul (laplaceMeasure 0 1) (two_ne_zero (α := ℝ))
  simp only [smul_eq_mul, probReal_univ, Module.finrank_self, Nat.cast_one, one_mul,
    differentialEntropy_laplaceMeasure one_pos, mul_one, abs_two] at h
  rw [h, ← EReal.coe_add]

/-- The divergence of the standard Laplace law from the Gaussian law with the same mean and
variance is `(log π - 1) / 2`. -/
example : (klDiv (laplaceMeasure 0 1) (gaussianReal 0 2) : EReal) =
    (((Real.log Real.pi - 1) / 2 : ℝ) : EReal) := by
  simpa using klDiv_laplaceMeasure_gaussianReal_variance one_pos 0

/-- The divergence of the standard Laplace law from the Gaussian law of mean `-1` and
variance `3`. -/
example : (klDiv (laplaceMeasure 0 1) (gaussianReal (-1) 3) : EReal) =
    ((Real.log (6 * Real.pi) / 2 + 1 / 2 - (1 + Real.log 2) : ℝ) : EReal) := by
  rw [klDiv_laplaceMeasure_gaussianReal one_pos 0 (-1) three_ne_zero]
  norm_num
  ring_nf

/-- The bound `TauCeti.differentialEntropy_le_of_variance` is strict for the standard Laplace
law: `1 + log 2 < (1/2) log (2πe · 2)`, because `e < π`. -/
example : differentialEntropy (laplaceMeasure 0 1) <
    ((Real.log (2 * Real.pi * Real.exp 1 * Var[id; laplaceMeasure 0 1]) / 2 : ℝ) : EReal) := by
  have hπ : 1 < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * 2) =
      Real.log Real.pi + 1 + 2 * Real.log 2 := by
    rw [show 2 * Real.pi * Real.exp 1 * 2 = Real.pi * Real.exp 1 * 2 ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Nat.cast_ofNat]
  rw [differentialEntropy_laplaceMeasure one_pos, variance_id_laplaceMeasure one_pos,
    EReal.coe_lt_coe_iff, one_pow, mul_one, hlog]
  linarith

end TauCeti.Examples.DifferentialEntropy
