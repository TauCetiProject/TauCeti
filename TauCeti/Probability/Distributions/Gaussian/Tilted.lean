/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Moments.Determinacy

/-!
# Exponential tilting of Gaussian variables

If `(X, Y)` is jointly Gaussian, then weighting the probability measure by `exp Y / E[exp Y]`
shifts the mean of `X` by the covariance of `X` and `Y` and leaves its variance unchanged
(`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted`). No nondegeneracy is assumed. This is the
one-dimensional case of the Cameron–Martin formula.

## References

* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Cambridge University
  Press, 1997, Chapter XIV (the Cameron–Martin shift).
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- The exponential moment of a real Gaussian variable: `E[exp X] = exp (E X + Var X / 2)`. -/
theorem integral_exp (hX : HasGaussianLaw X P) :
    ∫ ω, exp (X ω) ∂P = exp (P[X] + Var[X; P] / 2) := by
  have h := mgf_gaussianReal hX.hasLaw_gaussianReal 1
  simpa [mgf, coe_toNNReal _ (variance_nonneg X P)] using h

/-- **Exponential tilting shifts Gaussian means.** If `(X, Y)` is jointly Gaussian under `P`, then
under the probability measure with density `exp Y / E[exp Y]` the variable `X` is Gaussian with
mean `E X + cov(X, Y)` and the same variance. -/
theorem hasLaw_tilted (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    HasLaw X (gaussianReal (P[X] + cov[X, Y; P]) Var[X; P].toNNReal) (P.tilted Y) := by
  have := hXY.isProbabilityMeasure
  have hXm : AEMeasurable X (P.tilted Y) :=
    hXY.fst.aemeasurable.mono_ac (tilted_absolutelyContinuous P Y)
  refine ⟨hXm, (TauCeti.Measure.ext_of_mgf (by simp) <| .of_forall fun t ↦ ?_).symm⟩
  -- The moment-generating function of `X` under the tilted measure is a ratio of exponential
  -- moments of Gaussian variables under `P`.
  have ht : HasGaussianLaw (fun ω ↦ Y ω + t * X ω) P :=
    hXY.map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ + t • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hmean : ∫ ω, Y ω + t * X ω ∂P = P[Y] + t * P[X] := by
    rw [integral_add hXY.snd.integrable (hXY.fst.integrable.const_mul t), integral_const_mul]
  have hvar : Var[fun ω ↦ Y ω + t * X ω; P] =
      Var[Y; P] + 2 * (t * cov[X, Y; P]) + t ^ 2 * Var[X; P] := by
    rw [variance_fun_add hXY.snd.memLp_two (hXY.fst.memLp_two.const_mul t),
      covariance_const_mul_right, variance_const_mul, covariance_comm]
  rw [mgf_id_map hXm, mgf_id_gaussianReal, mgf, integral_exp_tilted]
  simp only [Pi.add_apply]
  rw [ht.integral_exp, hXY.snd.integral_exp, hmean, hvar, ← exp_sub,
    coe_toNNReal _ (variance_nonneg X P)]
  congr 1
  ring

end ProbabilityTheory.HasGaussianLaw
