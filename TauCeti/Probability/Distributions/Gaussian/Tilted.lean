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
import TauCeti.Probability.Moments.Determinacy

/-!
# Exponential tilting of Gaussian variables

If `(X, Y)` is jointly Gaussian, then weighting the probability measure by `exp Y / E[exp Y]`
shifts the mean of `X` by the covariance of `X` and `Y` and leaves its variance unchanged
(`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted`). No nondegeneracy is assumed. This is the
one-dimensional case of the Cameron–Martin formula.

More generally, if `(X, ψ)` is jointly Gaussian with `X` in a normed space, then `X` is Gaussian
under the tilt by `ψ`. For real `X` and `Y` jointly Gaussian with `ψ`, the tilt shifts the mean of
`X` by `cov(X, ψ)` and leaves the variances and the covariance unchanged.

## Main results

* `ProbabilityTheory.HasGaussianLaw.integral_exp`: `E[exp X] = exp (E X + Var X / 2)`.
* `ProbabilityTheory.HasGaussianLaw.hasLaw_tilted`: the law of `X` under the tilt by `Y`.
* `ProbabilityTheory.HasGaussianLaw.tilted`: a Gaussian vector remains Gaussian under the tilt by
  a jointly Gaussian real variable.
* `ProbabilityTheory.HasGaussianLaw.integral_tilted`,
  `ProbabilityTheory.HasGaussianLaw.variance_tilted`,
  `ProbabilityTheory.HasGaussianLaw.covariance_tilted`: the mean, the variance and the covariance of
  real Gaussian variables under such a tilt.
* `ProbabilityTheory.HasGaussianLaw.tilted_eq_withDensity`: the density of the tilt by a real
  Gaussian variable.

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
  have ht : HasGaussianLaw (fun ω ↦ Y ω + t * X ω) P := by
    simpa using hXY.map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ + t • ContinuousLinearMap.fst ℝ ℝ ℝ)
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

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Exponential tilting preserves Gaussian vectors.** If `(X, ψ)` is jointly Gaussian under `P`,
then `X` is Gaussian under the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem tilted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} {ψ : Ω → ℝ} (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    HasGaussianLaw X (P.tilted ψ) := by
  have hX : AEMeasurable X (P.tilted ψ) :=
    h.fst.aemeasurable.mono_ac (tilted_absolutelyContinuous P ψ)
  refine ⟨hX, ⟨fun L ↦ ?_⟩⟩
  -- Every continuous linear form of `X` is jointly Gaussian with `ψ`.
  have hL : HasGaussianLaw (L ∘ X) (P.tilted ψ) :=
    (h.map_fun ((L.comp (.fst ℝ E ℝ)).prod (.snd ℝ E ℝ))).hasLaw_tilted.hasGaussianLaw
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX, hL.map_eq_gaussianReal,
    integral_map hX (by fun_prop), variance_map (by fun_prop) hX]
  rfl

variable {X Y ψ : Ω → ℝ}

/-- If `(X, ψ)` is jointly Gaussian under `P`, then `X` has mean `E X + cov(X, ψ)` under the
probability measure with density `exp ψ / E[exp ψ]`. -/
theorem integral_tilted (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    (P.tilted ψ)[X] = P[X] + cov[X, ψ; P] := by
  rw [h.hasLaw_tilted.integral_eq, integral_id_gaussianReal]

/-- If `(X, ψ)` is jointly Gaussian under `P`, then `X` has the same variance under `P` and under
the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem variance_tilted (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    Var[X; P.tilted ψ] = Var[X; P] := by
  rw [h.hasLaw_tilted.variance_eq, variance_id_gaussianReal, coe_toNNReal _ (variance_nonneg X P)]

/-- If `((X, Y), ψ)` is jointly Gaussian under `P`, then `X` and `Y` have the same covariance under
`P` and under the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem covariance_tilted (h : HasGaussianLaw (fun ω ↦ ((X ω, Y ω), ψ ω)) P) :
    cov[X, Y; P.tilted ψ] = cov[X, Y; P] := by
  have := h.isProbabilityMeasure
  have := h.tilted.isProbabilityMeasure
  have hL (L : ℝ × ℝ →L[ℝ] ℝ) : HasGaussianLaw (fun ω ↦ (L (X ω, Y ω), ψ ω)) P :=
    h.map_fun ((L.comp (.fst ℝ (ℝ × ℝ) ℝ)).prod (.snd ℝ (ℝ × ℝ) ℝ))
  have hX : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P := hL (.fst ℝ ℝ ℝ)
  have hY : HasGaussianLaw (fun ω ↦ (Y ω, ψ ω)) P := hL (.snd ℝ ℝ ℝ)
  have hXY : HasGaussianLaw (fun ω ↦ ((X + Y) ω, ψ ω)) P := hL (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ)
  -- The covariance is a combination of the variances of `X`, `Y` and `X + Y`.
  have h₁ := variance_add hX.tilted.memLp_two hY.tilted.memLp_two
  have h₂ := variance_add hX.fst.memLp_two hY.fst.memLp_two
  rw [hXY.variance_tilted, hX.variance_tilted, hY.variance_tilted] at h₁
  linarith

/-- For a real Gaussian variable `ψ`, the tilt of `P` by `ψ` has density
`exp ψ / exp (E ψ + Var ψ / 2)` with respect to `P`. -/
theorem tilted_eq_withDensity (h : HasGaussianLaw ψ P) :
    P.tilted ψ = P.withDensity fun ω ↦
      ENNReal.ofReal (exp (ψ ω) / exp (P[ψ] + Var[ψ; P] / 2)) := by
  rw [Measure.tilted, h.integral_exp]

end ProbabilityTheory.HasGaussianLaw
