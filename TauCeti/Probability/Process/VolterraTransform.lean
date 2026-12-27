/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Analysis.Calculus.ContinuousMap.Volterra

import TauCeti.Probability.Distributions.Gaussian.ContinuousMap
import TauCeti.Probability.Moments.Covariance.StrongDual

/-!
# Volterra transforms of random continuous paths

Let `X` be a random continuous path on `[a, b]`, let `K` be a continuous real function on `[a, b]`,
and let `Y t = X t + ∫ u in a..t, K u • X u` be the Volterra transform of `X`
(`ContinuousMap.volterraTransform`). This file describes the law of `Y` through that of `X`. If `X`
is a Gaussian process then so is `Y`, the mean of `Y` is the Volterra transform of the mean of `X`,
and the covariance of `Y` is obtained from the covariance of `X` by applying the transform in each
of the two time variables. For the last two statements `X` need not be Gaussian: it is enough that
it is integrable, respectively square integrable, as a random element of the space of continuous
paths.

## Main results

* `ContinuousMap.isGaussianProcess_volterraTransform`: the Volterra transform of a continuous
  Gaussian process is a Gaussian process.
* `ContinuousMap.integral_volterraTransform_apply`: the mean of the Volterra transform.
* `ContinuousMap.covariance_volterraTransform_left`: the covariance of the Volterra transform with
  a square-integrable random variable.
* `ContinuousMap.covariance_volterraTransform`: the covariance function of the Volterra transform.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Chapter I, §3 (Gaussian
  processes).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ContinuousMap

namespace ContinuousMap

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a b : ℝ} (hab : a ≤ b)
  (K : C(Icc a b, ℝ))

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Ω → C(Icc a b, E)}

/-- **The Volterra transform of a continuous Gaussian process is a Gaussian process.** -/
theorem isGaussianProcess_volterraTransform [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hX : IsGaussianProcess (fun t ω ↦ X ω t) P) :
    IsGaussianProcess (fun t ω ↦ volterraTransform hab K (X ω) t) P :=
  hX.continuousLinearMap_apply (volterraTransform hab K).toContinuousLinearMap

/-- The mean of the Volterra transform of an integrable random path is the Volterra transform of
its mean. -/
theorem integral_volterraTransform_apply (hX : Integrable X P) (t : Icc a b) :
    ∫ ω, volterraTransform hab K (X ω) t ∂P =
      ∫ ω, X ω t ∂P + ∫ u in a..t, K (projIcc a b hab u) • ∫ ω, X ω (projIcc a b hab u) ∂P := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [intervalIntegral, integral_of_not_completeSpace hE, sub_zero, add_zero]
  have hT : Integrable (fun ω ↦ volterraTransform hab K (X ω)) P :=
    (volterraTransform hab K).toContinuousLinearMap.integrable_comp hX
  rw [← integral_apply hT, ContinuousLinearEquiv.integral_comp_comm, volterraTransform_apply]
  simp only [integral_apply hX]

end Vector

variable [IsFiniteMeasure P] {X : Ω → C(Icc a b, ℝ)} {Y : Ω → ℝ}

/-- The covariance of the Volterra transform of a square-integrable random path with a
square-integrable variable `Y` is the Volterra transform of the covariance of the path with `Y`. -/
theorem covariance_volterraTransform_left (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (t : Icc a b) :
    cov[fun ω ↦ volterraTransform hab K (X ω) t, Y; P] =
      cov[fun ω ↦ X ω t, Y; P] +
        ∫ u in a..t, K (projIcc a b hab u) * cov[fun ω ↦ X ω (projIcc a b hab u), Y; P] := by
  have h := covariance_strongDual_left hX hY
    (evalCLM ℝ t ∘L (volterraTransform hab K).toContinuousLinearMap)
  have h' (s : Icc a b) := covariance_strongDual_left hX hY (evalCLM ℝ s)
  simp only [evalCLM_apply] at h'
  simp only [h']
  simpa using h

/-- **Covariance of the Volterra transform.** For a square-integrable random path `X` with
covariance function `c`, the covariance of the values of its Volterra transform at `t` and `s` is
`c t s + ∫ u in a..t, K u * c u s + ∫ v in a..s, K v * c t v +
∫ u in a..t, ∫ v in a..s, K u * K v * c u v`. -/
theorem covariance_volterraTransform (hX : MemLp X 2 P) (t s : Icc a b) :
    cov[fun ω ↦ volterraTransform hab K (X ω) t, fun ω ↦ volterraTransform hab K (X ω) s; P] =
      cov[fun ω ↦ X ω t, fun ω ↦ X ω s; P] +
        (∫ u in a..t, K (projIcc a b hab u) *
          cov[fun ω ↦ X ω (projIcc a b hab u), fun ω ↦ X ω s; P]) +
        (∫ v in a..s, K (projIcc a b hab v) *
          cov[fun ω ↦ X ω t, fun ω ↦ X ω (projIcc a b hab v); P]) +
        ∫ u in a..t, ∫ v in a..s, K (projIcc a b hab u) * K (projIcc a b hab v) *
          cov[fun ω ↦ X ω (projIcc a b hab u), fun ω ↦ X ω (projIcc a b hab v); P] := by
  have hXs (r : Icc a b) : MemLp (fun ω ↦ X ω r) 2 P := by
    simpa [Function.comp_def] using (evalCLM ℝ r).comp_memLp' hX
  have hTs : MemLp (fun ω ↦ volterraTransform hab K (X ω) s) 2 P := by
    simpa [Function.comp_def] using
      (evalCLM ℝ s ∘L (volterraTransform hab K).toContinuousLinearMap).comp_memLp' hX
  have hright (r : Icc a b) : cov[fun ω ↦ X ω r, fun ω ↦ volterraTransform hab K (X ω) s; P] =
      cov[fun ω ↦ X ω r, fun ω ↦ X ω s; P] + ∫ v in a..s, K (projIcc a b hab v) *
        cov[fun ω ↦ X ω r, fun ω ↦ X ω (projIcc a b hab v); P] := by
    simp_rw [covariance_comm (fun ω ↦ X ω r)]
    exact covariance_volterraTransform_left hab K hX (hXs r) s
  have hcont {Z : Ω → ℝ} (hZ : MemLp Z 2 P) : Continuous fun u ↦ K (projIcc a b hab u) *
      cov[fun ω ↦ X ω (projIcc a b hab u), Z; P] :=
    (K.continuous.comp continuous_projIcc).mul
      ((continuous_covariance_apply hX hZ).comp continuous_projIcc)
  have hdouble : ∫ u in a..t, ∫ v in a..s, K (projIcc a b hab u) * K (projIcc a b hab v) *
      cov[fun ω ↦ X ω (projIcc a b hab u), fun ω ↦ X ω (projIcc a b hab v); P] =
      (∫ u in a..t, K (projIcc a b hab u) *
        cov[fun ω ↦ X ω (projIcc a b hab u), fun ω ↦ volterraTransform hab K (X ω) s; P]) -
      ∫ u in a..t, K (projIcc a b hab u) *
        cov[fun ω ↦ X ω (projIcc a b hab u), fun ω ↦ X ω s; P] := by
    rw [← intervalIntegral.integral_sub ((hcont hTs).intervalIntegrable _ _)
      ((hcont (hXs s)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [hright, mul_add, add_sub_cancel_left, mul_assoc,
      intervalIntegral.integral_const_mul]
  rw [covariance_volterraTransform_left hab K hX hTs, hright, hdouble]
  ring

end ContinuousMap
