/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Analysis.Calculus.ContinuousMap.Volterra

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Distributions.Gaussian.ContinuousMap
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Process.VolterraTransform

/-!
# The Volterra transform of Brownian motion

Let `B` be a Brownian motion, `T ≥ 0` and `K` a continuous real function on `[0, T]`. The Volterra
transform `Y t = B t + ∫ u in 0..t, K u * B u` of `B` on `[0, T]` is a centred Gaussian process with
covariance

`min t s + ∫ u in 0..t, K u * min u s + ∫ v in 0..s, K v * min t v +
∫ u in 0..t, ∫ v in 0..s, K u * K v * min u v`.

The Brownian motion enters through a random continuous path `X : Ω → C([0, T], ℝ)` whose value at
each time `t` is almost surely `B t`. The exceptional null set may depend on `t`, so `X` can be the
restriction to `[0, T]` of any continuous modification of `B`. The case `T = 0` is allowed.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess_volterraTransform`: the Volterra
  transform of Brownian motion is a Gaussian process.
* `ProbabilityTheory.IsPreBrownianReal.integral_volterraTransform`: it is centred.
* `ProbabilityTheory.IsPreBrownianReal.covariance_volterraTransform`: its covariance function.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Chapter I, §3 (Gaussian
  processes).
-/

public section

open MeasureTheory Set
open scoped ContinuousMap NNReal

namespace ProbabilityTheory.IsPreBrownianReal

open ContinuousMap (volterraTransform)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ}
  {X : Ω → C(Icc 0 T, ℝ)}

/-- **The Volterra transform of Brownian motion is a Gaussian process.** -/
theorem isGaussianProcess_volterraTransform (hB : IsPreBrownianReal B P) (hT : 0 ≤ T)
    (K : C(Icc 0 T, ℝ)) (hX : ∀ t : Icc 0 T, (fun ω ↦ X ω t) =ᵐ[P] B (t : ℝ).toNNReal) :
    IsGaussianProcess (fun t ω ↦ volterraTransform hT K (X ω) t) P :=
  ContinuousMap.isGaussianProcess_volterraTransform hT K (hB.isGaussianProcess_continuousMap hX)

/-- The Volterra transform of Brownian motion is centred. -/
theorem integral_volterraTransform (hB : IsPreBrownianReal B P) (hT : 0 ≤ T)
    (K : C(Icc 0 T, ℝ)) (hX : ∀ t : Icc 0 T, (fun ω ↦ X ω t) =ᵐ[P] B (t : ℝ).toNNReal)
    (t : Icc 0 T) : ∫ ω, volterraTransform hT K (X ω) t ∂P = 0 := by
  have hXint := (hB.isGaussianProcess_continuousMap hX).hasGaussianLaw_continuousMap.integrable
  have h0 (s : Icc 0 T) : ∫ ω, X ω s ∂P = 0 :=
    (integral_congr_ae (hX s)).trans (hB.integral_eval _)
  rw [ContinuousMap.integral_volterraTransform_apply hT K hXint]
  simp [h0]

/-- **Covariance of the Volterra transform of Brownian motion.** The covariance of the values at
`t` and `s` is the sum of the Brownian covariance `min t s`, the integrals of `K u * min u s` over
`[0, t]` and of `K v * min t v` over `[0, s]`, and the double integral of `K u * K v * min u v` over
`[0, t] × [0, s]`. -/
theorem covariance_volterraTransform (hB : IsPreBrownianReal B P) (hT : 0 ≤ T)
    (K : C(Icc 0 T, ℝ)) (hX : ∀ t : Icc 0 T, (fun ω ↦ X ω t) =ᵐ[P] B (t : ℝ).toNNReal)
    (t s : Icc 0 T) :
    cov[fun ω ↦ volterraTransform hT K (X ω) t, fun ω ↦ volterraTransform hT K (X ω) s; P] =
      min (t : ℝ) s + (∫ u in 0..t, K (projIcc 0 T hT u) * min u s) +
        (∫ v in 0..s, K (projIcc 0 T hT v) * min (t : ℝ) v) +
        ∫ u in 0..t, ∫ v in 0..s,
          K (projIcc 0 T hT u) * K (projIcc 0 T hT v) * min u v := by
  have hG := (hB.isGaussianProcess_continuousMap hX).hasGaussianLaw_continuousMap
  have := hG.isProbabilityMeasure
  have hcov (r q : Icc 0 T) : cov[fun ω ↦ X ω r, fun ω ↦ X ω q; P] = min (r : ℝ) q := by
    rw [TauCeti.covariance_congr_ae (hX r) (hX q), hB.covariance_eval]
    simp [r.property.1, q.property.1]
  have hproj (r : Icc 0 T) {u : ℝ} (hu : u ∈ uIcc 0 (r : ℝ)) : (projIcc 0 T hT u : ℝ) = u :=
    congrArg Subtype.val (projIcc_of_mem hT (uIcc_subset_Icc (left_mem_Icc.2 hT) r.property hu))
  rw [ContinuousMap.covariance_volterraTransform hT K hG.memLp_two]
  simp only [hcov]
  congr 1
  · congr 1
    · congr 1
      exact intervalIntegral.integral_congr fun u hu ↦ by simp only [hproj t hu]
    · exact intervalIntegral.integral_congr fun v hv ↦ by simp only [hproj s hv]
  · exact intervalIntegral.integral_congr fun u hu ↦
      intervalIntegral.integral_congr fun v hv ↦ by simp only [hproj t hu, hproj s hv]

end ProbabilityTheory.IsPreBrownianReal
