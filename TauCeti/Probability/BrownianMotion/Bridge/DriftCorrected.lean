/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Topology.ContinuousMap.Vervaat
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.BrownianMotion.Bridge.Minimum
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The drift-corrected path of Brownian motion, and its Vervaat transform

Let `B` be a Brownian motion on `[0, 1]`. Its drift-corrected path `t ↦ B t - t (B 1 - B 0)` is a
Brownian bridge (`TauCeti.IsBrownianOnUnit.isBrownianBridge_driftCorrected`).

The Vervaat transform `ContinuousMap.vervaat` removes the linear drift of a path before shifting it
cyclically to its first minimum. So it can be applied to `B`, which is not a loop, and
`vervaat B` has the law of the Vervaat transform of a Brownian bridge
(`TauCeti.IsBrownianOnUnit.identDistrib_vervaat`). The Vervaat transform is continuous at almost
every path of `B`. Hence, if random continuous paths converge in law to `B`, then their Vervaat
transforms converge in law to that of a Brownian bridge. By Donsker's theorem this applies to the
rescaled polygonal paths of random walks whose steps are independent, identically distributed and of
variance `1`, without conditioning on their final values. The steps need not be centred: their mean
only adds a linear drift to the path, which the transform removes.

## Main results

In the namespace `TauCeti.IsBrownianOnUnit`:

* `isBrownianBridge_driftCorrected`: the drift-corrected path of a Brownian motion on `[0, 1]` is a
  Brownian bridge.
* `identDistrib_vervaat`: the Vervaat transforms of a Brownian motion on `[0, 1]` and of a Brownian
  bridge have the same law.
* `ae_continuousAt_vervaat`: the Vervaat transform is almost surely continuous at a Brownian motion
  on `[0, 1]`.
* `tendstoInDistribution_vervaat`: the Vervaat transforms of random paths converging in law to a
  Brownian motion on `[0, 1]` converge in law to that of a Brownian bridge.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.B, for the bridge `B t - t B 1`.
* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149, for the transform of the bridge.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.BrownianBridge`, `isGaussianProcess_path`, `integral_path` and
  `covariance_path`: an earlier formalization, for the path `B t - B 0 - t (B 1 - B 0)` of a
  constructed Brownian motion `B`.
-/

public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.IsBrownianOnUnit

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(I, ℝ)} {P : Measure Ω}

/-- **The drift-corrected path of Brownian motion is a Brownian bridge**: if `B` is a Brownian
motion on `[0, 1]`, then the random path `t ↦ B t - t (B 1 - B 0)` is a Brownian bridge. -/
theorem isBrownianBridge_driftCorrected (hB : IsBrownianOnUnit B P) :
    IsBrownianBridge (fun ω ↦ driftCorrected (B ω)) P := by
  have := hB.isProbabilityMeasure
  have hL (t : I) : MemLp (fun ω ↦ B ω t) 2 P := (hB.1.hasGaussianLaw_eval t).memLp_two
  have hL1 (t : I) : MemLp (fun ω ↦ t * B ω 1) 2 P := (hL 1).const_mul _
  have h (t : I) : (fun ω ↦ driftCorrected (B ω) t) =ᵐ[P] fun ω ↦ B ω t - t * B ω 1 := by
    filter_upwards [hB.ae_eval_zero] with ω hω
    simp [hω]
  refine ⟨hB.1.of_isGaussianProcess fun t ↦ ?_, fun t ↦ ?_, fun s t ↦ ?_⟩
  · classical
    exact ⟨{t, 0, 1}, .proj ⟨t, by simp⟩ - (t : ℝ) • (.proj ⟨1, by simp⟩ - .proj ⟨0, by simp⟩),
      fun ω ↦ by simp⟩
  · rw [integral_congr_ae (h t), integral_sub ((hL t).integrable one_le_two)
      ((hL1 t).integrable one_le_two), integral_const_mul, hB.2.1, hB.2.1, mul_zero, sub_zero]
  · rw [covariance_congr_ae (h s) (h t),
      covariance_fun_sub_fun_sub (hL s) (hL1 s) (hL t) (hL1 t)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hB.2.2]
    simp [unitInterval.le_one]
    ring

/-- The Vervaat transform is continuous at almost every path of a Brownian motion on `[0, 1]`. -/
theorem ae_continuousAt_vervaat (hB : IsBrownianOnUnit B P) :
    ∀ᵐ ω ∂P, ContinuousAt vervaat (B ω) :=
  hB.isBrownianBridge_driftCorrected.ae_subsingleton_argmin.mono fun _ ↦
    continuousAt_vervaat_of_unique_min

variable {Ω' : Type*} [MeasurableSpace Ω'] {b : Ω' → C(I, ℝ)} {P' : Measure Ω'}

/-- **The Vervaat transforms of Brownian motion and of the Brownian bridge have the same law**,
because the Vervaat transform first removes the linear drift. -/
theorem identDistrib_vervaat (hB : IsBrownianOnUnit B P) (hb : IsBrownianBridge b P') :
    IdentDistrib (fun ω ↦ vervaat (B ω)) (fun ω ↦ vervaat (b ω)) P P' := by
  simpa only [Function.comp_def, vervaat_driftCorrected] using
    (hB.isBrownianBridge_driftCorrected.hasLaw.identDistrib hb.hasLaw).comp measurable_vervaat

/-- If random continuous paths converge in law to a Brownian motion on `[0, 1]`, then their Vervaat
transforms converge in law to the Vervaat transform of any Brownian bridge. -/
theorem tendstoInDistribution_vervaat {ι : Type*} {Ω'' : ι → Type*}
    {_ : ∀ i, MeasurableSpace (Ω'' i)} {μ : ∀ i, Measure (Ω'' i)} [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {l : Filter ι} {X : ∀ i, Ω'' i → C(I, ℝ)}
    (hB : IsBrownianOnUnit B P) (hb : IsBrownianBridge b P')
    (hX : TendstoInDistribution X l B μ P) :
    TendstoInDistribution (fun i ω ↦ vervaat (X i ω)) l (fun ω ↦ vervaat (b ω)) μ P' := by
  have h := hX.comp_of_ae_continuousAt (fun _ ↦ measurable_vervaat.aemeasurable)
    ((ae_map_iff hB.aemeasurable (measurableSet_of_continuousAt _)).2 hB.ae_continuousAt_vervaat)
  have hBb := hB.identDistrib_vervaat hb
  exact h.congr_map h.forall_aemeasurable hBb.aemeasurable_snd (.of_forall fun _ ↦ rfl) hBb.map_eq

end TauCeti.IsBrownianOnUnit
