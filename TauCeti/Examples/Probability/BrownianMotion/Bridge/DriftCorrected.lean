/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.DriftCorrected
public import TauCeti.Probability.BrownianMotion.ContinuumRandomTree
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Vervaat
import TauCeti.Probability.BrownianMotion.Donsker
import TauCeti.Probability.HasLaw

/-!
# Examples: the drift of Brownian motion and its Vervaat transform

Let `B` be a Brownian motion on `[0, 1]`.

* `B` itself is not a Brownian bridge: at time `1` its variance is `1`, and that of the bridge is
  `0`. So the term `t (B 1 - B 0)` in the drift-corrected path cannot be dropped.
* The transform of the drift-corrected path of `B` as a càdlàg path is always `vervaat B`, but
  almost surely the transform of `B` itself as a càdlàg path is not.
* The Vervaat transforms of the rescaled polygonal paths of a random walk with steps of variance
  `1`, without any conditioning, converge in law to that of a Brownian bridge. The steps need not
  be centred, because the transform removes the linear drift.
* The tree coded by `2 vervaat B` is the Brownian continuum random tree.
-/

public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Examples.DriftCorrected

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(I, ℝ)} {P : Measure Ω}

/-- A Brownian motion on `[0, 1]` is not a Brownian bridge. -/
example (hB : IsBrownianOnUnit B P) : ¬ IsBrownianBridge B P := fun hb ↦ by
  have h := (hB.2.2 1 1).symm.trans (hb.2.2 1 1)
  norm_num at h

/-- For a Brownian motion `B` on `[0, 1]`, the Vervaat transform of `B` as a càdlàg path is almost
surely different from its Vervaat transform as a continuous path. They agree after removing the
drift of `B`. -/
example (hB : IsBrownianOnUnit B P) :
    (∀ᵐ ω ∂P, CadlagUnit.vervaat (.ofContinuous (B ω)) ≠ .ofContinuous (B ω).vervaat) ∧
      ∀ ω, CadlagUnit.vervaat (.ofContinuous (B ω).driftCorrected) =
        .ofContinuous (B ω).vervaat := by
  refine ⟨?_, fun ω ↦ CadlagUnit.vervaat_ofContinuous_driftCorrected⟩
  have h1 : ∀ᵐ ω ∂P, B ω 1 ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := toNNReal 1) (by simp)
    exact (hB.hasLaw_eval 1).ae (Measure.ae_ne _ 0)
  filter_upwards [hB.ae_eval_zero, h1] with ω h0 h1
  rw [Ne, CadlagUnit.vervaat_ofContinuous_eq_iff, h0]
  exact h1.symm

/-- The Vervaat transforms of the rescaled polygonal paths of a random walk with independent
identically distributed steps of variance `1` converge in distribution to the Vervaat transform of a
Brownian bridge. The mean `m` of the steps is arbitrary: it adds the linear path `t ↦ √n m t` to the
polygonal path, and the transform does not see it. -/
example {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {b : Ω → C(I, ℝ)} (hb : IsBrownianBridge b P) {ξ : ℕ → Ω' → ℝ}
    (hξ : iIndepFun ξ P') (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P' P')
    (hvar : Var[ξ 0; P'] = 1) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ vervaat (interpolate n fun j ↦
        (√n)⁻¹ * ∑ i ∈ Finset.range j, ξ i ω)) atTop (fun ω ↦ vervaat (b ω)) (fun _ ↦ P') P := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianOnUnit
  have := hQ.isProbabilityMeasure
  have hL2 : MemLp (ξ 0) 2 P' :=
    memLp_two_of_variance_ne_zero (hident 0).aemeasurable_fst.aestronglyMeasurable (by simp [hvar])
  -- Donsker's theorem is about the centred walk, whose drift-corrected path is the same.
  have h := hQ.tendstoInDistribution_vervaat hb <| by
    simpa [hvar] using hξ.tendstoInDistribution_interpolate_brownian hident hL2 hQ
  refine h.congr (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  beta_reduce
  rw [← vervaat_driftCorrected, driftCorrected_interpolate,
    ← vervaat_driftCorrected (interpolate n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ξ i ω),
    driftCorrected_interpolate]
  congr 2 with k
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    field_simp
    ring

/-- The class of the tree coded by twice the Vervaat transform of a Brownian motion on `[0, 1]` has
the law of the Brownian continuum random tree. -/
example (hB : IsBrownianOnUnit B P) : HasLaw (fun ω ↦ crtClass (vervaat (B ω))) crtMeasure P := by
  simpa using hB.isBrownianBridge_driftCorrected.hasLaw_crtClass_vervaat

end TauCeti.Examples.DriftCorrected
