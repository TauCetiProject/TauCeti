/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import Mathlib.Analysis.Complex.HalfPlane
import TauCeti.Topology.UniformSpace.Equicontinuity.CountablyGenerated

/-!
# The continuity theorem for resolvent transforms

Let the resolvent transforms `m_{μᵢ}(z) = ∫ (x - z)⁻¹ dμᵢ(x)` of probability measures on `ℝ`
converge, along an arbitrary filter, to a function `g` at every point of the upper half-plane.
For a nontrivial filter, `g` is the transform of a measure of mass at most `1`, since mass can
escape to infinity.
For any filter, if `iy g(iy) → -1` as `y → ∞`, the measures converge weakly
to a probability measure. This is the resolvent analogue of Lévy's continuity theorem.
The limiting measure is part of the conclusion, whereas
`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform` has it as a hypothesis.

## Main results

* `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_tendsto_resolventTransform`: the continuity
  theorem.
* `MeasureTheory.ProbabilityMeasure.continuousAt_of_tendsto_resolventTransform`: a limit of
  transforms along a nontrivial filter is continuous in the upper half-plane.

## References

* J. S. Geronimo, T. P. Hill, *Necessary and sufficient condition that the limit of Stieltjes
  transforms is a Stieltjes transform*, J. Approx. Theory 121 (2003), 54–60.
-/

public section

open Filter Complex Set Topology

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι}

namespace ProbabilityMeasure

variable {μs : ι → ProbabilityMeasure ℝ}

/-- If the resolvent transforms of probability measures `μᵢ` on `ℝ` converge to a function `g` at
every point of the upper half-plane along a nontrivial filter, then `g` is
continuous there. -/
theorem continuousAt_of_tendsto_resolventTransform [l.NeBot] {g : ℂ → ℂ}
    (h : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l (𝓝 (g z)))
    {z : ℂ} (hz : 0 < z.im) : ContinuousAt g z := by
  have heq : EquicontinuousOn (fun i ↦ resolventTransform (μs i : Measure ℝ))
      {z : ℂ | 0 < z.im} := fun w hw ↦
    ((equicontinuousAt_resolventTransform hw.ne').comp μs).equicontinuousWithinAt _
  exact (Tendsto.continuousOn_of_equicontinuousOn h heq).continuousAt
    ((isOpen_im_gt 0).mem_nhds hz)

/-- **Continuity theorem for resolvent transforms.** If the resolvent transforms of probability
measures `μᵢ` on `ℝ` converge at every point of the upper half-plane to a function `g` with
`iy g(iy) → -1` as `y → ∞`, then `μᵢ` converges weakly to a probability measure. -/
theorem exists_tendsto_of_tendsto_resolventTransform {g : ℂ → ℂ}
    (hg : Tendsto (fun y : ℝ ↦ y * I * g (y * I)) atTop (𝓝 (-1)))
    (h : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l (𝓝 (g z))) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto μs l (𝓝 μ) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact ⟨⟨Measure.dirac 0, inferInstance⟩, tendsto_bot⟩
  let U := {z : ℂ | 0 < z.im}
  have heq : EquicontinuousOn (fun i ↦ resolventTransform (μs i : Measure ℝ)) U :=
    fun w hw ↦ ((equicontinuousAt_resolventTransform hw.ne').comp μs).equicontinuousWithinAt _
  have hU := (equicontinuous_restrict_iff _).2 heq
  obtain ⟨l', hc, hle, h'⟩ :=
    hU.exists_isCountablyGenerated_forall_tendsto (l := l) (f := fun z : U ↦ g z)
      (fun z ↦ h z z.property)
  have : l'.NeBot := hl.mono hle
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l'
  let ρ := μs ∘ u
  have hρg {z : ℂ} (hz : 0 < z.im) :
      Tendsto (fun n ↦ resolventTransform (ρ n : Measure ℝ) z) atTop (𝓝 (g z)) :=
    (h' ⟨z, hz⟩).comp hu
  -- The sequence is tight, so it converges weakly, and its limit has transform `g`.
  have htight : IsTightMeasureSet {(ρ n : Measure ℝ) | n} :=
    isTightMeasureSet_range_of_tendsto_resolventTransform hg fun y hy ↦ hρg (by simpa using hy)
  obtain ⟨ν, hν, -⟩ := existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
    htight (D := {z : ℂ | 0 < z.im}) (z₀ := I) (by simp)
    (mem_closure_ne_iff_frequently_within.2 (eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_im_gt 0).mem_nhds (by simp : 0 < I.im))).frequently) fun z hz ↦ hρg hz
  have hemb := isEmbedding_resolventTransform (D := U) (fun _ hz ↦ hz.ne') subset_closure
  refine ⟨ν, hemb.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun z ↦ ?_)⟩
  have hz : 0 < (z : ℂ).im := z.property
  rw [tendsto_nhds_unique (tendsto_resolventTransform_of_tendsto hν hz.ne') (hρg hz)]
  exact h z hz

end ProbabilityMeasure

end MeasureTheory
