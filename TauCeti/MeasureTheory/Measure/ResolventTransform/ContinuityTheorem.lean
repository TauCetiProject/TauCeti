/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import Mathlib.Analysis.Complex.HalfPlane
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Topology.UniformSpace.Equicontinuity.CountablyGenerated

/-!
# The continuity theorem for resolvent transforms

Let the resolvent transforms `m_{μᵢ}(z) = ∫ (x - z)⁻¹ dμᵢ(x)` of probability measures on `ℝ`
converge along an arbitrary filter to a function `g` on the positive imaginary axis.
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
measures `μᵢ` on `ℝ` converge at every point of the positive imaginary axis to a function `g` with
`iy g(iy) → -1` as `y → ∞`, then `μᵢ` converges weakly to a probability measure. -/
theorem exists_tendsto_of_tendsto_resolventTransform {g : ℂ → ℂ}
    (hg : Tendsto (fun y : ℝ ↦ y * I * g (y * I)) atTop (𝓝 (-1)))
    (h : ∀ y : ℝ, 0 < y →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) (y * I)) l (𝓝 (g (y * I)))) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto μs l (𝓝 μ) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact ⟨⟨Measure.dirac 0, inferInstance⟩, tendsto_bot⟩
  let p (y : ℝ) : ℂ := y * I
  let D := p '' Ioi 0
  have him {z : ℂ} (hz : z ∈ D) : 0 < z.im := by
    obtain ⟨y, hy, rfl⟩ := hz
    simpa [p] using hy
  have hacc : I ∈ closure (D \ {I}) := by
    have hp : Continuous p := continuous_ofReal.mul continuous_const
    have hsub : p '' Ioi 1 ⊆ D \ {I} := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨mem_image_of_mem p (zero_lt_one.trans hy), fun heq ↦ hy.ne' ?_⟩
      simpa [p] using congrArg Complex.im heq
    have hone : (1 : ℝ) ∈ closure (Ioi 1) := by simp [closure_Ioi]
    simpa [p] using closure_mono hsub (mem_closure_image hp.continuousAt hone)
  have heq : EquicontinuousOn (fun i ↦ resolventTransform (μs i : Measure ℝ)) D :=
    fun w hw ↦ ((equicontinuousAt_resolventTransform (him hw).ne').comp μs).equicontinuousWithinAt _
  have hD (z : D) :
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) (z : ℂ)) l (𝓝 (g z)) := by
    obtain ⟨_, y, hy, rfl⟩ := z
    exact h y hy
  have hU := (equicontinuous_restrict_iff _).2 heq
  obtain ⟨l', hc, hle, h'⟩ :=
    hU.exists_isCountablyGenerated_forall_tendsto (f := fun z : D ↦ g z) hD
  have : l'.NeBot := hl.mono hle
  have seq (u : ℕ → ι) (hu : Tendsto u atTop l') :
      ∃ ν : ProbabilityMeasure ℝ, Tendsto (μs ∘ u) atTop (𝓝 ν) ∧
        EqOn (resolventTransform (ν : Measure ℝ)) g D := by
    have htight := isTightMeasureSet_range_of_tendsto_resolventTransform
      (μ := fun n ↦ (μs (u n) : Measure ℝ)) hg fun y hy ↦
        (h' ⟨p y, mem_image_of_mem p hy⟩).comp hu
    obtain ⟨ν, hν, -⟩ := existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
      (μs := μs ∘ u) (f := g) htight (by simp) hacc fun z hz ↦ (h' ⟨z, hz⟩).comp hu
    exact ⟨ν, hν, fun z hz ↦ tendsto_nhds_unique
      (tendsto_resolventTransform_of_tendsto hν (him hz).ne') ((h' ⟨z, hz⟩).comp hu)⟩
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l'
  obtain ⟨ν, -, hν⟩ := seq u hu
  refine ⟨ν, Tendsto.mono_left (tendsto_of_seq_tendsto fun v hv ↦ ?_) hle⟩
  obtain ⟨ρ, hρ, he⟩ := seq v hv
  have e : ρ = ν := toMeasure_injective (Measure.ext_of_frequently_resolventTransform_eq
    (z₀ := I) (by simp) ((mem_closure_ne_iff_frequently_within.mp hacc).mono
      fun _ hz ↦ (he hz).trans (hν hz).symm))
  exact e ▸ hρ

end ProbabilityMeasure

end MeasureTheory
