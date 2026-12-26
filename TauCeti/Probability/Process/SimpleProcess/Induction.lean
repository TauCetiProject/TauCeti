/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.MonotoneClass
import TauCeti.Probability.Process.SimpleProcess.Density

/-!
# The monotone class principle for bounded predictable processes

A property of processes which holds for simple processes, is stable under sums of bounded
predictable processes, and is stable under pointwise limits of uniformly bounded sequences of
predictable processes, holds for every bounded predictable process
(`MeasureTheory.IsStronglyPredictable.induction_of_norm_le`).

This extends identities from the elementary integral of simple processes to stochastic integrals:
the additivity of the integral and a dominated convergence theorem give the two stability
properties.

The time index is a linear order with a least element and a countable cofinal sequence. The last
condition cannot be omitted: a simple process vanishes after some time. If there is no countable
cofinal sequence, that is, if every sequence of times has a strict upper bound, then every pointwise
limit of a sequence of simple processes vanishes from some time on, but the nonzero constant
processes do not.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.

## Provenance

`MeasureTheory.IsStronglyPredictable.induction_of_norm_le` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Induction.lean` by Rémy Degenne, declaration
`ProbabilityTheory.IsControlIntegrable.induction_of_norm_le`.
-/

public section

open Filter Function Set TauCeti
open scoped Topology

namespace MeasureTheory.IsStronglyPredictable

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [(atTop : Filter ι).IsCountablyGenerated]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Monotone class principle for bounded predictable processes**: a property of processes which
holds for simple processes, is stable under sums of bounded predictable processes, and is stable
under pointwise limits of uniformly bounded sequences of predictable processes, holds for every
bounded predictable process. -/
theorem induction_of_norm_le {motive : (ι → Ω → E) → Prop}
    (simple : ∀ W : SimpleProcess E 𝓕, motive W)
    (add : ∀ ⦃V W : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V → IsStronglyPredictable 𝓕 W →
      (∃ C, ∀ t ω, ‖V t ω‖ ≤ C) → (∃ C, ∀ t ω, ‖W t ω‖ ≤ C) → motive V → motive W →
      motive (V + W))
    (lim : ∀ ⦃W : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃C : ℝ⦄, (∀ n, IsStronglyPredictable 𝓕 (W n)) →
      (∀ n t ω, ‖W n t ω‖ ≤ C) → (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) →
      (∀ n, motive (W n)) → motive V)
    {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ t ω, ‖V t ω‖ ≤ C) :
    motive V := by
  have h_simple {S : Set (ι × Ω)} {c : E}
      (h : ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = S.indicator fun _ ↦ c) :
      motive (curry (S.indicator fun _ ↦ c)) := by
    obtain ⟨W, hW⟩ := h
    rw [← hW, curry_uncurry]
    exact simple W
  have h_curry {f : ι × Ω → E} (hf : StronglyMeasurable[𝓕.predictable] f) :
      IsStronglyPredictable 𝓕 (curry f) :=
    .of_stronglyMeasurable_uncurry (by rwa [uncurry_curry])
  refine hV.stronglyMeasurable_uncurry.induction_of_norm_le_of_isPiSystem
    (motive := fun f ↦ motive (curry f)) 𝓕.predictable_eq_generateFrom_elementarySets
    𝓕.isPiSystem_elementarySets (fun c ↦ ?_)
    (fun S hS c ↦ h_simple (SimpleProcess.exists_eq_indicator_of_mem_elementarySets hS c))
    (fun f g hf hg ⟨C, hC⟩ ⟨D, hD⟩ ↦ add (h_curry hf) (h_curry hg) ⟨C, fun t ω ↦ hC (t, ω)⟩
      ⟨D, fun t ω ↦ hD (t, ω)⟩)
    (fun f g C hf hC h_lim ↦ lim (fun n ↦ h_curry (hf n)) (fun n t ω ↦ hC n (t, ω))
      fun t ω ↦ h_lim (t, ω))
    fun p ↦ hC p.1 p.2
  -- a constant process is the limit of its products by the indicators of finite unions of
  -- elementary predictable sets
  obtain ⟨S, hS, hS_univ⟩ := 𝓕.isCountablySpanning_elementarySets
  have hW (n : ℕ) : ∃ W : SimpleProcess E 𝓕,
      uncurry ⇑W = (accumulate S n).indicator fun _ ↦ c := by
    simpa only [sUnion_image, mem_Iic, ← accumulate_def] using
      SimpleProcess.exists_eq_indicator_sUnion ((finite_Iic n).image S)
        (image_subset_iff.2 fun i _ ↦ hS i) c
  refine lim (W := fun n ↦ curry ((accumulate S n).indicator fun _ ↦ c)) (C := ‖c‖) (fun n ↦ ?_)
    (fun n t ω ↦ norm_indicator_le_norm_self _ _) (fun t ω ↦ ?_) fun n ↦ h_simple (hW n)
  · obtain ⟨W, hW⟩ := hW n
    rw [← hW, curry_uncurry]
    exact W.isStronglyPredictable
  · have h := (monotone_accumulate (s := S)).tendsto_indicator _ (fun _ ↦ c) (t, ω)
    rw [iUnion_accumulate, hS_univ, indicator_univ] at h
    exact h.mono_right (pure_le_nhds _)

end MeasureTheory.IsStronglyPredictable
