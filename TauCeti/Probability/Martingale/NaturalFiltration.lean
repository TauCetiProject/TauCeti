/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Basic

/-!
# Martingales for the natural filtration of a process

The natural filtration of a process `Y` at time `s` consists of the events determined by the path of
`Y` up to `s`. So a process adapted to this filtration is a martingale exactly when its increments
after `s` integrate to zero against the bounded measurable functionals of the path of `Y` up to `s`
(`MeasureTheory.StronglyAdapted.martingale_natural_iff_integral_smul_sub_eq_zero`). This is the form
in which martingale problems are stated without naming a filtration, and it depends only on the
joint law of the two processes.
-/

public section

open Set TopologicalSpace

namespace MeasureTheory

/-- **Martingales for a natural filtration, by test functions.** An integrable process `X` adapted
to the natural filtration of `Y` is a martingale exactly when every increment `X t - X s`, `s ≤ t`,
integrates to zero against every bounded measurable functional of the path of `Y` up to time `s`. -/
theorem StronglyAdapted.martingale_natural_iff_integral_smul_sub_eq_zero {Ω ι E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] [∀ i, MetrizableSpace (β i)]
    [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)] {Y : (i : ι) → Ω → β i}
    {hY : ∀ i, StronglyMeasurable (Y i)} [SigmaFiniteFiltration μ (Filtration.natural Y hY)]
    {X : ι → Ω → E} (hX : StronglyAdapted (Filtration.natural Y hY) X)
    (hint : ∀ t, Integrable (X t) μ) :
    Martingale X (Filtration.natural Y hY) μ ↔ ∀ s t, s ≤ t →
      ∀ G : ((c : Iic s) → β c) → ℝ, Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
        ∫ ω, G (fun c ↦ Y c ω) • (X t ω - X s ω) ∂μ = 0 := by
  refine ⟨fun h s t hst G hG _ ↦ h.integral_smul_sub_eq_zero hst ?_,
    fun h ↦ (hX.martingale_iff_setIntegral_eq hint).2 fun s t hst A hA ↦ ?_⟩
  · refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    rw [Filtration.natural_eq_comap]
    exact hG.comp (comap_measurable _)
  have hAm := (Filtration.natural Y hY).le s A hA
  rw [Filtration.natural_eq_comap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have key := h s t hst (B.indicator fun _ ↦ 1) (measurable_const.indicator hB)
    ⟨1, fun z ↦ by by_cases hz : z ∈ B <;> simp [hz]⟩
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (hint t).integrableOn (hint s).integrableOn,
    ← integral_indicator hAm, ← key]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : (fun c : Iic s ↦ Y c ω) ∈ B <;> simp [indicator, hω]

end MeasureTheory
