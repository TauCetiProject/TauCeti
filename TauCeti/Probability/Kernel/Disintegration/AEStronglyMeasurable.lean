/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Kernel.Randomization

/-!
# Almost everywhere measurable functions of the first coordinate

A function `f` of the first coordinate that is almost everywhere strongly measurable for an
s-finite measure `ρ` on `α × Ω` is almost everywhere strongly measurable for `ρ.fst` if
`Ω` is a standard Borel space. For a product measure this is Mathlib's
`MeasureTheory.AEStronglyMeasurable.comp_fst_iff`. After passing to an equivalent finite
measure, conditional randomization writes the law as a measurable image
of a product with an independent uniform variable, preserving the first
coordinate. Pulling back to that product gives the general case.

## Main results

* `MeasureTheory.aestronglyMeasurable_comp_fst_iff`: `(a, b) ↦ f a` is almost everywhere
  strongly measurable for `ρ` exactly when `f` is for `ρ.fst`.
-/

public section

open unitInterval

namespace MeasureTheory

/-- For an s-finite measure `ρ` on `α × Ω` with `Ω` standard Borel, `(a, b) ↦ f a` is
almost everywhere strongly measurable for `ρ` exactly when `f` is for the first marginal of `ρ`. -/
theorem aestronglyMeasurable_comp_fst_iff {α Ω E : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [TopologicalSpace E]
    {ρ : Measure (α × Ω)} [SFinite ρ] {f : α → E} :
    AEStronglyMeasurable (fun p ↦ f p.1) ρ ↔ AEStronglyMeasurable f ρ.fst := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_measurable measurable_fst⟩
  cases isEmpty_or_nonempty Ω
  · simp [ρ.eq_zero_of_isEmpty]
  obtain ⟨ν, _, hρν, hνρ⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  refine AEStronglyMeasurable.mono_ac (hρν.map measurable_fst) ?_
  replace hf := hf.mono_ac hνρ
  obtain ⟨g, hg, hmap⟩ := TauCeti.Probability.exists_measurable_map_prod_volume_eq ν
  rw [← hmap] at hf
  exact AEStronglyMeasurable.of_comp_fst (ν := (volume : Measure I))
    (hf.comp_measurable (measurable_fst.prodMk hg)) (NeZero.ne _)

/-- For an s-finite joint law with standard Borel outer coordinates, any a.e. strongly measurable
function of the middle coordinate has a strongly measurable version on that coordinate. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_ae_eq_snd_fst
    {A X B E : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B] [TopologicalSpace E]
    {Q : Measure (A × X × B)} [SFinite Q]
    {f : X → E} (hf : AEStronglyMeasurable (fun w : A × X × B ↦ f w.2.1) Q) :
    ∃ g : X → E, StronglyMeasurable g ∧ ∀ᵐ w ∂Q, f w.2.1 = g w.2.1 := by
  -- the equivalence that moves `X` to the front
  let e : A × X × B ≃ᵐ X × A × B :=
    (MeasurableEquiv.prodAssoc.symm.trans (.prodCongr .prodComm (.refl B))).trans .prodAssoc
  have h := aestronglyMeasurable_comp_fst_iff.1
    ((e.measurableEmbedding.aestronglyMeasurable_map_iff (g := fun p ↦ f p.1)).2 hf)
  have hfg : ∀ᵐ w ∂Q, f w.2.1 = h.mk f w.2.1 :=
    ae_of_ae_map e.measurable.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h.ae_eq_mk)
  exact ⟨h.mk f, h.stronglyMeasurable_mk, hfg⟩

end MeasureTheory
