/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

/-!
# Gluing mod-zero measure isomorphisms

A measurable index map specifies a countable partition of each space. Given a measure
isomorphism modulo null sets between corresponding restricted measures, the maps glue
to a mod-zero isomorphism of the original measures.

## Main declaration

* `TauCeti.Mod0MeasureIso.ofPartitions`: gluing along countable partitions.
-/

public noncomputable section

open Filter MeasureTheory Set

namespace TauCeti.Mod0MeasureIso

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {μ : Measure α} {ν : Measure β} {iα : α → ι} {iβ : β → ι}

private theorem sum_restrict_index (μ : Measure α) (hi : Measurable iα) :
    Measure.sum (fun i ↦ μ.restrict (iα ⁻¹' {i})) = μ := by
  have hu : (⋃ i : ι, iα ⁻¹' {i}) = univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨iα x, rfl⟩
  rw [← Measure.restrict_iUnion, hu, Measure.restrict_univ]
  · intro i j hij
    exact (disjoint_singleton.2 hij).preimage iα
  · exact fun i ↦ hi (measurableSet_singleton i)

private theorem measurable_indexed (hi : Measurable iα) {f : ι → α → β}
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x ↦ f (iα x) x) := by
  intro s hs
  have he : (fun x ↦ f (iα x) x) ⁻¹' s = ⋃ i, (iα ⁻¹' {i}) ∩ (f i ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨iα x, rfl, hx⟩, fun ⟨i, hi, hx⟩ ↦ hi.symm ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ (hi (measurableSet_singleton i)).inter (hf i hs)

private theorem measurePreserving_indexed (hi : Measurable iα) (hj : Measurable iβ)
    {f : ι → α → β} (hf : ∀ i, MeasurePreserving (f i) (μ.restrict (iα ⁻¹' {i}))
      (ν.restrict (iβ ⁻¹' {i}))) : MeasurePreserving (fun x ↦ f (iα x) x) μ ν := by
  have hm := measurable_indexed hi (fun i ↦ (hf i).measurable)
  refine ⟨hm, ?_⟩
  rw [← sum_restrict_index μ hi, Measure.map_sum hm.aemeasurable, ← sum_restrict_index ν hj]
  congr 1
  funext i
  exact ((hf i).congr hm ((ae_restrict_mem (hi (measurableSet_singleton i))).mono fun x hx ↦ by
    have hxi : iα x = i := hx
    simp only [hxi])).map_eq

private theorem ae_leftInverse_indexed (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    (fun x ↦ (e (iβ ((e (iα x)).toFun x))).invFun ((e (iα x)).toFun x)) =ᵐ[μ] id := by
  have hsum : ∀ i, ∀ᵐ x ∂(μ.restrict (iα ⁻¹' {i})),
      (e (iβ ((e (iα x)).toFun x))).invFun ((e (iα x)).toFun x) = id x := by
    intro i
    have hj' : ∀ᵐ x ∂(μ.restrict (iα ⁻¹' {i})), iβ ((e i).toFun x) = i :=
      (e i).measurePreserving.quasiMeasurePreserving.ae
        (ae_restrict_mem (hj (measurableSet_singleton i)))
    filter_upwards [ae_restrict_mem (hi (measurableSet_singleton i)), hj', (e i).left_inv_ae]
      with x hx hfx hleft
    have hxi : iα x = i := hx
    let F (i : ι) := (e i).toFun
    let G (i : ι) := (e i).invFun
    change G (iβ (F (iα x) x)) (F (iα x) x) = id x
    have hfx' : iβ (F i x) = i := hfx
    rw [hxi, hfx']
    exact hleft
  exact (Measure.ae_sum_iff.2 hsum).filter_mono
    (le_of_eq (congrArg ae (sum_restrict_index μ hi).symm))


/-- Mod-zero isomorphisms on the cells of two countable measurable partitions can be glued. -/
def ofPartitions (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    Mod0MeasureIso α β μ ν :=
  ofMeasurePreserving
    (measurePreserving_indexed hi hj fun i ↦ (e i).measurePreserving)
    (measurePreserving_indexed hj hi fun i ↦ (e i).measurePreserving_invFun)
    (ae_leftInverse_indexed hi hj e)
    (by
      have h := ae_leftInverse_indexed hj hi (fun i ↦ (e i).symm)
      refine h.mono fun x hx ↦ ?_
      change (e (iα ((e (iβ x)).symm.toFun x))).symm.invFun
        ((e (iβ x)).symm.toFun x) = id x at hx
      have hs : (e (iβ x)).symm.toFun x = (e (iβ x)).invFun x :=
        congrFun (symm_toFun (e (iβ x))) x
      rw [hs, symm_invFun] at hx
      exact hx)

end TauCeti.Mod0MeasureIso
