/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import TauCeti.MeasureTheory.Measure.MeasurePreserving.Partition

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
    have hxi : iα x = i := mem_singleton_iff.mp hx
    -- Name the underlying maps to avoid rewriting the indices of the dependent isomorphisms.
    let F (i : ι) := (e i).toFun
    let G (i : ι) := (e i).invFun
    change G (iβ (F (iα x) x)) (F (iα x) x) = id x
    have hfx' : iβ (F i x) = i := mem_singleton_iff.mp hfx
    rw [hxi, hfx']
    exact hleft
  exact (Measure.ae_sum_iff.2 hsum).filter_mono
    (le_of_eq (congrArg ae (μ.sum_restrict_preimage_singleton hi).symm))


private theorem ae_rightInverse_indexed (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    (fun x ↦ (e (iα x)).toFun x) ∘ (fun y ↦ (e (iβ y)).invFun y) =ᵐ[ν] id :=
  (ae_leftInverse_indexed hj hi fun i ↦ (e i).symm).mono fun y hy ↦ by
    -- Rewrite the forward evaluation explicitly since it also determines the inverse map's index.
    change (e (iα ((e (iβ y)).symm.toFun y))).symm.invFun
      ((e (iβ y)).symm.toFun y) = id y at hy
    rw [congrFun (symm_toFun (e (iβ y))) y, symm_invFun] at hy
    exact hy

/-- Mod-zero isomorphisms on the cells of two countable measurable partitions can be glued. -/
def ofPartitions (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    Mod0MeasureIso α β μ ν :=
  ofMeasurePreserving
    (MeasurePreserving.of_countable_fibres hi hj fun i ↦ (e i).measurePreserving)
    (MeasurePreserving.of_countable_fibres hj hi fun i ↦ (e i).measurePreserving_invFun)
    (ae_leftInverse_indexed hi hj e)
    (ae_rightInverse_indexed hi hj e)

/-- The forward map is the forward map of the isomorphism indexed by the point. -/
@[simp] theorem ofPartitions_toFun (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    (ofPartitions hi hj e).toFun = fun x ↦ (e (iα x)).toFun x := by
  simp only [ofPartitions, ofMeasurePreserving_toFun]

/-- The inverse map is the inverse map of the isomorphism indexed by the point. -/
@[simp] theorem ofPartitions_invFun (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    (ofPartitions hi hj e).invFun = fun x ↦ (e (iβ x)).invFun x := by
  simp only [ofPartitions, ofMeasurePreserving_invFun]

/-- The forward map agrees almost everywhere with the chosen isomorphism on a cell. -/
theorem ofPartitions_toFun_ae_eq (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) (i : ι) :
    (ofPartitions hi hj e).toFun =ᵐ[μ.restrict (iα ⁻¹' {i})] (e i).toFun := by
  filter_upwards [ae_restrict_mem (hi (measurableSet_singleton i))] with x hx
  have hxi : iα x = i := mem_singleton_iff.mp hx
  subst i
  simp only [ofPartitions_toFun]

/-- The inverse map agrees almost everywhere with the chosen isomorphism on a cell. -/
theorem ofPartitions_invFun_ae_eq (hi : Measurable iα) (hj : Measurable iβ)
    (e : ∀ i, Mod0MeasureIso α β (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) (i : ι) :
    (ofPartitions hi hj e).invFun =ᵐ[ν.restrict (iβ ⁻¹' {i})] (e i).invFun := by
  filter_upwards [ae_restrict_mem (hj (measurableSet_singleton i))] with y hy
  have hyi : iβ y = i := mem_singleton_iff.mp hy
  subst i
  simp only [ofPartitions_invFun]

end TauCeti.Mod0MeasureIso
