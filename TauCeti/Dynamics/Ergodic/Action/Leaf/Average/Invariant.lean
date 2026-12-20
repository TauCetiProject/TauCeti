/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average.Basic

/-!
# Conditional Haar measures from group invariance

For a group-invariant probability, exchange the base point `x` and its
translate `v • x`. Right invariance gives the same normalizing volume at
both points of the atom. Invariance under inversion exchanges `v` and `v⁻¹`.
Thus the normalized leaf average preserves the probability.
-/

public section

open MeasureTheory Set MulAction
open scoped ENNReal

namespace TauCeti

variable {V X Y : Type*} [Group V] [MeasurableSpace V] [MeasurableMul V] [MeasurableInv V]
  [MeasurableSpace X] [MulAction V X] [MeasurableSMul₂ V X]
  [MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure V X μ]
  (m : Measure V) [SFinite m] [m.IsMulRightInvariant] [m.IsInvInvariant]

/-- Averaging over the atoms of normalized leaf volume preserves every
invariant probability when the volume is positive and finite almost surely. -/
theorem _root_.MeasureTheory.Measure.leafAverage_eq_of_invariant (ha : Measurable a)
    (h0 : ∀ᵐ x ∂μ, leafVolume m a x ≠ 0) (hfin : ∀ᵐ x ∂μ, leafVolume m a x ≠ ∞) :
    Measure.leafAverage μ m a = μ := by
  ext s hs
  let F : X → V → ℝ≥0∞ := fun x ↦
    {v : V | v • x ∈ s ∧ a (v • x) = a x}.indicator (fun _ ↦ (leafVolume m a x)⁻¹)
  let H : X → V → ℝ≥0∞ := fun x ↦
    {v : V | x ∈ s ∧ a (v • x) = a x}.indicator (fun _ ↦ (leafVolume m a x)⁻¹)
  have hm : Measurable (fun p : X × V ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hd := measurableSet_eq_fun (ha.comp hm) (ha.comp measurable_fst)
  have hv : Measurable (fun p : X × V ↦ (leafVolume m a p.1)⁻¹) :=
    (measurable_leafVolume m ha).inv.comp measurable_fst
  have hF : Measurable (Function.uncurry F) := hv.indicator ((hm hs).inter hd)
  have hH : Measurable (Function.uncurry H) := hv.indicator ((measurable_fst hs).inter hd)
  have hsymm (x : X) (v : V) : F x v = H (v • x) v⁻¹ := by
    by_cases h : a (v • x) = a x
    · have he := leafVolume_eq_of_mem m (a := a) (x := x) (y := v • x) h ⟨v, rfl⟩
      by_cases hvs : v • x ∈ s <;> simp [F, H, h, he, hvs]
    · simp [F, H, h, Ne.symm h]
  have hi (v : V) : ∫⁻ x, F x v ∂μ = ∫⁻ x, H x v⁻¹ ∂μ := by
    simp_rw [hsymm]
    have hc : Measurable (fun y ↦ H y v⁻¹) :=
      hH.comp (measurable_id.prodMk measurable_const)
    exact (measurePreserving_smul v μ).lintegral_comp hc
  have h₁ (x : X) : normalizedLeaf m a x s = ∫⁻ v, F x v ∂m := by
    have hw : Measurable (fun v : V ↦ v • x) := measurable_id.smul_const x
    have he : MeasurableSet {v : V | v • x ∈ s ∧ a (v • x) = a x} :=
      (hw hs).inter (measurableSet_eq_fun (ha.comp hw) measurable_const)
    rw [normalizedLeaf_apply m a x hs, div_eq_mul_inv, mul_comm]
    exact (lintegral_indicator_const he _).symm
  have h₂ : ∀ᵐ x ∂μ, (∫⁻ v, H x v ∂m) = s.indicator 1 x := by
    filter_upwards [h0, hfin] with x hx hf
    by_cases hxs : x ∈ s
    · have he : {v : V | x ∈ s ∧ a (v • x) = a x} = leafSet V a x := by
        ext v
        simp [hxs]
      unfold H
      rw [he, lintegral_indicator_const (measurableSet_leafSet ha x), indicator_of_mem hxs]
      rw [← leafVolume_def]
      exact ENNReal.inv_mul_cancel hx hf
    · simp [H, hxs]
  have hh : Measurable (fun v ↦ ∫⁻ x, H x v ∂μ) :=
    Measurable.lintegral_prod_right (hH.comp measurable_swap)
  rw [Measure.leafAverage_def, Measure.bind_apply hs (measurable_normalizedLeaf m ha).aemeasurable]
  simp_rw [h₁]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp_rw [hi]
  rw [(Measure.measurePreserving_inv m).lintegral_comp hh,
    ← lintegral_lintegral_swap hH.aemeasurable, lintegral_congr_ae h₂, lintegral_indicator_one hs]

end TauCeti
