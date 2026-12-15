/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.FiberRatio
import TauCeti.Probability.Kernel.Sub

/-!
# Recovering a measure from restrictions to atoms

Suppose two measures have the same label distribution and almost every
observed atom has positive mass. Averaging the normalized restrictions
of one measure over points sampled from the other recovers the first
measure. The proof uses the atom ratio estimate on a set and its complement.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
  {ρ ν : Measure X} [IsFiniteMeasure ν]
  {a : X → Y} {s : Set X}

private theorem lintegral_ratio_le_of_map_eq (ha : Measurable a)
    (he : ρ.map a = ν.map a) (γ : Measure X) [IsFiniteMeasure γ] :
    ∫⁻ x, γ (a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) ∂ρ ≤ γ univ := by
  let f := fun y : Y ↦ (γ.map a) {y} / (ν.map a) {y}
  have hm (δ : Measure X) [IsFiniteMeasure δ] : Measurable (fun y ↦ (δ.map a) {y}) :=
    (Kernel.const Y (δ.map a)).measurable_apply_singleton measurable_id
  have hf : Measurable f := (hm γ).div (hm ν)
  have h (x : X) : f (a x) = γ (a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) := by
    unfold f
    rw [Measure.map_apply ha (measurableSet_singleton _),
      Measure.map_apply ha (measurableSet_singleton _)]
  simp_rw [← h]
  rw [← lintegral_map hf ha, he, lintegral_map hf ha]
  simp_rw [h]
  exact lintegral_atom_ratio_le ν γ ha

/-- A finite measure can be recovered by sampling a label under any measure
with the same label law, then using its own normalized restriction. -/
theorem lintegral_normalized_restrict_of_map_eq (ha : Measurable a)
    (he : ρ.map a = ν.map a) (hne : ∀ᵐ x ∂ρ, ν (a ⁻¹' {a x}) ≠ 0) (hs : MeasurableSet s) :
    ∫⁻ x, ν (s ∩ a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) ∂ρ = ν s := by
  have hle (t : Set X) (ht : MeasurableSet t) :
      ∫⁻ x, ν (t ∩ a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) ∂ρ ≤ ν t := by
    have h := lintegral_ratio_le_of_map_eq ha he (ν.restrict t)
    rw [Measure.restrict_apply_univ] at h
    simpa only [Measure.restrict_apply' ht, inter_comm] using h
  have hmass := congrArg (fun σ : Measure Y ↦ σ univ) he
  simp only [Measure.map_apply ha MeasurableSet.univ, preimage_univ] at hmass
  refine le_antisymm (hle s hs) ?_
  apply ENNReal.le_of_add_le_add_right (measure_ne_top ν sᶜ)
  calc
    _ = ∫⁻ _x, (1 : ℝ≥0∞) ∂ρ := by
      rw [measure_add_measure_compl hs, lintegral_const, one_mul, hmass]
    _ = ∫⁻ x, ν (s ∩ a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) +
        ν (sᶜ ∩ a ⁻¹' {a x}) / ν (a ⁻¹' {a x}) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hne] with x hx
      rw [← ENNReal.add_div, inter_comm s, inter_comm sᶜ, ← Set.sdiff_eq,
        measure_inter_add_sdiff _ hs, ENNReal.div_self hx (measure_ne_top _ _)]
    _ ≤ _ := by
      have hm (γ : Measure X) [IsFiniteMeasure γ] : Measurable (fun x ↦ γ (a ⁻¹' {a x})) :=
        (Kernel.const X γ).measurable_kernel_prodMk_left
          (measurableSet_eq_fun (ha.comp measurable_snd) (ha.comp measurable_fst))
      have hs' : Measurable (fun x ↦ ν (s ∩ a ⁻¹' {a x})) := by
        simpa only [Measure.restrict_apply' hs, inter_comm] using hm (ν.restrict s)
      have hdiv : Measurable (fun x ↦ ν (s ∩ a ⁻¹' {a x}) / ν (a ⁻¹' {a x})) := hs'.div (hm ν)
      rw [lintegral_add_left hdiv]
      exact add_le_add le_rfl (hle sᶜ hs.compl)

end MeasureTheory
