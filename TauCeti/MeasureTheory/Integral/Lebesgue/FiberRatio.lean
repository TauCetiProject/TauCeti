/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ratios of atom weights on a measurable space

The ratio of the comparison mass to the observed mass has mean at most
the total comparison mass. A diagonal integral proves this without an
enumeration of the atoms. It also handles zero denominators. A second
application to restricted measures identifies the full distribution of
the observed label in the equality case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} {a : X → Y}

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

/-- The mean ratio is at most the comparison mass. A point of zero measured
mass and positive comparison mass contributes infinity to the ratio. -/
theorem lintegral_atom_ratio_le (μ ν : Measure X) [SFinite μ] [SFinite ν]
    (ha : Measurable a) :
    ∫⁻ x, ν (a ⁻¹' {a x}) / μ (a ⁻¹' {a x}) ∂μ ≤ ν univ := by
  let F : X → X → ℝ≥0∞ := fun x y ↦ (a ⁻¹' {a x}).indicator 1 y * (μ (a ⁻¹' {a x}))⁻¹
  have hF : Measurable (Function.uncurry F) := by
    have hm := measurableSet_eq_fun (ha.comp (measurable_snd (α := X)))
      (ha.comp measurable_fst)
    have hp : Measurable (fun x ↦ μ (a ⁻¹' {a x})) :=
      (Kernel.const X μ).measurable_kernel_prodMk_left hm
    exact (measurable_one.indicator hm).mul (hp.comp measurable_fst).inv
  have hsymm (x y : X) : F x y = F y x := by
    by_cases h : a y = a x
    · simp [F, h]
    · simp [F, h, Ne.symm h]
  have hratio (ν : Measure X) (x : X) :
      (∫⁻ y, F x y ∂ν) = ν (a ⁻¹' {a x}) / μ (a ⁻¹' {a x}) := by
    unfold F
    rw [lintegral_mul_const _ (measurable_one.indicator (ha (measurableSet_singleton (a x)))),
      lintegral_indicator_one (ha (measurableSet_singleton (a x))), div_eq_mul_inv]
  simp_rw [← hratio]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc
    _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂ν := by
      apply lintegral_mono
      intro y
      simp_rw [hsymm _ y, hratio]
      exact ENNReal.div_self_le_one
    _ = ν univ := by rw [lintegral_const, one_mul]

/-- If the observed atoms have positive comparison mass and the masses
agree almost everywhere, the two label laws coincide on every measurable set. -/
theorem map_eq_of_atom_eq {μ ν : Measure X} [IsFiniteMeasure ν]
    (hvol : μ univ = ν univ)
    (ha : Measurable a) (hne : ∀ᵐ x ∂μ, ν (a ⁻¹' {a x}) ≠ 0)
    (he : ∀ᵐ x ∂μ, μ (a ⁻¹' {a x}) = ν (a ⁻¹' {a x})) : μ.map a = ν.map a := by
  have : IsFiniteMeasure μ := ⟨by rw [hvol]; exact measure_lt_top ν univ⟩
  apply Measure.eq_of_le_of_measure_univ_eq _ (by
    rw [Measure.map_apply ha MeasurableSet.univ, Measure.map_apply ha MeasurableSet.univ,
      preimage_univ, hvol])
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply ha hs, Measure.map_apply ha hs]
  let t := a ⁻¹' s
  have ht : MeasurableSet t := ha hs
  calc
    _ = ∫⁻ x, t.indicator 1 x ∂μ := (lintegral_indicator_one ht).symm
    _ ≤ ∫⁻ x, (ν.restrict t) (a ⁻¹' {a x}) / μ (a ⁻¹' {a x}) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hne, he] with x hx hex
      by_cases hxt : x ∈ t
      · have hsub : a ⁻¹' {a x} ⊆ t := fun y hy ↦ Set.mem_preimage.mpr
          (by rw [show a y = a x from hy]; exact hxt)
        rw [indicator_of_mem hxt, Measure.restrict_apply (ha (measurableSet_singleton (a x))),
          inter_eq_left.mpr hsub, hex, ENNReal.div_self hx (measure_ne_top _ _)]
        exact le_rfl
      rw [indicator_of_notMem hxt]
      exact bot_le
    _ ≤ ν.restrict t univ := lintegral_atom_ratio_le μ (ν.restrict t) ha
    _ = ν (a ⁻¹' s) := Measure.restrict_apply_univ _

end MeasureTheory
