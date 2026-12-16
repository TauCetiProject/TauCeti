/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Ratios of fiber masses

The integral of the ratio with respect to the observed measure is at
most the total comparison mass. The sampling measure can be any measure
with the same label law as the observed measure. When the comparison
measure is finite, only countably many labels contribute.

For finite measures of equal total mass, the label laws agree if the
fiber masses agree and are positive at almost every observed point.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {a : X → Y}

/-- The integral of the fiber mass ratio with respect to the observed measure
`μ` is at most the total comparison mass. One may also integrate with respect
to any `ρ` that gives the label the same law as `μ`. -/
theorem lintegral_measure_fiber_div_le (μ ν : Measure X) (ha : Measurable a)
    {ρ : Measure X} (he : ρ.map a = μ.map a) :
    ∫⁻ x, ν (a ⁻¹' {a x}) / μ (a ⁻¹' {a x}) ∂ρ ≤ ν univ := by
  by_cases htop : ν univ = ∞
  · exact htop ▸ le_top
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr htop⟩
  let f (y : Y) := ν.map a {y} / μ.map a {y}
  let s := (ν.map a).positiveSingletons
  have hs : s.Countable := (ν.map a).countable_positiveSingletons
  have hsub : Function.support f ⊆ s := by
    intro y hy
    exact (Measure.mem_positiveSingletons_iff _ _).mpr fun h ↦ hy (by simp [f, h])
  have hm : Measurable f :=
    measurable_zero.measurable_of_countable_ne (hs.mono fun _ hy ↦ hsub (Ne.symm hy))
  calc
    _ = ∫⁻ y, f y ∂μ.map a := by
      rw [← he, lintegral_map hm ha]
      simp only [f, Measure.map_apply ha (measurableSet_singleton _)]
    _ ≤ ∫⁻ _y in s, 1 ∂ν.map a := by
      rw [← setLIntegral_eq_of_support_subset hsub, lintegral_countable _ hs,
        lintegral_countable _ hs]
      refine tsum_le_tsum fun y ↦ ?_
      rw [one_mul, mul_comm]
      exact ENNReal.mul_div_le
    _ ≤ ν univ := by
      rw [setLIntegral_one]
      exact (measure_mono (subset_univ _)).trans_eq
        (by rw [Measure.map_apply ha MeasurableSet.univ, preimage_univ])

/-- Two finite measures of equal total mass have equal label laws if their
fiber masses agree and are positive at almost every point observed under `μ`. -/
theorem Measure.map_eq_of_measure_fiber_eq {μ ν : Measure X} [IsFiniteMeasure ν]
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
      · have hsub : a ⁻¹' {a x} ⊆ t :=
          preimage_mono (singleton_subset_iff.mpr (mem_preimage.mp hxt))
        rw [indicator_of_mem hxt, Measure.restrict_apply (ha (measurableSet_singleton (a x))),
          inter_eq_left.mpr hsub, hex, ENNReal.div_self hx (measure_ne_top _ _)]
        exact le_rfl
      rw [indicator_of_notMem hxt]
      exact bot_le
    _ ≤ ν.restrict t univ := lintegral_measure_fiber_div_le μ (ν.restrict t) ha rfl
    _ = ν (a ⁻¹' s) := Measure.restrict_apply_univ _

end MeasureTheory
