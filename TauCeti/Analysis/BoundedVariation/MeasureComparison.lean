/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Order.Monotone.Sublevel
import TauCeti.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Comparison of bounded-variation integrals on a real interval

Initial-interval mass bounds give an integral bound for measures of equal mass on the interval.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section

variable {a b : ℝ} {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

private noncomputable def levelMass (a b : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (μ.restrict (Icc a b)).real {x | t < f x - f a}

private theorem levelMass_def (a b : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    levelMass a b μ f t = (μ.restrict (Icc a b)).real {x | t < f x - f a} := rfl

private theorem integrableOn_levelMass (a b : ℝ) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (f : ℝ → ℝ) :
    IntegrableOn (levelMass a b μ f) (Ioc 0 (f b - f a)) := by
  let : IsFiniteMeasure (μ.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have ha : Antitone (levelMass a b μ f) :=
    fun _ _ hab ↦ measureReal_mono (fun _ hx ↦ lt_of_le_of_lt hab hx)
  exact ((ha.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem layer (hab : a ≤ b) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (hf : MonotoneOn f (Icc a b)) :
    (∫ x in Icc a b, f x ∂μ) - μ.real (Icc a b) * f a =
      ∫ t in Ioc 0 (f b - f a), levelMass a b μ f t := by
  have hi : IntegrableOn f (Icc a b) μ := hf.integrableOn_isCompact isCompact_Icc
  have hc : IntegrableOn (fun _ ↦ f a) (Icc a b) μ :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hp : 0 ≤ᵐ[μ.restrict (Icc a b)] (fun x ↦ f x - f a) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr (hf (left_mem_Icc.mpr hab) hx hx.1)
  have he := (hi.sub hc).integral_eq_integral_meas_lt hp
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi hc, setIntegral_const, smul_eq_mul] at he
  rw [he]
  simp only [← levelMass_def a b μ f]
  rw [← Set.Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  by_cases ht : t ≤ f b - f a
  · exact (indicator_of_mem ht _).symm
  rw [indicator_of_notMem (show t ∉ Iic (f b - f a) from ht)]
  have heq : {x | t < f x - f a} =ᵐ[μ.restrict (Icc a b)] (∅ : Set ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact iff_of_false (fun h ↦ ht (le_trans (le_of_lt h)
      (sub_le_sub_right (hf hx (right_mem_Icc.mpr hab) hx.2) _))) (notMem_empty _)
  rw [levelMass, measureReal_congr heq, measureReal_empty]

end

section

variable {a b : ℝ} {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

private theorem levelMass_eq (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) (t : ℝ)
    (hs : MeasurableSet (Icc a b ∩ {x | f x ≤ t + f a})) :
    levelMass a b μ f t = μ.real (Icc a b) - μ.real (Icc a b ∩ {x | f x ≤ t + f a}) := by
  have he : {x | t < f x - f a} ∩ Icc a b =
      Icc a b \ (Icc a b ∩ {x | f x ≤ t + f a}) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, lt_sub_iff_add_lt]
    grind
  rw [levelMass, measureReal_restrict_apply' measurableSet_Icc, he]
  exact measureReal_sdiff inter_subset_left hs isCompact_Icc.measure_ne_top

private theorem mono_bound (hab : a ≤ b) (hf : MonotoneOn f (Icc a b))
    (hm : μ.real (Icc a b) = ν.real (Icc a b))
    (ho : ∀ c ∈ Icc a b, |μ.real (Ico a c) - ν.real (Ico a c)| ≤ D)
    (hc : ∀ c ∈ Icc a b, |μ.real (Icc a c) - ν.real (Icc a c)| ≤ D) :
    |(∫ x in Icc a b, f x ∂μ) - ∫ x in Icc a b, f x ∂ν| ≤
      D * (f b - f a) := by
  have he := layer hab μ hf
  rw [hm] at he
  rw [← sub_sub_sub_cancel_right _ _ (ν.real (Icc a b) * f a), he, layer hab ν hf,
    ← integral_sub (integrableOn_levelMass a b μ f) (integrableOn_levelMass a b ν f),
    ← Real.norm_eq_abs]
  have hl := sub_nonneg.mpr (hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    hab)
  suffices hh : ∀ t : ℝ, ‖levelMass a b μ f t - levelMass a b ν f t‖ ≤ D by
    simpa [Real.volume_real_Ioc_of_le hl] using
      (norm_setIntegral_le_of_norm_le_const (f := fun t ↦ levelMass a b μ f t - levelMass a b ν f t)
        (measure_Ioc_lt_top (μ := volume) (a := 0) (b := f b - f a)) (fun t _ ↦ hh t))
  intro t
  obtain ⟨c, hcMem, h⟩ := monotoneOn_sublevel_eq_Ico_or_Icc hab hf (t + f a)
  have hs : MeasurableSet (Icc a b ∩ {x | f x ≤ t + f a}) := by
    rcases h with h | h
    · rw [h]; exact measurableSet_Ico
    · rw [h]; exact measurableSet_Icc
  rw [Real.norm_eq_abs, levelMass_eq μ f t hs, levelMass_eq ν f t hs, hm,
    sub_sub_sub_cancel_left, abs_sub_comm]
  rcases h with h | h
  · rw [h]; exact ho c hcMem
  · rw [h]; exact hc c hcMem

end

section

/-- The two increasing parts of a bounded-variation function have combined endpoint increment
equal to its total variation, including any jumps at the endpoints. -/
theorem exists_monotoneOn_sub_of_boundedVariationOn {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc a b)) :
    ∃ g h : ℝ → ℝ, MonotoneOn g (Set.Icc a b) ∧ MonotoneOn h (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, f x = g x - h x) ∧
      (g b - g a) + (h b - h a) = (eVariationOn f (Set.Icc a b)).toReal := by
  obtain ⟨g, h, hg, hh, he, hv⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  refine ⟨g, h, hg, hh, fun x _ ↦ congrFun he x, ?_⟩
  simpa [variationOnFromTo.eq_of_le f (Icc a b) hab] using
    hv a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩

end

section

variable {a b : ℝ} {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

/-- If two measures have equal mass on `[a,b]` and differ by at most `D` on each half-open
initial interval `[a,c)`, their integrals over `[a,b]` differ by at most `D` times the
variation of the integrand on that interval. -/
theorem abs_setIntegral_sub_le_mul_variation_of_cuts (hab : a ≤ b)
    (hf : BoundedVariationOn f (Icc a b))
    (hm : μ.real (Icc a b) = ν.real (Icc a b))
    (ho : ∀ c ∈ Icc a b, |μ.real (Ico a c) - ν.real (Ico a c)| ≤ D) :
    |(∫ x in Icc a b, f x ∂μ) - ∫ x in Icc a b, f x ∂ν| ≤
      D * (eVariationOn f (Icc a b)).toReal := by
  have hc := closed_cuts_of_open hab hm ho
  obtain ⟨g, h, hg, hh, he, hv⟩ := exists_monotoneOn_sub_of_boundedVariationOn hab hf
  have heq (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] :
      (∫ x in Icc a b, f x ∂ρ) =
      (∫ x in Icc a b, g x ∂ρ) - ∫ x in Icc a b, h x ∂ρ := by
    rw [← integral_sub (hg.integrableOn_isCompact isCompact_Icc)
      (hh.integrableOn_isCompact isCompact_Icc)]
    exact setIntegral_congr_fun measurableSet_Icc he
  rw [heq μ, heq ν, ← hv, mul_add, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (mono_bound hab hg hm ho hc) (mono_bound hab hh hm ho hc))

end

end TauCeti
