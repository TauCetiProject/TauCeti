/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.NumberTheory.Discrepancy.Star
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Koksma's inequality for finite real samples

The integration error of a nonempty finite sample in the closed unit interval is bounded by the
product of the sample's star discrepancy and the variation of the integrand.

For an increasing integrand, layer-cake integration reduces the comparison of two
measures to their masses on initial intervals. A jump can give either an open or a
closed cut. The Jordan decomposition of a function of bounded variation preserves the
sum of the two increments. Closed cuts follow by taking strict cuts from the right
and using equal mass at the endpoint. Thus the bound uses actual values at sampled discontinuities.

The general comparison is `abs_setIntegral_sub_le_mul_variation_of_cuts`. Its signed
version is `bv_empirical_integral_bound`. For arbitrary real samples,
`abs_card_filter_le_div_sub_le_starDiscrepancy` in `Star` controls closed cuts.

## References

* O. Strauch and Š. Porubský, *Distribution of Sequences*, Theorem 1.9.0.3.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

section

/-- Every sublevel set of a monotone function on the closed unit interval is an
initial interval. Its supremum may be included even when the function has a jump. -/
private theorem lower_cut {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) (t : ℝ) :
    ∃ a ∈ Icc (0 : ℝ) 1, (Icc (0 : ℝ) 1 ∩ {x | f x ≤ t} = Ico 0 a ∨
      Icc (0 : ℝ) 1 ∩ {x | f x ≤ t} = Icc 0 a) := by
  let S := Icc (0 : ℝ) 1 ∩ {x | f x ≤ t}
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl (h.trans (by simp))⟩
  have upper : ∀ x ∈ S, x ≤ 1 := fun _ hx ↦ hx.1.2
  have bounded : BddAbove S := ⟨1, upper⟩
  have right : sSup S ≤ 1 := csSup_le h upper
  have left : 0 ≤ sSup S := h.choose_spec.1.1.trans (le_csSup bounded h.choose_spec)
  have below : Ico 0 (sSup S) ⊆ S := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup h hx.2
    have hI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans right⟩
    exact ⟨hI, (hf hI hy.1 hxy.le).trans hy.2⟩
  refine ⟨sSup S, ⟨left, right⟩, ?_⟩
  by_cases ha : sSup S ∈ S
  · refine Or.inr (Subset.antisymm (fun x hx ↦ ⟨hx.1.1, le_csSup bounded hx⟩) ?_)
    intro x hx
    rcases hx.2.lt_or_eq with hlt | rfl
    · exact below ⟨hx.1, hlt⟩
    exact ha
  · exact Or.inl (Subset.antisymm (fun x hx ↦ ⟨hx.1.1, lt_of_le_of_ne (le_csSup bounded hx)
      (fun he ↦ ha (he ▸ hx))⟩) below)

end

section

variable {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

private noncomputable def levelMass (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (μ.restrict (Icc 0 1)).real {x | t < f x - f 0}

private theorem levelMass_def (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    levelMass μ f t = (μ.restrict (Icc 0 1)).real {x | t < f x - f 0} := rfl

private theorem integrableOn_levelMass (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) :
    IntegrableOn (levelMass μ f) (Ioc 0 (f 1 - f 0)) := by
  let : IsFiniteMeasure (μ.restrict (Icc 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have ha : Antitone (levelMass μ f) :=
    fun _ _ hab ↦ measureReal_mono (fun _ hx ↦ lt_of_le_of_lt hab hx)
  exact ((ha.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem layer (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (hf : MonotoneOn f (Icc 0 1)) :
    (∫ x in Icc (0 : ℝ) 1, f x ∂μ) - μ.real (Icc 0 1) * f 0 =
      ∫ t in Ioc 0 (f 1 - f 0), levelMass μ f t := by
  have hi : IntegrableOn f (Icc 0 1) μ := hf.integrableOn_isCompact isCompact_Icc
  have hc : IntegrableOn (fun _ ↦ f 0) (Icc (0 : ℝ) 1) μ :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hp : 0 ≤ᵐ[μ.restrict (Icc (0 : ℝ) 1)] (fun x ↦ f x - f 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr (hf (left_mem_Icc.mpr zero_le_one) hx hx.1)
  have he := (hi.sub hc).integral_eq_integral_meas_lt hp
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi hc, setIntegral_const, smul_eq_mul] at he
  rw [he]
  simp only [← levelMass_def μ f]
  rw [← Set.Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  by_cases ht : t ≤ f 1 - f 0
  · exact (indicator_of_mem ht _).symm
  rw [indicator_of_notMem (show t ∉ Iic (f 1 - f 0) from ht)]
  have heq : {x | t < f x - f 0} =ᵐ[μ.restrict (Icc (0 : ℝ) 1)] (∅ : Set ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact iff_of_false (fun h ↦ ht (le_trans (le_of_lt h)
      (sub_le_sub_right (hf hx (right_mem_Icc.mpr zero_le_one) hx.2) _))) (notMem_empty _)
  rw [levelMass, measureReal_congr heq, measureReal_empty]

end

section

variable {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

private theorem levelMass_eq (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) (t : ℝ)
    (hs : MeasurableSet (Icc (0 : ℝ) 1 ∩ {x | f x ≤ t + f 0})) :
    levelMass μ f t = μ.real (Icc 0 1) - μ.real (Icc 0 1 ∩ {x | f x ≤ t + f 0}) := by
  have he : {x | t < f x - f 0} ∩ Icc (0 : ℝ) 1 =
      Icc (0 : ℝ) 1 \ (Icc 0 1 ∩ {x | f x ≤ t + f 0}) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, lt_sub_iff_add_lt]
    grind
  rw [levelMass, measureReal_restrict_apply' measurableSet_Icc, he]
  exact measureReal_sdiff inter_subset_left hs isCompact_Icc.measure_ne_top

private theorem mono_bound (hf : MonotoneOn f (Icc 0 1))
    (hm : μ.real (Icc 0 1) = ν.real (Icc 0 1))
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |μ.real (Ico 0 a) - ν.real (Ico 0 a)| ≤ D)
    (hc : ∀ a ∈ Icc (0 : ℝ) 1, |μ.real (Icc 0 a) - ν.real (Icc 0 a)| ≤ D) :
    |(∫ x in Icc (0 : ℝ) 1, f x ∂μ) - ∫ x in Icc (0 : ℝ) 1, f x ∂ν| ≤
      D * (f 1 - f 0) := by
  have he := layer μ hf
  rw [hm] at he
  rw [← sub_sub_sub_cancel_right _ _ (ν.real (Icc 0 1) * f 0), he, layer ν hf,
    ← integral_sub (integrableOn_levelMass μ f) (integrableOn_levelMass ν f), ← Real.norm_eq_abs]
  have hl := sub_nonneg.mpr (hf (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one)
  suffices hh : ∀ t : ℝ, ‖levelMass μ f t - levelMass ν f t‖ ≤ D by
    simpa [Real.volume_real_Ioc_of_le hl] using
      (norm_setIntegral_le_of_norm_le_const (f := fun t ↦ levelMass μ f t - levelMass ν f t)
        (measure_Ioc_lt_top (μ := volume) (a := 0) (b := f 1 - f 0)) (fun t _ ↦ hh t))
  intro t
  obtain ⟨a, ha, h⟩ := lower_cut hf (t + f 0)
  have hs : MeasurableSet (Icc (0 : ℝ) 1 ∩ {x | f x ≤ t + f 0}) := by
    rcases h with h | h
    · rw [h]; exact measurableSet_Ico
    · rw [h]; exact measurableSet_Icc
  rw [Real.norm_eq_abs, levelMass_eq μ f t hs, levelMass_eq ν f t hs, hm,
    sub_sub_sub_cancel_left, abs_sub_comm]
  rcases h with h | h
  · rw [h]; exact ho a ha
  · rw [h]; exact hc a ha

end

section

/-- The two increasing parts of a bounded-variation function have combined endpoint increment
equal to its total variation, including any jumps at the endpoints. -/
private theorem split_bv {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ g h : ℝ → ℝ, MonotoneOn g (Set.Icc 0 1) ∧ MonotoneOn h (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x - h x) ∧
      (g 1 - g 0) + (h 1 - h 0) = (eVariationOn f (Set.Icc 0 1)).toReal := by
  obtain ⟨g, h, hg, hh, he, hv⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  refine ⟨g, h, hg, hh, fun x _ ↦ congrFun he x, ?_⟩
  simpa [variationOnFromTo.eq_of_le f (Icc 0 1) zero_le_one] using
    hv 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩

end

section

variable {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

private theorem tendsto_mass_right (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] (a : ℝ) :
    Tendsto (fun u ↦ ρ.real (Ico 0 u)) (𝓝[>] a) (𝓝 (ρ.real (Icc 0 a))) := by
  have he : (⋂ r > a, Ico (0 : ℝ) r) = Icc 0 a := by
    ext x
    simp only [mem_iInter, mem_Ico, mem_Icc]
    constructor
    · intro h
      refine ⟨(h (a+1) (by linarith)).1, le_of_not_gt fun hax ↦ ?_⟩
      exact lt_irrefl _ (h x hax).2
    · exact fun h r hr ↦ ⟨h.1, h.2.trans_lt hr⟩
  have ht := tendsto_measure_biInter_gt (μ := ρ) (s := fun r ↦ Ico (0 : ℝ) r) (a := a)
    (fun _ _ ↦ measurableSet_Ico.nullMeasurableSet)
    (fun _ _ _ hij ↦ Ico_subset_Ico_right hij)
    ⟨a+1, by linarith, measure_ne_top_of_subset Ico_subset_Icc_self isCompact_Icc.measure_ne_top⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal isCompact_Icc.measure_ne_top).comp ht

private theorem closed_cuts_of_open
    (hm : μ.real (Icc 0 1) = ν.real (Icc 0 1))
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |μ.real (Ico 0 a) - ν.real (Ico 0 a)| ≤ D)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    |μ.real (Icc 0 a) - ν.real (Icc 0 a)| ≤ D := by
  rcases ha.2.eq_or_lt with rfl | ha1
  · rw [hm, sub_self, abs_zero]
    exact (abs_nonneg _).trans (ho 1 ha)
  apply le_of_tendsto ((tendsto_mass_right μ a).sub (tendsto_mass_right ν a)).abs
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds ha1).filter_mono nhdsWithin_le_nhds] with u hu hu1
  exact ho u ⟨ha.1.trans (le_of_lt hu), hu1.le⟩

/-- Two measures of equal mass on the unit interval can be compared on functions of bounded
variation by controlling half-open initial intervals. Closed cuts follow by right limits. -/
theorem abs_setIntegral_sub_le_mul_variation_of_cuts (hf : BoundedVariationOn f (Icc 0 1))
    (hm : μ.real (Icc 0 1) = ν.real (Icc 0 1))
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |μ.real (Ico 0 a) - ν.real (Ico 0 a)| ≤ D) :
    |(∫ x in Icc (0 : ℝ) 1, f x ∂μ) - ∫ x in Icc (0 : ℝ) 1, f x ∂ν| ≤
      D * (eVariationOn f (Icc 0 1)).toReal := by
  have hc := closed_cuts_of_open hm ho
  obtain ⟨g, h, hg, hh, he, hv⟩ := split_bv hf
  have heq (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] :
      (∫ x in Icc (0 : ℝ) 1, f x ∂ρ) =
      (∫ x in Icc (0 : ℝ) 1, g x ∂ρ) - ∫ x in Icc (0 : ℝ) 1, h x ∂ρ := by
    rw [← integral_sub (hg.integrableOn_isCompact isCompact_Icc)
      (hh.integrableOn_isCompact isCompact_Icc)]
    exact setIntegral_congr_fun measurableSet_Icc he
  rw [heq μ, heq ν, ← hv, mul_add, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (mono_bound hg hm ho hc) (mono_bound hh hm ho hc))

/-- If a signed measure has mass zero on the unit interval and the absolute value of
its mass on each initial interval `[0,a)` is at most `D`, the integrals of
a function of bounded variation against its two Jordan parts on the unit interval differ
by at most `D` times the variation. This includes the comparison in `koksma` for the
empirical measure minus Lebesgue measure restricted to the unit interval. -/
theorem bv_empirical_integral_bound (σ : SignedMeasure ℝ) (hf : BoundedVariationOn f (Icc 0 1))
    (hm : σ (Icc 0 1) = 0)
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |σ (Ico 0 a)| ≤ D) :
    |(∫ x in Icc (0 : ℝ) 1, f x ∂σ.toJordanDecomposition.posPart) -
      ∫ x in Icc (0 : ℝ) 1, f x ∂σ.toJordanDecomposition.negPart| ≤
      D * (eVariationOn f (Icc 0 1)).toReal := by
  rw [σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Icc, sub_eq_zero] at hm
  refine abs_setIntegral_sub_le_mul_variation_of_cuts hf hm (fun a ha ↦ ?_)
  · rw [← σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Ico]
    exact ho a ha

end

section

open TauCeti.Probability

/-- Koksma's inequality for the average over a nonempty sample in the closed unit interval.
The integrand may jump at the sample points. -/
theorem koksma {n : ℕ} (x : Fin n → ℝ) (hn : n ≠ 0) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc 0 1)) :
    |(∑ i, f (x i)) / n - ∫ t in Icc (0 : ℝ) 1, f t| ≤
      (eVariationOn f (Icc 0 1)).toReal * starDiscrepancy x := by
  have hi := setIntegral_empiricalFiniteMeasure_of_forall_mem measurableSet_Icc hx f
  rw [Fintype.card_fin, smul_eq_mul, ← div_eq_inv_mul] at hi
  rw [← hi, mul_comm]
  refine abs_setIntegral_sub_le_mul_variation_of_cuts hf ?_ ?_
  · rw [empiricalFiniteMeasure_real_eq_card_filter measurableSet_Icc]
    simp [hx, Real.volume_real_Icc_of_le zero_le_one,
      div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  · intro a ha
    rw [empiricalFiniteMeasure_real_eq_card_filter measurableSet_Ico,
      Real.volume_real_Ico_of_le ha.1, sub_zero]
    simpa [mem_Ico, fun i ↦ (hx i).1] using abs_card_filter_div_sub_le_starDiscrepancy x hn ha

end

end TauCeti
