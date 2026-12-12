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
import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Koksma's inequality for finite real samples

The integration error of a finite sample in the closed unit interval is bounded by the
product of the sample's star discrepancy and the variation of the integrand.

For an increasing integrand, layer-cake integration reduces the comparison of two
measures to their masses on initial intervals. A jump can give either an open or a
closed cut. The Jordan decomposition of a function of bounded variation preserves the
sum of the two increments. Closed sample counts follow by taking strict cuts from
the right. Thus the bound uses actual values at sampled discontinuities.

## References

* O. Strauch and Š. Porubský, *Distribution of Sequences*, Theorem 1.9.0.3.
* Tau Ceti roadmap, *Probabilistic and Metric Number Theory*, §2.7.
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
  change (∫ t in Ioi 0, levelMass μ f t) = _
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
  unfold levelMass Measure.real
  rw [Measure.restrict_apply' measurableSet_Icc, he]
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
  simpa [variationOnFromTo] using hv 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩

end

section

variable {f : ℝ → ℝ} {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {D : ℝ}

/-- Two measures of equal mass on the unit interval can be compared on functions of bounded
variation by controlling both open and closed initial intervals. -/
theorem abs_setIntegral_sub_le_mul_variation_of_cuts (hf : BoundedVariationOn f (Icc 0 1))
    (hm : μ.real (Icc 0 1) = ν.real (Icc 0 1))
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |μ.real (Ico 0 a) - ν.real (Ico 0 a)| ≤ D)
    (hc : ∀ a ∈ Icc (0 : ℝ) 1, |μ.real (Icc 0 a) - ν.real (Icc 0 a)| ≤ D) :
    |(∫ x in Icc (0 : ℝ) 1, f x ∂μ) - ∫ x in Icc (0 : ℝ) 1, f x ∂ν| ≤
      D * (eVariationOn f (Icc 0 1)).toReal := by
  obtain ⟨g, h, hg, hh, he, hv⟩ := split_bv hf
  have heq (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] :
      (∫ x in Icc (0 : ℝ) 1, f x ∂ρ) =
      (∫ x in Icc (0 : ℝ) 1, g x ∂ρ) - ∫ x in Icc (0 : ℝ) 1, h x ∂ρ := by
    rw [← integral_sub (hg.integrableOn_isCompact isCompact_Icc)
      (hh.integrableOn_isCompact isCompact_Icc)]
    exact setIntegral_congr_fun measurableSet_Icc he
  rw [heq μ, heq ν, ← hv, mul_add, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (mono_bound hg hm ho hc) (mono_bound hh hm ho hc))

/-- Signed-measure form of the variation bound. Integrating both Jordan parts over the unit
interval avoids any support condition outside it. -/
theorem bv_empirical_integral_bound (σ : SignedMeasure ℝ) (hf : BoundedVariationOn f (Icc 0 1))
    (hm : σ (Icc 0 1) = 0)
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, |σ (Ico 0 a)| ≤ D)
    (hc : ∀ a ∈ Icc (0 : ℝ) 1, |σ (Icc 0 a)| ≤ D) :
    |(∫ x in Icc (0 : ℝ) 1, f x ∂σ.toJordanDecomposition.posPart) -
      ∫ x in Icc (0 : ℝ) 1, f x ∂σ.toJordanDecomposition.negPart| ≤
      D * (eVariationOn f (Icc 0 1)).toReal := by
  rw [σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Icc, sub_eq_zero] at hm
  refine abs_setIntegral_sub_le_mul_variation_of_cuts hf hm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · rw [← σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Ico]
    exact ho a ha
  · rw [← σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Icc]
    exact hc a ha

end

section

/-- Closed cuts obey the same star-discrepancy bound as strict cuts. -/
theorem abs_card_filter_le_div_sub_le_starDiscrepancy {n : ℕ} (x : Fin n → ℝ)
    (hn : n ≠ 0)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |((Finset.univ.filter fun i ↦ x i ≤ t).card : ℝ) / n - t| ≤ TauCeti.starDiscrepancy x := by
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa [fun i ↦ (hx i).2, div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)] using
      TauCeti.starDiscrepancy_nonneg x
  have he (i : Fin n) : ∀ᶠ u in 𝓝[>] t, x i < u ↔ x i ≤ t := by
    by_cases h : x i ≤ t
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact iff_of_true (h.trans_lt hu) h
    · filter_upwards [(gt_mem_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with u hu
      exact iff_of_false (not_lt.mpr hu.le) h
  let a := ((Finset.univ.filter fun i ↦ x i ≤ t).card : ℝ) / n
  have hlim : Tendsto (fun u : ℝ ↦ |a - u|) (𝓝[>] t) (𝓝 |a - t|) :=
    ((continuous_const.sub continuous_id).abs.tendsto t).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [eventually_all.mpr he, self_mem_nhdsWithin,
    (gt_mem_nhds ht1).filter_mono nhdsWithin_le_nhds] with u hu htu hu1
  have hc : (Finset.univ.filter fun i ↦ x i ≤ t) = Finset.univ.filter fun i ↦ x i < u :=
    Finset.filter_congr fun i _ ↦ (hu i).symm
  simpa only [a, hc] using
    TauCeti.abs_card_filter_div_sub_le_starDiscrepancy x hn ⟨ht.1.trans (le_of_lt htu), hu1.le⟩

end

section

open TauCeti.Probability

private theorem empirical_real {n : ℕ} (x : Fin n → ℝ) (s : Set ℝ)
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (empiricalFiniteMeasure x : Measure ℝ).real s =
      ((Finset.univ.filter fun i ↦ x i ∈ s).card : ℝ) / n := by
  rw [Measure.real, empiricalFiniteMeasure_apply_eq_card_filter hs]
  simp [ENNReal.toReal_mul, div_eq_inv_mul]

private theorem empirical_integral {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) :
    (∫ t in Icc (0 : ℝ) 1, f t ∂(empiricalFiniteMeasure x : Measure ℝ)) = (∑ i, f (x i)) / n := by
  rw [← integral_indicator measurableSet_Icc,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [hx, div_eq_inv_mul]

end

section

/-- Koksma's inequality for the average over a nonempty sample in the closed unit interval.
The integrand may jump at the sample points. -/
theorem koksma {n : ℕ} (x : Fin n → ℝ) (hn : n ≠ 0) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Icc 0 1)) :
    |(∑ i, f (x i)) / n - ∫ t in Icc (0 : ℝ) 1, f t| ≤
      (eVariationOn f (Icc 0 1)).toReal * starDiscrepancy x := by
  rw [← empirical_integral x hx, mul_comm]
  refine abs_setIntegral_sub_le_mul_variation_of_cuts hf ?_ ?_ ?_
  · rw [empirical_real _ _ measurableSet_Icc]
    simp [hx, Real.volume_real_Icc_of_le zero_le_one,
      div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  · intro a ha
    rw [empirical_real _ _ measurableSet_Ico, Real.volume_real_Ico_of_le ha.1, sub_zero]
    simpa [mem_Ico, fun i ↦ (hx i).1] using abs_card_filter_div_sub_le_starDiscrepancy x hn ha
  · intro a ha
    rw [empirical_real _ _ measurableSet_Icc,
      Real.volume_real_Icc_of_le ha.1, sub_zero]
    simpa [mem_Icc, fun i ↦ (hx i).1] using abs_card_filter_le_div_sub_le_starDiscrepancy x hn hx ha

end

end TauCeti
