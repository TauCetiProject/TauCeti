/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Second-moment bounds for unions and infinitely recurring events

The finite-union inequality of Chung and Erdős bounds the measure of a union in terms of
the summed masses and pairwise overlaps. Applying it on each tail yields a quantitative
lower bound on the measure of the limsup. No independence is required.

## References

* K. L. Chung and P. Erdős, *On the application of the Borel–Cantelli lemma*, 1952.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Chung–Erdős finite-union estimate, in multiplied form for arbitrary measures. -/
theorem sum_measure_sq_le_measure_biUnion_mul {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (A : ι → Set X) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∑ i ∈ s, μ (A i)) ^ 2 ≤ μ (⋃ i ∈ s, A i) * ∑ i ∈ s, ∑ j ∈ s, μ (A i ∩ A j) := by
  classical
  let U := ⋃ i ∈ s, A i
  let I := fun (B : Set X) ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let Q := fun x ↦ ∑ i ∈ s, I (A i) x
  have hm {B : Set X} (hB : MeasurableSet B) : Measurable (I B) :=
    measurable_const.indicator hB
  have hU : MeasurableSet U := s.measurableSet_biUnion hA
  have hQ : Measurable Q := Finset.measurable_fun_sum s fun i hi ↦ hm (hA i hi)
  have hmul {B C : Set X} (x : X) : I B x * I C x = I (B ∩ C) x := by
    simp only [I, ← Set.inter_indicator_mul, one_mul]
  have hi {B : Set X} (hB : MeasurableSet B) : (∫⁻ x, I B x ∂μ) = μ B := by
    simp [I, lintegral_indicator hB]
  have hfirst : (∫⁻ x, (I U * Q) x ∂μ) = ∑ i ∈ s, μ (A i) := by
    simp only [Pi.mul_apply, Q, Finset.mul_sum, hmul]
    rw [lintegral_finsetSum s fun i hi ↦ hm (hU.inter (hA i hi))]
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [hi (hU.inter (hA i hi')), inter_eq_right.mpr]
    exact subset_iUnion₂_of_subset i hi' Subset.rfl
  have hsecond : (∫⁻ x, Q x ^ 2 ∂μ) = ∑ i ∈ s, ∑ j ∈ s, μ (A i ∩ A j) := by
    simp only [sq, Q, Finset.sum_mul, Finset.mul_sum, hmul]
    rw [lintegral_finsetSum s fun i hi' ↦ Finset.measurable_fun_sum s
      fun j hj ↦ hm ((hA j hj).inter (hA i hi'))]
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [lintegral_finsetSum s fun j hj ↦ hm ((hA j hj).inter (hA i hi'))]
    exact Finset.sum_congr rfl fun j hj ↦
      (hi ((hA j hj).inter (hA i hi'))).trans (by rw [inter_comm])
  have hsquare : (∫⁻ x, I U x ^ 2 ∂μ) = μ U := by
    simpa only [sq, hmul, inter_self] using hi hU
  have hc := MeasureTheory.sq_lintegral_le (μ := μ) (h := I U * Q)
    ((hm hU).pow_const (2 : ℕ)).aemeasurable (hQ.pow_const (2 : ℕ)).aemeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply, mul_pow, le_refl])
  rwa [hfirst, hsecond, hsquare] at hc

/-- Uniform second-moment control on some finite subfamily of each tail
gives a quantitative lower bound for infinitely many occurrences. -/
theorem inv_le_measure_limsup_of_tail_second_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∃ m : ℕ, μ (⋃ i ≥ m, A i) ≠ ∞) {C : ℝ≥0∞}
    (ht : ∀ m : ℕ, ∃ s : Finset ℕ, (∀ i ∈ s, m ≤ i) ∧ (∑ i ∈ s, μ (A i)) ≠ 0 ∧
      ∑ i ∈ s, ∑ j ∈ s, μ (A i ∩ A j) ≤ C * (∑ i ∈ s, μ (A i)) ^ 2) :
    C⁻¹ ≤ μ (Filter.limsup A Filter.atTop) := by
  let U := fun m ↦ ⋃ i ≥ m, A i
  have hm : Antitone U := by
    intro m n h
    exact iUnion₂_subset fun i hi ↦ subset_iUnion₂_of_subset i (h.trans hi) Subset.rfl
  by_cases hC' : C = ∞
  · simp [hC']
  rw [show Filter.limsup A Filter.atTop = ⋂ m, U m from
    Filter.limsup_eq_iInf_iSup_of_nat]
  obtain ⟨m₀, h₀⟩ := hfin
  rw [hm.measure_iInter (fun m ↦ (MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun _ ↦ hA i).nullMeasurableSet) ⟨m₀, h₀⟩]
  refine le_iInf fun m ↦ ?_
  obtain ⟨s, hs, hpos, hpair⟩ := ht (max m m₀)
  let a := (∑ i ∈ s, μ (A i)) ^ 2
  have ha : a ≠ 0 := pow_ne_zero _ hpos
  have hf : (∑ i ∈ s, μ (A i)) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i hi
    exact ne_top_of_le_ne_top h₀ (measure_mono (subset_iUnion₂_of_subset i
      ((le_max_right m m₀).trans (hs i hi)) Subset.rfl))
  have haf : a ≠ ∞ := by dsimp [a]; finiteness
  have H : a ≤ μ (U m) * C * a := by
    rw [mul_assoc]
    refine (sum_measure_sq_le_measure_biUnion_mul μ s A (fun i _ ↦ hA i)).trans
      (mul_le_mul' (measure_mono ?_) hpair)
    exact iUnion₂_subset fun i hi ↦
      subset_iUnion₂_of_subset i ((le_max_left m m₀).trans (hs i hi)) Subset.rfl
  have hh := (ENNReal.div_le_iff ha haf).mpr H
  rw [ENNReal.div_self ha haf] at hh
  have hC : C ≠ 0 := by
    rintro rfl
    simp at hh
  simpa only [one_div] using (ENNReal.div_le_iff hC hC').mpr hh

/-- For a divergent sum of marginal probabilities, arbitrarily late block endpoints
with a bounded second moment suffice for the quantitative Borel–Cantelli bound. -/
theorem inv_le_measure_limsup_of_frequently_overlap_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hdiv : ∑' i, μ (A i) = ∞) {C : ℝ≥0∞}
    (h : ∀ m, ∃ᶠ n in Filter.atTop,
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m n, μ (A i ∩ A j) ≤
        C * (∑ i ∈ Finset.Icc m n, μ (A i)) ^ 2) :
    C⁻¹ ≤ μ (Filter.limsup A Filter.atTop) := by
  apply inv_le_measure_limsup_of_tail_second_moment μ A hA ⟨0, measure_ne_top _ _⟩
  intro m
  have hex : ∃ i ≥ m, μ (A i) ≠ 0 := by
    by_contra! hzero
    have H : (∑' i, μ (A i)) = ∑ i ∈ Finset.range m, μ (A i) :=
      tsum_eq_sum (s := Finset.range m) (f := fun i ↦ μ (A i))
      (fun i hi ↦ hzero i (by simpa using hi))
    rw [hdiv] at H
    exact (ENNReal.sum_ne_top.mpr (fun i _ ↦ measure_ne_top μ (A i))) H.symm
  obtain ⟨i, hi, hpos⟩ := hex
  obtain ⟨n, hn, hpair⟩ := (Filter.frequently_atTop.mp (h m)) i
  refine ⟨Finset.Icc m n, fun j hj ↦ (Finset.mem_Icc.mp hj).1, ?_, hpair⟩
  exact ne_of_gt ((pos_iff_ne_zero.mpr hpos).trans_le
    (Finset.single_le_sum (fun j _ ↦ (zero_le : 0 ≤ μ (A j))) (Finset.mem_Icc.mpr ⟨hi, hn⟩)))

end MeasureTheory.Measure
