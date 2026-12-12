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
theorem sq_sum_measure_le_measure_biUnion_mul {X ι : Type*} [MeasurableSpace X]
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

/-- If some tail union has finite measure and every tail contains a finite family with
nonzero marginal sum whose pairwise-overlap sum is at most `C` times the squared marginal sum,
then `C⁻¹ ≤ μ (limsup A atTop)`. -/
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
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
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
    refine (sq_sum_measure_le_measure_biUnion_mul μ s A (fun i _ ↦ hA i)).trans
      (mul_le_mul' (measure_mono ?_) hpair)
    exact iUnion₂_subset fun i hi ↦
      subset_iUnion₂_of_subset i ((le_max_left m m₀).trans (hs i hi)) Subset.rfl
  have hh : 1 ≤ μ (U m) * C := by
    rw [← ENNReal.mul_le_mul_iff_left ha haf, one_mul]
    exact H
  have hc : C ≠ 0 := right_ne_zero_of_mul (zero_lt_one.trans_le hh).ne'
  exact (ENNReal.inv_le_iff_le_mul (fun _ ↦ hc) (fun h ↦ (hC' h).elim)).mpr
    (by rwa [mul_comm])

private theorem exists_ge_ne_zero_of_tsum_eq_top (f : ℕ → ℝ≥0∞) (hf : ∀ i, f i ≠ ∞)
    (hs : ∑' i, f i = ∞) (m : ℕ) : ∃ i ≥ m, f i ≠ 0 := by
  by_contra! hzero
  have h : (∑' i, f i) = ∑ i ∈ Finset.range m, f i :=
    tsum_eq_sum (fun i hi ↦ hzero i (by simpa using hi))
  exact (ENNReal.sum_ne_top.mpr (fun i _ ↦ hf i)) (h.symm.trans hs)

/-- On a finite measure space, if `∑' i, μ (A i) = ∞` and for every `m` the overlap sum over
`Icc m n` is at most `C` times the squared marginal sum for arbitrarily large `n`, then
`C⁻¹ ≤ μ (limsup A atTop)`. -/
theorem inv_le_measure_limsup_of_frequently_overlap_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hdiv : ∑' i, μ (A i) = ∞) {C : ℝ≥0∞}
    (h : ∀ m, ∃ᶠ n in Filter.atTop,
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m n, μ (A i ∩ A j) ≤
        C * (∑ i ∈ Finset.Icc m n, μ (A i)) ^ 2) :
    C⁻¹ ≤ μ (Filter.limsup A Filter.atTop) := by
  apply inv_le_measure_limsup_of_tail_second_moment μ A hA ⟨0, measure_ne_top _ _⟩
  intro m
  obtain ⟨i, hi, hpos⟩ :=
    exists_ge_ne_zero_of_tsum_eq_top (fun i ↦ μ (A i)) (fun _ ↦ measure_ne_top _ _) hdiv m
  obtain ⟨n, hn, hpair⟩ := (Filter.frequently_atTop.mp (h m)) i
  refine ⟨Finset.Icc m n, fun j hj ↦ (Finset.mem_Icc.mp hj).1, ?_, hpair⟩
  exact ne_of_gt ((pos_iff_ne_zero.mpr hpos).trans_le
    (Finset.single_le_sum (fun j _ ↦ (zero_le : 0 ≤ μ (A j))) (Finset.mem_Icc.mpr ⟨hi, hn⟩)))

end MeasureTheory.Measure
