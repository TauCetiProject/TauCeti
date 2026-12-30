/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Second-moment bounds for unions and infinitely recurring events

The finite-union inequality of Chung and Erdős bounds the measure of a union in terms of
the summed masses and pairwise overlaps. Applying it on each tail yields a quantitative
lower bound on the measure of the limsup. No independence is required.

The Cauchy–Schwarz inequality also bounds from below the probability that a nonnegative variable `M`
is nonzero while a second variable `J` is at most a constant times `M ^ 2`
(`MeasureTheory.Measure.le_measure_ne_zero_and_mul_le_sq`).

## References

* K. L. Chung and P. Erdős, *On the application of the Borel–Cantelli lemma*, 1952.
* S. Kochen and C. Stone, *A note on the Borel–Cantelli lemma*, Illinois J. Math. 8 (1964),
  https://doi.org/10.1215/ijm/1256059668.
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

/-- A tail version of the Kochen–Stone bound.
If some tail union has finite measure and every tail contains a finite family with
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

/-- A Kochen–Stone type bound from overlap estimates on intervals.
On a finite measure space, if `∑' i, μ (A i) = ∞` and for every `m` the overlap sum over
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
    ENNReal.exists_ge_ne_zero_of_tsum_eq_top (fun i ↦ μ (A i))
      (fun _ ↦ measure_ne_top _ _) hdiv m
  obtain ⟨n, hn, hpair⟩ := (Filter.frequently_atTop.mp (h m)) i
  refine ⟨Finset.Icc m n, fun j hj ↦ (Finset.mem_Icc.mp hj).1, ?_, hpair⟩
  exact ne_of_gt ((pos_iff_ne_zero.mpr hpos).trans_le
    (Finset.single_le_sum (fun j _ ↦ (zero_le : 0 ≤ μ (A j))) (Finset.mem_Icc.mpr ⟨hi, hn⟩)))

/-- **A second-moment bound for two variables.** Let `M` and `J` be nonnegative variables on a
probability space, or on a space of measure zero, and let `0 < b < ∞`. Suppose that `a ≤ ∫⁻ M`,
`∫⁻ M ^ 2 ≤ b` and `∫⁻ J ≤ b`. If `4 * c * b ≤ a ^ 2`, then with probability at least `c` the
variable `M` is nonzero and `c * J ≤ M ^ 2`. For `J = 0` this is the Paley–Zygmund bound for the
probability that `M` is nonzero, up to the constant. -/
theorem le_measure_ne_zero_and_mul_le_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] {M J : Ω → ℝ≥0∞} (hM : AEMeasurable M μ)
    (hJ : AEMeasurable J μ) {a b c : ℝ≥0∞} (ha : a ≤ ∫⁻ ω, M ω ∂μ) (hb₀ : b ≠ 0) (hb : b ≠ ∞)
    (hMb : ∫⁻ ω, M ω ^ 2 ∂μ ≤ b) (hJb : ∫⁻ ω, J ω ∂μ ≤ b) (hc : 4 * c * b ≤ a ^ 2) :
    c ≤ μ {ω | M ω ≠ 0 ∧ c * J ω ≤ M ω ^ 2} := by
  set S := {ω | M ω ≠ 0 ∧ c * J ω ≤ M ω ^ 2}
  have hS : NullMeasurableSet S μ :=
    (hM.nullMeasurable (measurableSet_singleton 0)).compl.inter
      (nullMeasurableSet_le (hJ.const_mul c) (hM.pow_const 2))
  -- off `S` the variable `M ^ 2` is at most `c * J`
  have hout : (∫⁻ ω in Sᶜ, M ω ∂μ) ^ 2 ≤ c * b := by
    calc (∫⁻ ω in Sᶜ, M ω ∂μ) ^ 2 ≤ (∫⁻ _ in Sᶜ, 1 ∂μ) * ∫⁻ ω in Sᶜ, c * J ω ∂μ := by
          refine sq_lintegral_le aemeasurable_const (hJ.const_mul c).restrict ?_
          filter_upwards [ae_restrict_mem₀ hS.compl] with ω hω
          by_cases h0 : M ω = 0
          · simp [h0]
          · rw [one_mul]
            exact (not_le.1 fun h ↦ hω ⟨h0, h⟩).le
      _ ≤ 1 * ∫⁻ ω, c * J ω ∂μ := by
          gcongr
          · simpa using prob_le_one
          · exact Measure.restrict_le_self
      _ ≤ c * b := by
          rw [one_mul, lintegral_const_mul'' c hJ]
          gcongr
  -- the Cauchy–Schwarz inequality on `S`
  have hin : (∫⁻ ω in S, M ω ∂μ) ^ 2 ≤ μ S * b := by
    calc (∫⁻ ω in S, M ω ∂μ) ^ 2 ≤ (∫⁻ _ in S, 1 ∂μ) * ∫⁻ ω in S, M ω ^ 2 ∂μ :=
          sq_lintegral_le aemeasurable_const (hM.pow_const 2).restrict (by simp)
      _ ≤ μ S * b := by
          gcongr
          · simp
          · exact (setLIntegral_le_lintegral S _).trans hMb
  -- add the two estimates and cancel `c * b`, finite because `M` has a finite second moment
  have hsum : 4 * (c * b) ≤ 2 * (μ S * b + c * b) := by
    calc 4 * (c * b) ≤ (∫⁻ ω, M ω ∂μ) ^ 2 := by
          rw [← mul_assoc]
          exact hc.trans (by gcongr)
      _ = ((∫⁻ ω in S, M ω ∂μ) + ∫⁻ ω in Sᶜ, M ω ∂μ) ^ 2 := by rw [lintegral_add_compl₀ M hS]
      _ ≤ 2 * ((∫⁻ ω in S, M ω ∂μ) ^ 2 + (∫⁻ ω in Sᶜ, M ω ∂μ) ^ 2) := ENNReal.add_sq_le _ _
      _ ≤ 2 * (μ S * b + c * b) := by gcongr
  have hcb : c * b ≠ ∞ := by
    have h : (∫⁻ ω, M ω ∂μ) ^ 2 ≤ 1 * ∫⁻ ω, M ω ^ 2 ∂μ :=
      (sq_lintegral_le aemeasurable_const (hM.pow_const 2) (by simp)).trans
        (mul_le_mul_left (lintegral_one.trans_le prob_le_one) _)
    rw [one_mul] at h
    refine ne_top_of_le_ne_top hb (le_trans ?_ ((hc.trans (by gcongr)).trans (h.trans hMb)))
    rw [mul_assoc]
    exact le_mul_of_one_le_left' (by norm_num)
  rw [show 4 * (c * b) = 2 * (c * b + c * b) by ring,
    ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.add_le_add_iff_right hcb] at hsum
  exact (ENNReal.mul_le_mul_iff_left hb₀ hb).1 hsum

end MeasureTheory.Measure
