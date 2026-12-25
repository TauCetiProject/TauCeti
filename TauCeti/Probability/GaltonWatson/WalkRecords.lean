/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WalkRecords
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.MeasureTheory.Function.StronglyMeasurable.PartialSups
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.GaltonWatson.CriticalPGF
import TauCeti.Probability.GaltonWatson.Forest
import TauCeti.Probability.GaltonWatson.Regeneration
import TauCeti.Probability.Independence.Regeneration
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.StrongLaw

/-!
# Weak records of the walk of a Bienaymé–Galton–Watson forest

Let `x` be a sequence of independent offspring numbers of law `ν` on `ℕ`, and let
`S = TauCeti.forestWalk x` be its walk, with steps `x i - 1`: the Łukasiewicz path of a forest of
independent Bienaymé–Galton–Watson trees. This file finds the law of its successive weak records.

* If the mean offspring number is at most `1`, the walk has a first weak record, at height `j`, with
  probability `ν {k | j < k}`. To see this, look at the walk at `-i` just before the record: it then
  jumps up by `i + j`, and the steps before, read backwards, form a path that reaches `-i` for the
  first time. Unless `ν` is the point mass at `1`, the walk almost surely reaches `-i`, so summing
  over the time of the record gives `∑ i, ν {i + j + 1}`.
* If the mean is at least `1`, there is almost surely a first weak record, and the offspring
  sequence after it has its original law and is independent of the height of this record. So the
  ladder heights are independent and identically distributed.
* If the mean is `1`, the mean ladder height is half the variance of `ν`. By the strong law of large
  numbers, the running maximum of the walk divided by its number of weak records tends almost surely
  to half the variance, if the variance is finite.

## Main results

* `MeasureTheory.Measure.infinitePi_forestWalk_forestLadderTime_eq`: the law of the first weak
  record.
* `MeasureTheory.Measure.integral_forestWalk_forestLadderTime`: its mean height.
* `MeasureTheory.Measure.measurePreserving_forestLadderShift`,
  `MeasureTheory.Measure.indepFun_forestWalk_forestLadderTime_forestLadderShift`: regeneration at
  the first weak record.
* `MeasureTheory.Measure.isIndependentIdenticallyDistributed_forestWalk_forestLadderTime`: the
  ladder heights are independent and identically distributed.
* `MeasureTheory.Measure.ae_tendsto_partialSups_div_weakRecordCount`: the law of large numbers.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Lemma 1.9 and the proof
  of Theorem 1.8, pp. 255–257. The law of the first weak record is proved there from the invariance
  of the counting measure; the proof here uses the first passage times instead.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti
open MeasureTheory.Measure (infinitePi)
open scoped ENNReal Topology

namespace TauCeti

/-! ### Measurability -/

@[fun_prop]
theorem measurable_forestWalkInf (k : ℕ) : Measurable fun x : ℕ → ℕ ↦ forestWalkInf x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [forestWalkInf_succ]
    exact ih.min (by fun_prop)

@[fun_prop]
theorem measurable_forestLadderTime : Measurable forestLadderTime := by
  rw [funext forestLadderTime_def]
  exact (measurable_of_countable fun n : WithTop ℕ ↦ n.untopD 0).comp
    ((TauCeti.Probability.measurable_hittingAfter_coord measurableSet_Ici 1).comp
      measurable_forestWalk)

/-- The height of the walk at its first weak record is measurable. -/
@[fun_prop]
theorem measurable_forestWalk_forestLadderTime :
    Measurable fun x ↦ forestWalk x (forestLadderTime x) :=
  measurable_forestWalk.eval_index measurable_forestLadderTime

private theorem measurable_toNat_forestWalk_forestLadderTime :
    Measurable fun x ↦ (forestWalk x (forestLadderTime x)).toNat :=
  (measurable_of_countable Int.toNat).comp measurable_forestWalk_forestLadderTime

@[fun_prop]
theorem measurable_forestLadderShift : Measurable forestLadderShift :=
  measurable_pi_iff.2 fun i ↦ by
    simp only [forestLadderShift_apply]
    exact measurable_id.eval_index (measurable_forestLadderTime.add_const i)

@[fun_prop]
theorem measurable_partialSups_forestWalk (k : ℕ) :
    Measurable fun x ↦ partialSups (forestWalk x) k := by
  simp only [← Pi.partialSups_apply (fun j x ↦ forestWalk x j) k]
  exact (stronglyMeasurable_partialSups fun j _ ↦
    ((measurable_pi_apply j).comp measurable_forestWalk).stronglyMeasurable).measurable

@[fun_prop]
theorem measurable_weakRecordCount_forestWalk (k : ℕ) :
    Measurable fun x ↦ weakRecordCount (forestWalk x) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [weakRecordCount_succ]
    exact ih.add (Measurable.ite (measurableSet_setOfPred.2 (by fun_prop)) measurable_const
      measurable_const)

end TauCeti

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-! ### The law of the first weak record -/

/-- The event that the first weak record is at time `n + 1`, at height `j`, the walk being at `-i`
just before: reversing the first `n` letters turns it into the first passage at `-i`, followed by
the letter `i + j + 1`. -/
private theorem infinitePi_forestWalk_forestLadderTime_and_eq (n i j : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | forestLadderTime x = n + 1 ∧ forestWalk x (n + 1) = j ∧
        forestWalk x n = -i} =
      infinitePi (fun _ : ℕ ↦ ν) {x | (∀ m < n, -(i : ℤ) < forestWalk x m) ∧
        forestWalk x n = -i} * ν {i + j + 1} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  set F : Set (ℕ → ℕ) := {x | (∀ m < n, -(i : ℤ) < forestWalk x m) ∧ forestWalk x n = -i}
  have hF : ∀ u v : ℕ → ℕ, (∀ k < n, u k = v k) → (u ∈ F ↔ v ∈ F) := fun u v huv ↦ by
    have h {m : ℕ} (hm : m ≤ n) : forestWalk u m = forestWalk v m := dependsOn_forestWalk hm huv
    simp only [F, Set.mem_ofPred_eq, h le_rfl]
    exact and_congr_left' (forall₂_congr fun m hm ↦ by rw [h hm.le])
  have hset : {x | forestLadderTime x = n + 1 ∧ forestWalk x (n + 1) = j ∧ forestWalk x n = -i} =
      n.reversePrefix ⁻¹' (F ∩ (fun u k ↦ u (n + k)) ⁻¹' {v | v 0 = i + j + 1}) := by
    ext x
    simp only [F, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, add_zero,
      Nat.reversePrefix_apply_of_le le_rfl, forestLadderTime_eq_iff n.succ_pos,
      forestWalk_reversePrefix x le_rfl, Nat.sub_self, forestWalk_zero, sub_zero]
    have hlast := forestWalk_succ x n
    constructor
    · rintro ⟨⟨-, hlt⟩, hj, hi⟩
      refine ⟨⟨fun m hm ↦ ?_, hi⟩, by lia⟩
      rw [forestWalk_reversePrefix x hm.le, hi]
      linarith [hlt (n - m) (by lia) (by lia)]
    · rintro ⟨⟨hlt, hi⟩, hx⟩
      refine ⟨⟨by lia, fun m hm0 hm ↦ ?_⟩, by lia, hi⟩
      have h := hlt (n - m) (by lia)
      rw [forestWalk_reversePrefix x (Nat.sub_le n m), Nat.sub_sub_self (by lia), hi] at h
      linarith
  have hFm : MeasurableSet F := measurableSet_setOfPred.2 (by fun_prop)
  have hBm : MeasurableSet {v : ℕ → ℕ | v 0 = i + j + 1} := measurableSet_setOfPred.2 (by fun_prop)
  rw [hset, (measurePreserving_reversePrefix ν n).measure_preimage
    (hFm.inter (hBm.preimage (by fun_prop))).nullMeasurableSet,
    infinitePi_inter_preimage_shift_eq_mul hF]
  congr 1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).measure_preimage
    (measurableSet_singleton (i + j + 1)).nullMeasurableSet

/-- The probabilities of a first passage at `-i` at the times `n` add up to the probability that
the walk reaches `-i`. -/
private theorem tsum_infinitePi_firstPassage (i : ℕ) :
    ∑' n, infinitePi (fun _ : ℕ ↦ ν) {x | (∀ m < n, -(i : ℤ) < forestWalk x m) ∧
      forestWalk x n = -i} = infinitePi (fun _ : ℕ ↦ ν) {x | ∃ n, forestWalk x n = -i} := by
  simp only [← hittingAfter_forestWalk_eq_natCast_iff_forestWalk]
  have hm (n : ℕ) : MeasurableSet {x : ℕ → ℕ |
      Function.hittingAfter (forestWalk x) {-(i : ℤ)} 0 = n} := by
    simp only [hittingAfter_forestWalk_eq_natCast_iff_forestWalk]
    exact measurableSet_setOfPred.2 (by fun_prop)
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ {x : ℕ → ℕ |
      Function.hittingAfter (forestWalk x) {-(i : ℤ)} 0 = n}) := fun m n hmn ↦
    Set.disjoint_left.2 fun _ hx hx' ↦ hmn (WithTop.coe_injective (hx.symm.trans hx'))
  rw [← measure_iUnion hdisj hm]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, (hittingAfter_forestWalk_eq_natCast_iff_forestWalk.1 hn).2⟩,
    fun ⟨n, hn⟩ ↦ ?_⟩
  have htop : Function.hittingAfter (forestWalk x) {-(i : ℤ)} 0 ≠ ⊤ := fun h ↦
    Function.hittingAfter_eq_top_iff.1 h n n.zero_le hn
  exact (WithTop.ne_top_iff_exists.1 htop).imp fun _ ↦ Eq.symm

/-- The probability that the first weak record is at height `j`, split according to the level `-i`
of the walk just before the record. -/
private theorem infinitePi_forestWalk_forestLadderTime_eq_tsum (j : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | forestLadderTime x ≠ 0 ∧
      forestWalk x (forestLadderTime x) = j} =
      ∑' i : ℕ, infinitePi (fun _ : ℕ ↦ ν) {x | ∃ n, forestWalk x n = -i} * ν {i + j + 1} := by
  -- Split according to the last time `n` before the record and the level `-i` of the walk there.
  let E (p : ℕ × ℕ) : Set (ℕ → ℕ) := {x | forestLadderTime x = p.2 + 1 ∧
    forestWalk x (p.2 + 1) = j ∧ forestWalk x p.2 = -(p.1 : ℤ)}
  have hE : {x | forestLadderTime x ≠ 0 ∧ forestWalk x (forestLadderTime x) = j} = ⋃ p, E p := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨h0, hj⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hle : forestWalk x n ≤ 0 := by
        rcases n.eq_zero_or_pos with rfl | hn0
        · simp
        · exact (forestWalk_neg_of_lt_forestLadderTime hn0 (by lia)).le
      exact ⟨(-forestWalk x n).toNat, n, hn, by rw [← hj, hn], by lia⟩
    · rintro ⟨i, n, hn, hj, -⟩
      exact ⟨by lia, by rw [hn, hj]⟩
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    refine fun p q hpq ↦ Set.disjoint_left.2 fun x hp hq ↦ hpq ?_
    have h2 : p.2 = q.2 := Nat.succ_injective (hp.1.symm.trans hq.1)
    have h1 := hp.2.2.symm.trans (h2 ▸ hq.2.2)
    exact Prod.ext (by lia) h2
  have hEm (p : ℕ × ℕ) : MeasurableSet (E p) := measurableSet_setOfPred.2 (by fun_prop)
  rw [hE, measure_iUnion hdisj hEm,
    tsum_prod (f := fun i n ↦ infinitePi (fun _ : ℕ ↦ ν) (E (i, n)))]
  simp only [E, infinitePi_forestWalk_forestLadderTime_and_eq, ENNReal.tsum_mul_right,
    tsum_infinitePi_firstPassage]

private theorem measure_Ioi_eq_tsum (j : ℕ) : ν (Set.Ioi j) = ∑' i : ℕ, ν {i + j + 1} := by
  have hIoi : Set.Ioi j = ⋃ i : ℕ, {i + j + 1} := by
    ext k
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨k - j - 1, by lia⟩, fun ⟨i, hi⟩ ↦ by lia⟩
  rw [hIoi, measure_iUnion (fun a b hab ↦ by simpa using hab) fun i ↦ measurableSet_singleton _]

/-- For every offspring mean, the first weak record exists and is at height `j` with probability at
most `ν {k | j < k}`. -/
private theorem infinitePi_forestWalk_forestLadderTime_le (j : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | forestLadderTime x ≠ 0 ∧
      forestWalk x (forestLadderTime x) = j} ≤ ν (Set.Ioi j) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  rw [infinitePi_forestWalk_forestLadderTime_eq_tsum, measure_Ioi_eq_tsum]
  exact tsum_le_tsum fun i ↦ mul_le_of_le_one_left' prob_le_one

/-- **The law of the first weak record.** For an offspring law `ν` of mean at most `1`, the walk
with steps `x i - 1` has a first weak record, and has it at height `j`, with probability
`ν {k | j < k}`. -/
theorem infinitePi_forestWalk_forestLadderTime_eq [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) (j : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | forestLadderTime x ≠ 0 ∧
      forestWalk x (forestLadderTime x) = j} = ν (Set.Ioi j) := by
  rw [infinitePi_forestWalk_forestLadderTime_eq_tsum, measure_Ioi_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  -- The walk reaches `-i`, unless `ν = δ₁`; then `ν {i + j + 1} = 0` if `0 < i`.
  by_cases hi : i = 0 ∨ ν {1} ≠ 1
  · have hae : ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν), ∃ n, forestWalk x n = -i := by
      rcases hi with rfl | hν
      · exact ae_of_all _ fun x ↦ ⟨0, by simp⟩
      · exact ae_exists_forestWalk_eq_neg hmean hν i
    rw [(ae_iff_prob_eq_one (by fun_prop)).1 hae, one_mul]
  · push Not at hi
    have h0 : ν {i + j + 1} = 0 := measure_mono_null (by simp [hi.1])
      ((prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 hi.2)
    rw [h0, mul_zero]

/-- For an offspring law of mean at most `1`, the walk has a weak record at some positive time with
probability the offspring mean. In particular it almost surely has one if the law is critical. -/
theorem infinitePi_forestLadderTime_ne_zero [IsProbabilityMeasure ν] (hmean : ν.offspringMean ≤ 1) :
    infinitePi (fun _ : ℕ ↦ ν) {x | forestLadderTime x ≠ 0} = ν.offspringMean := by
  have h := measurable_id.aemeasurable.lintegral_sum_range_eq_tsum (μ := ν) fun _ ↦ 1
  simp only [id_eq, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at h
  rw [offspringMean_def, h, ← tsum_measure_inter_preimage_singleton
    measurable_toNat_forestWalk_forestLadderTime]
  refine tsum_congr fun j ↦ (congrArg _ ?_).trans
    (infinitePi_forestWalk_forestLadderTime_eq hmean j)
  ext x
  have := forestWalk_forestLadderTime_nonneg x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  exact and_congr_right' (by lia)

private theorem lintegral_choose_two_eq_tsum :
    ∫⁻ k, (k.choose 2 : ℝ≥0∞) ∂ν = ∑' j : ℕ, (j : ℝ≥0∞) * ν (Set.Ioi j) := by
  have hchoose (k : ℕ) : (k.choose 2 : ℝ≥0∞) = ∑ j ∈ range k, (j : ℝ≥0∞) := by
    rw [← Nat.cast_sum, sum_range_id, Nat.choose_two_right]
  have h := measurable_id.aemeasurable.lintegral_sum_range_eq_tsum (μ := ν) fun j ↦ (j : ℝ≥0∞)
  simp only [id_eq] at h
  simp only [hchoose]
  exact h

private theorem lintegral_toNat_forestWalk_forestLadderTime_eq_tsum :
    ∫⁻ x, (forestWalk x (forestLadderTime x)).toNat ∂infinitePi (fun _ : ℕ ↦ ν) =
      ∑' j : ℕ, (j : ℝ≥0∞) * infinitePi (fun _ : ℕ ↦ ν) {x | forestLadderTime x ≠ 0 ∧
        forestWalk x (forestLadderTime x) = j} := by
  rw [← lintegral_map (f := fun j : ℕ ↦ (j : ℝ≥0∞)) (by fun_prop)
    measurable_toNat_forestWalk_forestLadderTime, lintegral_countable']
  refine tsum_congr fun j ↦ ?_
  rw [Measure.map_apply measurable_toNat_forestWalk_forestLadderTime (measurableSet_singleton j)]
  rcases j.eq_zero_or_pos with rfl | hj
  · simp
  refine congrArg _ (congrArg _ ?_)
  ext x
  have := forestWalk_forestLadderTime_nonneg x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ⟨fun h0 ↦ ?_, by lia⟩, fun hx ↦ by lia⟩
  rw [h0, forestWalk_zero] at hx
  lia

/-- The mean height of the first weak record, counted as `0` if there is none, is
`E[k (k - 1) / 2]`, for an offspring law of mean at most `1`. -/
theorem lintegral_toNat_forestWalk_forestLadderTime [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) :
    ∫⁻ x, (forestWalk x (forestLadderTime x)).toNat ∂infinitePi (fun _ : ℕ ↦ ν) =
      ∫⁻ k, (k.choose 2 : ℝ≥0∞) ∂ν := by
  rw [lintegral_toNat_forestWalk_forestLadderTime_eq_tsum, lintegral_choose_two_eq_tsum]
  simp only [infinitePi_forestWalk_forestLadderTime_eq hmean]

private theorem ofReal_forestWalk_forestLadderTime (x : ℕ → ℕ) :
    ENNReal.ofReal (forestWalk x (forestLadderTime x)) =
      ((forestWalk x (forestLadderTime x)).toNat : ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (forestWalk_forestLadderTime_nonneg x)
  simp [hn]

/-- The extended mean ladder height of a critical walk is half the extended offspring variance. -/
private theorem two_mul_lintegral_ofReal_forestWalk [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) :
    2 * ∫⁻ x, ENNReal.ofReal (forestWalk x (forestLadderTime x)) ∂infinitePi (fun _ : ℕ ↦ ν) =
      eVar[fun k : ℕ ↦ (k : ℝ); ν] := by
  have hdesc (k : ℕ) : (k.descFactorial 2 : ℝ≥0∞) = 2 * k.choose 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    simp
  simp only [ofReal_forestWalk_forestLadderTime]
  rw [lintegral_toNat_forestWalk_forestLadderTime hcrit.le,
    TauCeti.Probability.evariance_eq_lintegral_descFactorial_two_of_offspringMean_eq_one hcrit]
  simp only [hdesc]
  rw [lintegral_const_mul _ (measurable_of_countable _)]

private theorem measurable_intCast_forestWalk_forestLadderTime :
    Measurable fun x ↦ (forestWalk x (forestLadderTime x) : ℝ) :=
  (measurable_of_countable fun z : ℤ ↦ (z : ℝ)).comp measurable_forestWalk_forestLadderTime

/-- **The mean ladder height of a critical walk is half the offspring variance.** Both sides are
`0`, by convention, if the variance is infinite. -/
theorem integral_forestWalk_forestLadderTime [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) :
    ∫ x, (forestWalk x (forestLadderTime x) : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) =
      Var[fun k : ℕ ↦ (k : ℝ); ν] / 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ Int.cast_nonneg (forestWalk_forestLadderTime_nonneg x))
    measurable_intCast_forestWalk_forestLadderTime.aestronglyMeasurable, variance,
    ← two_mul_lintegral_ofReal_forestWalk hcrit, ENNReal.toReal_mul]
  simp

/-- The height of the first weak record, counted as `0` if there is none, is integrable if the
offspring law has a finite second moment. -/
theorem integrable_forestWalk_forestLadderTime (hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    Integrable (fun x ↦ (forestWalk x (forestLadderTime x) : ℝ)) (infinitePi fun _ : ℕ ↦ ν) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  refine ⟨measurable_intCast_forestWalk_forestLadderTime.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x ↦ Int.cast_nonneg (forestWalk_forestLadderTime_nonneg x))]
  simp only [ofReal_forestWalk_forestLadderTime]
  rw [lintegral_toNat_forestWalk_forestLadderTime_eq_tsum]
  refine (tsum_le_tsum fun j ↦
    mul_le_mul_right (infinitePi_forestWalk_forestLadderTime_le j) _).trans_lt ?_
  rw [← lintegral_choose_two_eq_tsum]
  refine (lintegral_mono fun k ↦ ?_).trans_lt hL2.integrable_sq.lintegral_lt_top
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (mod_cast Nat.choose_le_pow k 2)

/-! ### Regeneration at the first weak record -/

/-- For an offspring law of mean more than `1`, finite or not, the law of large numbers makes the
walk positive at some time. -/
private theorem ae_forestLadderTime_ne_zero_of_one_lt (hmean : 1 < ν.offspringMean) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν), forestLadderTime x ≠ 0 := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  let X (i : ℕ) (x : ℕ → ℕ) : ℝ := (x i : ℝ) - 1
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℝ) - 1) (measurable_of_countable _)
  have hpos {x : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hS : 0 < ∑ i ∈ range n, X i x) :
      forestLadderTime x ≠ 0 := fun h0 ↦ by
    have hneg := forestLadderTime_eq_zero_iff.1 h0 n hn
    have hcast : ((forestWalk x n : ℤ) : ℝ) = ∑ i ∈ range n, X i x := by
      simp [X, forestWalk_eq_sum]
    rw [← hcast, Int.cast_pos] at hS
    exact hS.not_gt hneg
  have heval := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  by_cases htop : ν.offspringMean = ∞
  · have hneg : ∫⁻ x, ENNReal.ofReal (-X 0 x) ∂infinitePi (fun _ : ℕ ↦ ν) ≠ ∞ := by
      refine ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (q := 1) ?_).trans_lt
        (by simp)).ne
      simp [X]
    have hint : ∫⁻ x, ENNReal.ofReal (X 0 x) ∂infinitePi (fun _ : ℕ ↦ ν) = ∞ := by
      rw [heval.lintegral_comp (f := fun k : ℕ ↦ ENNReal.ofReal ((k : ℝ) - 1))
        (measurable_of_countable _)]
      have hle : ν.offspringMean ≤ ∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) - 1) ∂ν + 1 := by
        rw [offspringMean_def, ← measure_univ (μ := ν), ← lintegral_one,
          ← lintegral_add_right _ measurable_const]
        refine lintegral_mono fun k ↦ ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one]
        simpa using ENNReal.ofReal_add_le (p := (k : ℝ) - 1) (q := 1)
      simpa [htop] using hle
    filter_upwards [TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top X
      (fun i j hij ↦ hiid.indepFun hij) (fun i ↦ hiid.identDistrib i 0) hneg hint] with x hx
    obtain ⟨n, hn, hn0⟩ := ((hx.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).exists
    exact hpos hn0 ((div_pos_iff_of_pos_right (Nat.cast_pos.2 hn0)).1 hn)
  · have hmean0 : 0 < ∫ x, X 0 x ∂infinitePi (fun _ : ℕ ↦ ν) := by
      have hX : ∫ x, X 0 x ∂infinitePi (fun _ : ℕ ↦ ν) = ∫ k : ℕ, ((k : ℝ) - 1) ∂ν :=
        heval.hasLaw.integral_comp (f := fun k : ℕ ↦ (k : ℝ) - 1)
          (measurable_of_countable _).aestronglyMeasurable
      rw [hX, integral_sub (offspringMean_lt_top_iff.1 (lt_top_iff_ne_top.2 htop))
        (integrable_const 1), integral_natCast_eq_toReal_lintegral, ← offspringMean_def]
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hmean
    filter_upwards [TauCeti.Probability.ae_tendsto_sum_atTop_of_integral_pos (X := X)
      (fun i j hij ↦ hiid.indepFun hij) (fun i ↦ hiid.identDistrib i 0) hmean0] with x hx
    obtain ⟨n, hn, hn0⟩ := ((hx.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).exists
    exact hpos hn0 hn

/-- For an offspring law of mean at least `1`, the walk almost surely has a weak record at a
positive time. -/
theorem ae_forestLadderTime_ne_zero (hmean : 1 ≤ ν.offspringMean) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν), forestLadderTime x ≠ 0 := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  rcases hmean.eq_or_lt with h | h
  · exact (ae_iff_prob_eq_one (by fun_prop)).2
      ((infinitePi_forestLadderTime_ne_zero h.ge).trans h.symm)
  · exact ae_forestLadderTime_ne_zero_of_one_lt h

/-- The first time `n ≥ 1` at which the walk is nonnegative, possibly infinite, is a stopping time
of the offspring draws. -/
private theorem isStoppingTime_hittingAfter_forestWalk :
    IsStoppingTime (Probability.drawFiltration (fun i (x : ℕ → ℕ) ↦ x i) measurable_pi_apply)
      fun x ↦ Function.hittingAfter (forestWalk x) (Set.Ici 0) 1 :=
  forestWalkFiltration_eq_drawFiltration ▸
    adapted_forestWalk.isStoppingTime_hittingAfter measurableSet_Ici

private theorem ae_hittingAfter_forestWalk_ne_top (hmean : 1 ≤ ν.offspringMean) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν),
      Function.hittingAfter (forestWalk x) (Set.Ici 0) 1 ≠ ⊤ := by
  filter_upwards [ae_forestLadderTime_ne_zero hmean] with x hx htop
  exact hx (by rw [forestLadderTime_def, htop, WithTop.untopD_top])

/-- The first weak record time is almost surely the value of the stopping time. -/
private theorem ae_untopA_hittingAfter_forestWalk (hmean : 1 ≤ ν.offspringMean) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν),
      (Function.hittingAfter (forestWalk x) (Set.Ici 0) 1).untopA = forestLadderTime x := by
  filter_upwards [ae_hittingAfter_forestWalk_ne_top hmean] with x hx
  rw [forestLadderTime_def, WithTop.untopA_eq_untop hx]
  exact (WithTop.untopD_eq_iff.2 (.inl (WithTop.coe_untop _ hx).symm)).symm

private theorem ae_shift_hittingAfter_forestWalk (hmean : 1 ≤ ν.offspringMean) :
    (fun x j ↦ x ((Function.hittingAfter (forestWalk x) (Set.Ici 0) 1).untopA + j))
      =ᵐ[infinitePi fun _ : ℕ ↦ ν] forestLadderShift := by
  filter_upwards [ae_untopA_hittingAfter_forestWalk hmean] with x hx
  rw [hx, forestLadderShift_def]

/-- For an offspring law `ν` of mean at least `1`, the sequence after the first weak record is again
an independent sequence of law `ν`. -/
theorem measurePreserving_forestLadderShift (hmean : 1 ≤ ν.offspringMean) :
    MeasurePreserving forestLadderShift (infinitePi fun _ : ℕ ↦ ν)
      (infinitePi fun _ : ℕ ↦ ν) := by
  refine ⟨measurable_forestLadderShift, ?_⟩
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  rw [← Measure.map_congr (ae_shift_hittingAfter_forestWalk hmean)]
  exact (isStoppingTime_hittingAfter_forestWalk.hasLaw_shift_drawFiltration
    (ae_hittingAfter_forestWalk_ne_top hmean)).map_eq

/-- For an offspring law of mean at least `1`, the height of the first weak record is independent of
the sequence after it. -/
theorem indepFun_forestWalk_forestLadderTime_forestLadderShift (hmean : 1 ≤ ν.offspringMean) :
    (fun x ↦ forestWalk x (forestLadderTime x)) ⟂ᵢ[infinitePi fun _ : ℕ ↦ ν]
      forestLadderShift := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [indepFun_iff_measure_inter_preimage_eq_mul,
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  have hτ := isStoppingTime_hittingAfter_forestWalk
  have hS : StronglyAdapted (Probability.drawFiltration (fun i (x : ℕ → ℕ) ↦ x i)
      measurable_pi_apply) fun n x ↦ forestWalk x n :=
    (forestWalkFiltration_eq_drawFiltration ▸ adapted_forestWalk).stronglyAdapted
  -- The height is the walk stopped at `τ`, hence measurable for the stopped history.
  have hind := (hτ.indep_shift_drawFiltration (ae_hittingAfter_forestWalk_ne_top hmean)).symm
  refine IndepFun.congr ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind
    (measurable_stoppedValue hS.isStronglyProgressive_of_discrete hτ).comap_le)) ?_
    (ae_shift_hittingAfter_forestWalk hmean)
  filter_upwards [ae_untopA_hittingAfter_forestWalk hmean] with x hx
  rw [stoppedValue, hx]

/-- **The ladder heights are independent and identically distributed.** This holds for an
offspring law of mean at least `1`. -/
theorem isIndependentIdenticallyDistributed_forestWalk_forestLadderTime [IsProbabilityMeasure ν]
    (hmean : 1 ≤ ν.offspringMean) :
    IsIndependentIdenticallyDistributed (infinitePi fun _ : ℕ ↦ ν)
      (fun i x ↦ forestWalk (forestLadderShift^[i] x) (forestLadderTime (forestLadderShift^[i] x)))
      ((infinitePi fun _ : ℕ ↦ ν).map fun x ↦ forestWalk x (forestLadderTime x)) :=
  (measurePreserving_forestLadderShift hmean).isIndependentIdenticallyDistributed_comp_iterate
    measurable_forestWalk_forestLadderTime
    (indepFun_forestWalk_forestLadderTime_forestLadderShift hmean)

/-- For an offspring law of mean at least `1`, the walk almost surely has infinitely many weak
records: there is another one after each of them. -/
theorem ae_forall_forestLadderTime_iterate_ne_zero (hmean : 1 ≤ ν.offspringMean) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν), ∀ i, forestLadderTime (forestLadderShift^[i] x) ≠ 0 :=
  ae_all_iff.2 fun i ↦
    ((measurePreserving_forestLadderShift hmean).iterate i).quasiMeasurePreserving.ae
      (ae_forestLadderTime_ne_zero hmean)

/-- **Law of large numbers for the weak records.** For a critical offspring law of finite variance
`σ²`, the running maximum of the walk divided by its number of weak records tends almost surely to
the mean ladder height `σ² / 2`. -/
theorem ae_tendsto_partialSups_div_weakRecordCount (hcrit : ν.offspringMean = 1)
    (hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν),
      Tendsto (fun k ↦ (partialSups (forestWalk x) k : ℝ) / weakRecordCount (forestWalk x) k)
        atTop (𝓝 (Var[fun k : ℕ ↦ (k : ℝ); ν] / 2)) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  have hiid := (isIndependentIdenticallyDistributed_forestWalk_forestLadderTime hcrit.ge).comp
    (measurable_of_countable fun z : ℤ ↦ (z : ℝ))
  have hlln := strong_law_ae_real _ (integrable_forestWalk_forestLadderTime hL2)
    (fun i j hij ↦ hiid.indepFun hij) fun i ↦ hiid.identDistrib i 0
  filter_upwards [hlln, ae_forall_forestLadderTime_iterate_ne_zero hcrit.ge] with x hx hrec
  have hmean := integral_forestWalk_forestLadderTime hcrit
  simp only [Function.comp_apply, Function.iterate_zero_apply, hmean] at hx
  refine (hx.comp (tendsto_weakRecordCount_forestWalk hrec)).congr fun k ↦ ?_
  simp [partialSups_forestWalk_eq_sum]

end MeasureTheory.Measure
