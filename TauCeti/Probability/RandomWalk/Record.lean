/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Ladder.DepthLaw
public import TauCeti.Probability.Renewal.Measure
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Renewal.PositiveIncrements

/-!
# Descending records of a real random walk and their renewal measure

A time `n` is a *descending record* of the walk `S n = position 0 n w` started at zero when the
displacement `S n - S j` from each earlier time `j < n` is outside the half-line `allowed weak`.
For `weak = false` this half-line is `[0, ∞)`, and `n` is a strict record, `S n < S j` for all
`j < n`; for `weak = true` it is `(0, ∞)`, and `n` is a weak record, `S n ≤ S j` for all `j < n`.
Time zero is always a record. The *record measure* counts the records by their depth:

```text
U A = ∑ n, P(n is a descending record, (-S n)⁺ ∈ A).
```

This file describes `U` in two ways.

* **Reversal.** Reversing the first `n` increments turns the event that `n` is a record into the
  event that `S 1, …, S n` all lie outside `allowed weak`, and keeps `S n`. Negating the
  increments, the depth `-S n` at a record time `n` has the law of the walk with reflected
  increments, killed on leaving the other half-line `allowed (!weak)`. Thus `U` is the sum of the
  killed endpoint measures of the reflected walk, which is how it enters the harmonicity of the
  renewal function and the Green measure of the killed walk.
* **Ladder epochs.** The record times are exactly the finite descending ladder epochs, and the
  depth at the `k`-th record is the ladder depth `H k`. Hence `U A = ∑ k, P(H k ∈ A)` once the
  epochs are almost surely finite, and since `H k` is a sum of `k` independent copies of the first
  depth `H 1`, the record measure is the renewal measure of the law `F` of `H 1`, including the
  unit mass of its zeroth convolution power. For centered increments of finite positive variance
  `F {0} < 1`, so `U` is finite on bounded sets.

The record measure for an ascending ladder is the record measure of the reflected increments, so
it has no separate definition.

## Main declarations

* `TauCeti.Probability.RandomWalk.record`: the event that `n` is a descending record time.
* `TauCeti.Probability.RandomWalk.reversePrefix_mem_record_iff`: the reversal identity for paths.
* `TauCeti.Probability.RandomWalk.shift_mem_record_iff`: the records of the walk after its first
  step.
* `TauCeti.Probability.RandomWalk.mem_record_iff_exists_ladderTime_eq`: the record times are the
  finite ladder epochs.
* `TauCeti.Probability.RandomWalk.position_nonpos_of_mem_record`,
  `TauCeti.Probability.RandomWalk.record_inter_preimage_position_zero_left_allowed_eq_empty`: at a
  record time the walk is at or below zero, and at a positive record time it is outside the
  allowed half-line.
* `MeasureTheory.Measure.map_restrict_record_eq_killedWalk`: the depth at a record time has the
  law of the reflected killed walk.
* `MeasureTheory.Measure.recordMeasure`: the record measure, and
  `MeasureTheory.Measure.recordMeasure_eq_sum_killedWalk`, its reversal form.
* `MeasureTheory.Measure.recordMeasure_apply_eq_tsum_ladderDepth`: for any increment law, `U A`
  is the sum over `k` of the probabilities that the `k`-th epoch is finite with depth in `A`.
* `MeasureTheory.Measure.recordMeasure_eq_renewalMeasure`: `U` is the renewal measure of `F`,
  by `TauCeti.Probability.RandomWalk.hasLaw_ladderDepth`, the law `F^{∗k}` of the `k`-th depth.
* `MeasureTheory.Measure.recordMeasure_true_eq_inv_smul`: if the first strict descent is
  almost surely finite, allowing ties scales the record measure by the reciprocal probability
  of a positive first weak depth.
* `MeasureTheory.Measure.CenteredFiniteVariance.isLocallyFiniteMeasure_recordMeasure`: for
  centered increments of finite positive variance, `U` is locally finite.

## References

* F. Caravenna and L. Chaumont, *An invariance principle for random walk bridges conditioned to
  stay positive*, arXiv:1204.6148v2, Section 3.2, (3.5)–(3.12).
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta–Heyde norming for branching random
  walks under optimal assumptions*, arXiv:1902.05330v3, Appendix A.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, second
  edition, Wiley, 1971, Chapter XII.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.RandomWalk

variable {weak : Bool} {k n : ℕ} {x : ℝ} {w : ℕ → ℝ}

/-! ### Records -/

/-- The event that `n` is a descending record time of the walk started at zero: its displacement
from every earlier time is outside the allowed half-line. For `weak = false` this means
`S n < S j` for all `j < n` (a strict record), and for `weak = true` it means `S n ≤ S j` for all
`j < n` (a weak record). Time zero is a record. -/
def record (weak : Bool) (n : ℕ) : Set (ℕ → ℝ) :=
  {w | ∀ j < n, position 0 n w - position 0 j w ∉ allowed weak}

@[simp]
theorem mem_record : w ∈ record weak n ↔ ∀ j < n, position 0 n w - position 0 j w ∉ allowed weak :=
  Iff.rfl

@[simp]
theorem record_zero (weak : Bool) : record weak 0 = univ := by
  ext w
  simp

/-- Time zero is a record, at which the walk is at its start. -/
theorem record_zero_inter_preimage_position_allowed_eq_univ (hx : x ∈ allowed weak) :
    record weak 0 ∩ position x 0 ⁻¹' allowed weak = univ := by
  ext w
  simp [hx]

/-- At a positive record time the walk started at zero is outside the allowed half-line. -/
theorem record_inter_preimage_position_zero_left_allowed_eq_empty (hn : 0 < n) :
    record weak n ∩ position 0 n ⁻¹' allowed weak = ∅ := by
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  intro hw
  simpa using mem_record.1 hw 0 hn

theorem measurableSet_record (weak : Bool) (n : ℕ) : MeasurableSet (record weak n) := by
  simp only [record, ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    ((measurable_position_right 0 n).sub (measurable_position_right 0 j))
      (measurableSet_allowed weak).compl

/-- **Reversal of records.** After reversing the first `n` increments, `n` is a record time
exactly when the original walk is outside the allowed half-line at each of the times `1, …, n`. -/
theorem reversePrefix_mem_record_iff :
    n.reversePrefix w ∈ record weak n ↔ ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak := by
  have key (j : ℕ) (hj : j ≤ n) : position 0 n (n.reversePrefix w) -
      position 0 j (n.reversePrefix w) = position 0 (n - j) w := by
    rw [position_reversePrefix 0 le_rfl, position_reversePrefix 0 hj, Nat.sub_self,
      position_zero]
    ring
  constructor
  · intro h j hj
    have := h (n - j) (by grind)
    rwa [key _ (Nat.sub_le n j), Nat.sub_sub_self hj.2] at this
  · intro h j hj
    rw [key j hj.le]
    exact h (n - j) ⟨by omega, Nat.sub_le n j⟩

/-- Time `n` is a record of the walk after the first step exactly when the displacements of the
original walk to time `n + 1` from the times `1, …, n` are not allowed. -/
theorem shift_mem_record_iff : (fun i ↦ w (i + 1)) ∈ record weak n ↔
    ∀ j ∈ Icc 1 n, position 0 (n + 1) w - position 0 j w ∉ allowed weak := by
  have hpos (j : ℕ) : position 0 (j + 1) w = w 0 + position 0 j (fun i ↦ w (i + 1)) := by
    rw [← position_succ', zero_add, position_eq_add_position_zero_left]
  have hIcc : Icc 1 n = (· + 1) '' Ico 0 n := by
    rw [image_add_const_Ico, zero_add, Ico_add_one_right_eq_Icc]
  rw [hIcc, forall_mem_image]
  simp [hpos]

/-- A finite ladder epoch is a record time. -/
theorem mem_record_of_ladderTime_eq (h : ladderTime weak k w = n) : w ∈ record weak n := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa [eq_comm] using h
    simp
  | succ k ih =>
    obtain ⟨m, hm, hmn, hS, hbetween⟩ := ladderTime_succ_eq_natCast_iff.1 h
    intro j hj
    rcases lt_trichotomy j m with hjm | rfl | hjm
    · -- Before the previous epoch, add the two displacements outside the allowed half-line.
      have := add_notMem_allowed hS (ih hm j hjm)
      rwa [sub_add_sub_cancel] at this
    · exact hS
    · -- Between the two epochs the walk has not left the allowed half-line since time `m`.
      have := sub_notMem_allowed hS (hbetween j ⟨hjm, hj⟩)
      rwa [sub_sub_sub_cancel_right] at this

/-- **Records are ladder epochs.** A time is a descending record time exactly when it is one of
the descending ladder epochs, of the same kind. -/
theorem mem_record_iff_exists_ladderTime_eq :
    w ∈ record weak n ↔ ∃ k, ladderTime weak k w = n := by
  refine ⟨fun hrec ↦ ?_, fun ⟨k, hk⟩ ↦ mem_record_of_ladderTime_eq hk⟩
  obtain ⟨k, hle, hnext⟩ := exists_ladderTime_le_and_lt_succ weak n w
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast (ne_top_of_le_ne_top (WithTop.natCast_ne_top n) hle)
  refine ⟨k, ?_⟩
  rw [hm, Nat.cast_le] at hle
  rcases hle.lt_or_eq with hlt | rfl
  · -- Otherwise the record at `n` would be an epoch after `T k = m` at the latest at `n`.
    exact absurd (ladderTime_succ_le_natCast_iff.2 ⟨m, hm, n, ⟨hlt, le_rfl⟩, hrec m hlt⟩)
      (not_le.2 hnext)
  · exact hm

/-- The walk started at zero is at or below zero at each record time. -/
theorem position_nonpos_of_mem_record (hw : w ∈ record weak n) : position 0 n w ≤ 0 :=
  (mem_record_iff_exists_ladderTime_eq.1 hw).elim fun _ hk ↦ position_nonpos_of_ladderTime_eq hk

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ} {weak : Bool}

/-! ### The record measure and reversal -/

variable (μ) in
/-- **Record reversal.** The endpoint on a descending record has the same subprobability law
as the endpoint on paths staying in the complementary half-line. The equality of outer
measures holds for every endpoint set `A`. -/
theorem measure_record_inter_preimage_position (weak : Bool) (n : ℕ) (A : Set ℝ) :
    infinitePi (fun _ : ℕ ↦ μ) (record weak n ∩ position 0 n ⁻¹' A) =
      infinitePi (fun _ : ℕ ↦ μ)
        {w | (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak) ∧ position 0 n w ∈ A} := by
  have hp := TauCeti.measurePreserving_reversePrefix μ n
  let e := MeasurableEquiv.ofInvolutive _ n.reversePrefix_reversePrefix hp.measurable
  rw [← hp.measure_preimage_emb e.measurableEmbedding]
  congr 1
  ext w
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, reversePrefix_mem_record_iff,
    position_reversePrefix 0 le_rfl]
  simp

/-- **Reversal for records.** The depth `-S n` of the walk on the event that `n` is a descending
record time has the law of the endpoint of the walk with reflected increments started at zero and
killed on leaving the other half-line `allowed (!weak)`. -/
theorem map_restrict_record_eq_killedWalk (weak : Bool) (n : ℕ) :
    ((infinitePi fun _ : ℕ ↦ μ).restrict (record weak n)).map (fun w ↦ -position 0 n w) =
      μ.neg.killedWalk (!weak) 0 n := by
  have hf : Measurable fun w : ℕ → ℝ ↦ -position 0 n w := (measurable_position_right 0 n).neg
  -- Reverse the first `n` increments.
  have hrev : ((infinitePi fun _ : ℕ ↦ μ).restrict (record weak n)).map
      (fun w ↦ -position 0 n w) = ((infinitePi fun _ : ℕ ↦ μ).restrict
        {w | ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak}).map (fun w ↦ -position 0 n w) := by
    ext A hA
    rw [map_apply hf hA, map_apply hf hA, restrict_apply (hf hA), restrict_apply (hf hA),
      inter_comm, inter_comm _ {w | ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak}]
    exact measure_record_inter_preimage_position μ weak n ((-·) ⁻¹' A)
  -- Negate the increments.
  have hneg : infinitePi (fun _ : ℕ ↦ μ.neg) =
      (infinitePi fun _ : ℕ ↦ μ).map fun w i ↦ -w i := by
    simp_rw [neg_def]
    exact (TauCeti.MeasureTheory.Measure.infinitePi_map_pi' (fun _ : ℕ ↦ μ)
      fun _ ↦ measurable_neg).symm
  rw [hrev, killedWalk_def, hneg, restrict_map (by fun_prop) (measurableSet_survives _ _ _),
    map_map (measurable_position_right 0 n) (by fun_prop)]
  have hset : (fun w i ↦ -w i) ⁻¹' survives (!weak) 0 n =
      {w | ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak} := by
    ext w
    simpa using neg_mem_survives_not_iff (x := 0)
  have hpos : position 0 n ∘ (fun w i ↦ -w i) = fun w ↦ -position 0 n w := by
    ext w
    have h := position_neg 0 n w
    rwa [neg_zero] at h
  rw [hset, hpos]

variable (μ) in
/-- The descending record measure of the walk with increment law `μ`: the sum over the record
times `n`, including time zero, of the law of the depth `(-S n)⁺` restricted to the event that `n`
is a record time. It counts the records by their depth. -/
def recordMeasure (weak : Bool) : Measure ℝ≥0 :=
  Measure.sum fun n ↦ ((infinitePi fun _ : ℕ ↦ μ).restrict (record weak n)).map
    fun w ↦ (-position 0 n w).toNNReal

theorem recordMeasure_def (weak : Bool) :
    μ.recordMeasure weak = Measure.sum fun n ↦
      ((infinitePi fun _ : ℕ ↦ μ).restrict (record weak n)).map
        fun w ↦ (-position 0 n w).toNNReal :=
  (rfl)

variable (μ) in
/-- The record measure of any increment law is s-finite: it is a sum of finite measures. -/
instance sfinite_recordMeasure (weak : Bool) : SFinite (μ.recordMeasure weak) := by
  rw [recordMeasure_def]
  infer_instance

theorem recordMeasure_apply (weak : Bool) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    μ.recordMeasure weak A = ∑' n, infinitePi (fun _ : ℕ ↦ μ)
      (record weak n ∩ {w | (-position 0 n w).toNNReal ∈ A}) := by
  have hf (n : ℕ) : Measurable fun w : ℕ → ℝ ↦ (-position 0 n w).toNNReal :=
    (measurable_position_right 0 n).neg.real_toNNReal
  rw [recordMeasure_def, Measure.sum_apply _ hA]
  refine tsum_congr fun n ↦ ?_
  rw [map_apply (hf n) hA, restrict_apply (hf n hA), inter_comm]
  rfl

/-- **The record measure by reversal.** The record measure is the sum over `n` of the killed
endpoint measures after `n` steps of the walk with reflected increments started at zero, killed
on leaving the half-line `allowed (!weak)`. -/
theorem recordMeasure_eq_sum_killedWalk (weak : Bool) :
    μ.recordMeasure weak =
      Measure.sum fun n ↦ (μ.neg.killedWalk (!weak) 0 n).map Real.toNNReal := by
  rw [recordMeasure_def]
  congr 1
  funext n
  have hf : Measurable fun w : ℕ → ℝ ↦ -position 0 n w := (measurable_position_right 0 n).neg
  rw [← map_restrict_record_eq_killedWalk]
  exact (map_map measurable_real_toNNReal hf).symm

/-! ### The record measure and the ladder epochs -/

/-- The records with depth in `A` are the finite ladder epochs with depth in `A`. -/
private theorem record_inter_eq_iUnion_ladderTime (n : ℕ) (A : Set ℝ≥0) :
    record weak n ∩ {w | (-position 0 n w).toNNReal ∈ A} =
      ⋃ k, {w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' A := by
  ext w
  simp only [mem_inter_iff, mem_record_iff_exists_ladderTime_eq, mem_iUnion, mem_ofPred_eq,
    mem_preimage]
  constructor
  · rintro ⟨⟨k, hk⟩, hA⟩
    exact ⟨k, hk, by rwa [ladderDepth_of_eq_natCast hk]⟩
  · rintro ⟨k, hk, hA⟩
    exact ⟨⟨k, hk⟩, by rwa [← ladderDepth_of_eq_natCast hk]⟩

/-- **The record measure by ladder epochs.** For any increment law, the record measure of a set
`A` is the sum over `k` of the probabilities that the `k`-th descending ladder epoch is finite
with depth in `A`. -/
theorem recordMeasure_apply_eq_tsum_ladderDepth (weak : Bool) (A : Set ℝ≥0) :
    μ.recordMeasure weak A = ∑' k, infinitePi (fun _ : ℕ ↦ μ)
      ({w | ladderTime weak k w ≠ ⊤} ∩ ladderDepth weak k ⁻¹' A) := by
  -- Compare measures on measurable sets, then evaluate the sum on the arbitrary set `A`.
  let ν := Measure.sum fun k ↦
    ((infinitePi fun _ : ℕ ↦ μ).restrict {w | ladderTime weak k w ≠ ⊤}).map (ladderDepth weak k)
  have hν (B : Set ℝ≥0) : ν B = ∑' k, infinitePi (fun _ : ℕ ↦ μ)
      ({w | ladderTime weak k w ≠ ⊤} ∩ ladderDepth weak k ⁻¹' B) := by
    unfold ν
    rw [sum_apply_of_countable]
    exact tsum_congr fun k ↦ map_restrict_apply_of_standardBorelSpace _
      (measurable_ladderDepth weak k).aemeasurable
      (measurable_ladderTime weak k (measurableSet_singleton ⊤).compl).nullMeasurableSet B
  suffices h : μ.recordMeasure weak = ν by rw [h, hν]
  ext B hB
  rw [hν]
  have hmeas (k n : ℕ) : MeasurableSet
      ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' B) :=
    (measurable_ladderTime weak k (measurableSet_singleton _)).inter
      (measurable_ladderDepth weak k hB)
  -- Group the records by the index of the epoch, and the finite epochs by their time.
  calc μ.recordMeasure weak B
      = ∑' (n : ℕ) (k : ℕ), infinitePi (fun _ : ℕ ↦ μ)
          ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' B) := by
        rw [recordMeasure_apply weak hB]
        refine tsum_congr fun n ↦ ?_
        rw [record_inter_eq_iUnion_ladderTime, measure_iUnion ?_ fun k ↦ hmeas k n]
        -- Two epochs at the same finite time are the same epoch.
        intro k l hkl
        rw [Function.onFun, Set.disjoint_left]
        rintro w ⟨hk, -⟩ ⟨hl, -⟩
        have hk : ladderTime weak k w = n := hk
        have hl : ladderTime weak l w = n := hl
        exact hkl ((ladderTime_inj (hk ▸ WithTop.natCast_ne_top n)).1 (hk.trans hl.symm))
    _ = ∑' k, ∑' n : ℕ, infinitePi (fun _ : ℕ ↦ μ)
          ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' B) := tsum_comm
    _ = _ := tsum_congr fun k ↦
      (measure_ne_top_inter_eq_tsum (τ := ladderTime weak k)
        (fun i ↦ measurable_ladderTime weak k (measurableSet_singleton (i : WithTop ℕ)))
        (ladderDepth weak k ⁻¹' B)).symm

/-! ### The record measure as a renewal measure -/

/-- When the first ladder epoch is almost surely finite, the record measure is the sum
of the laws of the ladder depths, including depth zero at time zero. -/
theorem recordMeasure_apply_eq_tsum
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤)
    (A : Set ℝ≥0) :
    μ.recordMeasure weak A =
      ∑' k, infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak k ⁻¹' A) := by
  rw [recordMeasure_apply_eq_tsum_ladderDepth weak A]
  by_cases hμ : IsProbabilityMeasure μ
  · exact tsum_congr fun k ↦ measure_inter_eq_of_ae
      ((ae_forall_ladderTime_ne_top hfin).mono fun _ hw ↦ hw k)
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]

/-- **The record measure is a renewal measure.** If the first descending ladder epoch is almost
surely finite, the record measure is the renewal measure `∑ k, F^{∗k}` of the law `F` of the first
ladder depth, including the unit mass at zero of `F^{∗0}`. -/
theorem recordMeasure_eq_renewalMeasure [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) :
    μ.recordMeasure weak =
      ((infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1)).renewalMeasure := by
  ext A hA
  rw [recordMeasure_apply_eq_tsum hfin A, renewalMeasure_apply]
  refine tsum_congr fun k ↦ ?_
  rw [← (hasLaw_ladderDepth hfin k).map_eq, map_apply (measurable_ladderDepth weak k) hA]

/-- **Weak and strict record measures.** When the walk eventually goes strictly below zero
almost surely, allowing ties multiplies its record measure by the reciprocal probability
of a positive first weak depth. -/
theorem recordMeasure_true_eq_inv_smul
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime false 1 w ≠ ⊤) :
    μ.recordMeasure true = (μ.ladderDepthLaw true {0}ᶜ)⁻¹ • μ.recordMeasure false := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [recordMeasure_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  have hw : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime true 1 w ≠ ⊤ := by
    filter_upwards [hfin] with w hw
    refine ne_top_of_le_ne_top hw ?_
    rw [ladderTime_one, ladderTime_one]
    exact Function.hittingAfter_set_antitone _ _ (compl_subset_compl.mpr (by simp))
  have hneg := measure_Iio_pos_of_frequently_ae_ladderTime_false_one_ne_top hfin.frequently
  have h : μ.ladderDepthLaw true {0} < 1 := by
    rw [ladderDepthLaw_def]
    exact map_ladderDepth_one_singleton_zero_lt_one hneg
  rw [recordMeasure_eq_renewalMeasure hw, recordMeasure_eq_renewalMeasure hfin,
    ← ladderDepthLaw_def, ← ladderDepthLaw_def,
    renewalMeasure_eq_inv_smul_cond_compl_zero h, cond_ladderDepthLaw_true_compl_zero hw h]

namespace CenteredFiniteVariance

/-- **The record measure is a renewal measure.** For centered increments of finite positive
variance, the record measure is the renewal measure of the law of the first ladder depth. -/
theorem recordMeasure_eq_renewalMeasure [IsProbabilityMeasure μ]
    (h : μ.CenteredFiniteVariance) (weak : Bool) :
    μ.recordMeasure weak =
      ((infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1)).renewalMeasure :=
  Measure.recordMeasure_eq_renewalMeasure ((h.ae_forall_ladderTime_ne_top weak).mono
    fun _ hw ↦ hw 1)

/-- For centered increments of finite positive variance, the record measure is finite on bounded
sets of depths. -/
theorem isLocallyFiniteMeasure_recordMeasure (h : μ.CenteredFiniteVariance) (weak : Bool) :
    IsLocallyFiniteMeasure (μ.recordMeasure weak) := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · rw [recordMeasure_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
    simp only [restrict_zero, Measure.map_zero, Measure.sum_zero]
    infer_instance
  rw [h.recordMeasure_eq_renewalMeasure weak]
  exact isLocallyFiniteMeasure_renewalMeasure _
    (map_ladderDepth_one_singleton_zero_lt_one h.measure_Iio_pos)

end CenteredFiniteVariance

end MeasureTheory.Measure
