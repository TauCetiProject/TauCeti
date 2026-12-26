/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Ladder
public import TauCeti.Probability.Renewal.Measure
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.ProductMeasure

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
* `TauCeti.Probability.RandomWalk.mem_record_iff_exists_ladderTime_eq`: the record times are the
  finite ladder epochs.
* `MeasureTheory.Measure.map_restrict_record_eq_killedWalk`: the depth at a record time has the
  law of the reflected killed walk.
* `MeasureTheory.Measure.recordMeasure`: the record measure, and
  `MeasureTheory.Measure.recordMeasure_eq_sum_killedWalk`, its reversal form.
* `MeasureTheory.Measure.recordMeasure_apply_eq_tsum_ladderDepth`: for any increment law, `U A`
  is the sum over `k` of the probabilities that the `k`-th epoch is finite with depth in `A`.
* `MeasureTheory.Measure.hasLaw_ladderDepth`: the `k`-th depth has law `F^{∗k}`.
* `MeasureTheory.Measure.recordMeasure_eq_renewalMeasure`: `U` is the renewal measure of `F`.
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

variable {weak : Bool} {k n : ℕ} {w : ℕ → ℝ}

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

/-- Negating the increments, the walk survives `n` steps from zero under the other test exactly
when the original walk is outside the allowed half-line at each of the times `1, …, n`. -/
theorem neg_mem_survives_not_iff :
    (fun i ↦ -w i) ∈ survives (!weak) 0 n ↔ ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak := by
  simp only [mem_survives]
  refine forall₂_congr fun j _ ↦ ?_
  have h := position_neg 0 j w
  rw [neg_zero] at h
  rw [h, neg_mem_allowed_not]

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
  classical
  refine ⟨fun hrec ↦ ?_, fun ⟨k, hk⟩ ↦ mem_record_of_ladderTime_eq hk⟩
  -- Take the last epoch `T k` not later than `n`; it exists since `T (n + 1)` is later.
  have hex : ∃ k, (n : WithTop ℕ) < ladderTime weak (k + 1) w :=
    ⟨n, (WithTop.coe_lt_coe.2 n.lt_succ_self).trans_le (natCast_le_ladderTime weak (n + 1) w)⟩
  obtain ⟨k, hnext, hmin⟩ : ∃ k, (n : WithTop ℕ) < ladderTime weak (k + 1) w ∧
      ∀ k' < k, ¬ (n : WithTop ℕ) < ladderTime weak (k' + 1) w :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h ↦ Nat.find_min hex h⟩
  have hle : ladderTime weak k w ≤ n := by
    cases k with
    | zero => simp
    | succ k' => exact not_lt.1 (hmin k' k'.lt_succ_self)
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast (ne_top_of_le_ne_top (WithTop.natCast_ne_top n) hle)
  refine ⟨k, ?_⟩
  rw [hm, Nat.cast_le] at hle
  rcases hle.lt_or_eq with hlt | rfl
  · -- Otherwise the record at `n` would be an epoch after `T k = m` at the latest at `n`.
    exact absurd (ladderTime_succ_le_natCast_iff.2 ⟨m, hm, n, ⟨hlt, le_rfl⟩, hrec m hlt⟩)
      (not_le.2 hnext)
  · exact hm

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure

open TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ} {weak : Bool}

/-! ### The record measure and reversal -/

/-- **Reversal for records.** The depth `-S n` of the walk on the event that `n` is a descending
record time has the law of the endpoint of the walk with reflected increments started at zero and
killed on leaving the other half-line `allowed (!weak)`. -/
theorem map_restrict_record_eq_killedWalk (weak : Bool) (n : ℕ) :
    ((infinitePi fun _ : ℕ ↦ μ).restrict (record weak n)).map (fun w ↦ -position 0 n w) =
      μ.neg.killedWalk (!weak) 0 n := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · have hμ' : ¬ IsProbabilityMeasure μ.neg := fun h ↦ hμ ⟨by
      simpa [neg_def, map_apply measurable_neg MeasurableSet.univ] using h.measure_univ⟩
    rw [killedWalk_def, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0),
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ.neg) fun h ↦ hμ' (h 0)]
    simp
  have hf : Measurable fun w : ℕ → ℝ ↦ -position 0 n w := (measurable_position_right 0 n).neg
  -- Reverse the first `n` increments.
  have hrev : ((infinitePi fun _ : ℕ ↦ μ).restrict (record weak n)).map
      (fun w ↦ -position 0 n w) = ((infinitePi fun _ : ℕ ↦ μ).restrict
        {w | ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak}).map (fun w ↦ -position 0 n w) := by
    conv_lhs => rw [← (TauCeti.measurePreserving_reversePrefix μ n).map_eq]
    rw [restrict_map (TauCeti.measurable_reversePrefix n) (measurableSet_record weak n),
      map_map hf (TauCeti.measurable_reversePrefix n)]
    have hset : n.reversePrefix ⁻¹' record weak n =
        {w | ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak} := by
      ext w
      exact reversePrefix_mem_record_iff
    have hpos : (fun w : ℕ → ℝ ↦ -position 0 n w) ∘ n.reversePrefix =
        fun w ↦ -position 0 n w := by
      ext w
      simp [position_reversePrefix 0 le_rfl]
    rw [hset, hpos]
  -- Negate the increments.
  have hneg : infinitePi (fun _ : ℕ ↦ μ.neg) =
      (infinitePi fun _ : ℕ ↦ μ).map fun w i ↦ -w i := by
    simp_rw [neg_def]
    exact (infinitePi_map_pi (fun _ ↦ μ) fun _ ↦ measurable_neg).symm
  rw [hrev, killedWalk_def, hneg, restrict_map (by fun_prop) (measurableSet_survives _ _ _),
    map_map (measurable_position_right 0 n) (by fun_prop)]
  have hset : (fun w i ↦ -w i) ⁻¹' survives (!weak) 0 n =
      {w | ∀ j ∈ Icc 1 n, position 0 j w ∉ allowed weak} := by
    ext w
    exact neg_mem_survives_not_iff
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
theorem recordMeasure_apply_eq_tsum_ladderDepth (weak : Bool) {A : Set ℝ≥0}
    (hA : MeasurableSet A) :
    μ.recordMeasure weak A = ∑' k, infinitePi (fun _ : ℕ ↦ μ)
      ({w | ladderTime weak k w ≠ ⊤} ∩ ladderDepth weak k ⁻¹' A) := by
  have hmeas (k n : ℕ) : MeasurableSet
      ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' A) :=
    (measurable_ladderTime weak k (measurableSet_singleton _)).inter
      (measurable_ladderDepth weak k hA)
  -- Group the records by the index of the epoch, and the finite epochs by their time.
  have hfin (k : ℕ) : {w | ladderTime weak k w ≠ ⊤} ∩ ladderDepth weak k ⁻¹' A =
      ⋃ n : ℕ, {w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' A := by
    ext w
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨h, hA⟩
      obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast h
      exact ⟨n, hn, hA⟩
    · rintro ⟨n, hn, hA⟩
      exact ⟨hn ▸ WithTop.natCast_ne_top n, hA⟩
  calc μ.recordMeasure weak A
      = ∑' (n : ℕ) (k : ℕ), infinitePi (fun _ : ℕ ↦ μ)
          ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' A) := by
        rw [recordMeasure_apply weak hA]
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
          ({w | ladderTime weak k w = n} ∩ ladderDepth weak k ⁻¹' A) := tsum_comm
    _ = _ := by
        refine tsum_congr fun k ↦ ?_
        rw [hfin, measure_iUnion ?_ (hmeas k)]
        intro n m hnm
        rw [Function.onFun, Set.disjoint_left]
        rintro w ⟨hn, -⟩ ⟨hm, -⟩
        have hn : ladderTime weak k w = n := hn
        have hm : ladderTime weak k w = m := hm
        exact hnm (by exact_mod_cast hn.symm.trans hm)

/-! ### The record measure as a renewal measure -/

/-- If negative increments have positive probability, the first descending ladder depth is not
almost surely zero: a negative first increment is a ladder epoch of positive depth. -/
theorem map_ladderDepth_one_singleton_zero_lt_one (h : 0 < μ (Iio 0)) :
    (infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1) {0} < 1 := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  have hsub : ladderDepth weak 1 ⁻¹' {0} ⊆ ((fun w : ℕ → ℝ ↦ w 0) ⁻¹' Iio 0)ᶜ := by
    intro w hw hneg
    have hneg : w 0 < 0 := hneg
    have hpos : position 0 1 w = w 0 := by simp [position_succ]
    have hout : w 0 ∉ allowed weak := by cases weak <;> simp [hneg.le, hneg.not_ge]
    have h1 : ladderTime weak 1 w = (1 : ℕ) :=
      ladderTime_succ_eq_natCast_iff.2 ⟨0, by simp, zero_lt_one, by simpa [hpos] using hout,
        fun j hj ↦ absurd hj.2 (by have := hj.1; omega)⟩
    have hdepth := ladderDepth_of_eq_natCast h1
    rw [show ladderDepth weak 1 w = 0 from hw, hpos, eq_comm, Real.toNNReal_eq_zero] at hdepth
    linarith
  have hneg : infinitePi (fun _ : ℕ ↦ μ) ((fun w : ℕ → ℝ ↦ w 0) ⁻¹' Iio 0) = μ (Iio 0) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).measure_preimage
      measurableSet_Iio.nullMeasurableSet
  rw [map_apply (measurable_ladderDepth weak 1) (measurableSet_singleton 0)]
  calc infinitePi (fun _ : ℕ ↦ μ) (ladderDepth weak 1 ⁻¹' {0})
      _ ≤ infinitePi (fun _ : ℕ ↦ μ) ((fun w : ℕ → ℝ ↦ w 0) ⁻¹' Iio 0)ᶜ := measure_mono hsub
      _ = 1 - μ (Iio 0) := by
        rw [prob_compl_eq_one_sub (measurable_pi_apply 0 measurableSet_Iio), hneg]
      _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h.ne'

/-- Almost surely, the `k`-th ladder depth is the sum of the first `k` depth increments. -/
private theorem ladderDepth_ae_eq_arrival [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    ladderDepth weak k =ᵐ[infinitePi fun _ : ℕ ↦ μ]
      TauCeti.Probability.arrival (fun i w ↦ (ladderIncrement weak i w).2) k := by
  filter_upwards [ae_forall_ladderTime_ne_top hfin] with w hw
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.Probability.arrival_succ, ← ih, ladderDepth_add_snd_ladderIncrement (hw (k + 1))]

/-- **The ladder depths form a renewal process.** If the first descending ladder epoch is almost
surely finite, the `k`-th ladder depth has the law of the sum of `k` independent copies of the
first depth: the `k`-th convolution power of the law of the first depth. -/
theorem hasLaw_ladderDepth [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    HasLaw (ladderDepth weak k)
      (((infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1)).convolutionPower k)
      (infinitePi fun _ : ℕ ↦ μ) := by
  have hindep : iIndepFun (fun i w ↦ (ladderIncrement weak i w).2)
      (infinitePi fun _ : ℕ ↦ μ) :=
    (iIndepFun_ladderIncrement hfin).comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hid (i : ℕ) : IdentDistrib (fun w ↦ (ladderIncrement weak i w).2)
      (fun w ↦ (ladderIncrement weak 0 w).2) (infinitePi fun _ : ℕ ↦ μ)
      (infinitePi fun _ : ℕ ↦ μ) :=
    (identDistrib_ladderIncrement hfin i).comp measurable_snd
  have h := TauCeti.Probability.hasLaw_arrival hindep hid k
  simp only [ladderIncrement_zero] at h
  exact h.congr (ladderDepth_ae_eq_arrival hfin k)

/-- **The record measure is a renewal measure.** If the first descending ladder epoch is almost
surely finite, the record measure is the renewal measure `∑ k, F^{∗k}` of the law `F` of the first
ladder depth, including the unit mass at zero of `F^{∗0}`. -/
theorem recordMeasure_eq_renewalMeasure [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) :
    μ.recordMeasure weak =
      ((infinitePi fun _ : ℕ ↦ μ).map (ladderDepth weak 1)).renewalMeasure := by
  ext A hA
  rw [recordMeasure_apply_eq_tsum_ladderDepth weak hA, renewalMeasure_apply]
  refine tsum_congr fun k ↦ ?_
  have hnull : infinitePi (fun _ : ℕ ↦ μ) {w | ladderTime weak k w ≠ ⊤}ᶜ = 0 := by
    simpa [compl_ofPred] using ae_iff.1 ((ae_forall_ladderTime_ne_top hfin).mono fun w hw ↦ hw k)
  rw [inter_comm, measure_inter_conull hnull, ← (hasLaw_ladderDepth hfin k).map_eq,
    map_apply (measurable_ladderDepth weak k) hA]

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
  have hneg : 0 < μ (Iio 0) := by
    have : IsFiniteMeasure μ.neg := by
      rw [neg_def]
      infer_instance
    have hpos := h.neg.measure_Ioi_pos
    rw [neg_def, map_apply measurable_neg measurableSet_Ioi] at hpos
    convert hpos using 2
    ext x
    simp
  rw [h.recordMeasure_eq_renewalMeasure weak]
  exact isLocallyFiniteMeasure_renewalMeasure _ (map_ladderDepth_one_singleton_zero_lt_one hneg)

end CenteredFiniteVariance

end MeasureTheory.Measure
