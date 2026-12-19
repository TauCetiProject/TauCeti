/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Simple
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.RandomWalk.Ballot
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# The time a random walk spends positive

For a walk with steps `ξ` and position `S k = partialSum ξ k`, the time spent positive up to time
`n`, `timePositive ξ n ω`, is the number of `k ∈ {1, ..., n}` with `S (k - 1) + S k > 0`. For a
walk with steps `±1` this says that the segment from `(k - 1, S (k - 1))` to `(k, S k)` lies in the
closed upper half-plane, so a segment that touches the axis from above counts as positive time.

The main theorem is the second arcsine law of the simple random walk, in its discrete form:

  `P(timePositive ξ (2 * n) = 2 * k) = u (2 * k) * u (2 * (n - k))` for `k ≤ n`,

where `u (2 * j) = P(S (2 * j) = 0) = C(2 * j, j) / 4 ^ j`. By Durrett's Lemma 4.9.4 the last
zero up to time `2 * n` has the same law, the discrete arcsine law; its rescaling converges to the
arcsine distribution.

## Main statements

* `TauCeti.Probability.timePositive`: the time spent positive up to a given time.
* `TauCeti.Probability.timePositive_succ`, `TauCeti.Probability.timePositive_eq_self_iff`,
  `TauCeti.Probability.timePositive_eq_zero_iff`: the recursion in the horizon and the walks that
  spend all or none of their time positive.
* `TauCeti.Probability.timePositive_eq_self_of_forall_pos`,
  `TauCeti.Probability.timePositive_eq_zero_of_forall_neg`: a walk that stays positive spends all
  of its time positive, and a walk that stays negative spends none.
* `TauCeti.Probability.measurable_timePositive`, `TauCeti.Probability.aemeasurable_timePositive`,
  `TauCeti.Probability.IsSimpleRandomWalk.aemeasurable_timePositive`: measurability of the time
  spent positive.
* `TauCeti.Probability.timePositive_add_of_partialSum_eq_zero`: after a zero at time `a`, the
  time spent positive adds up over the walk before time `a` and the walk started afresh at
  time `a`.
* `TauCeti.Probability.IsSimpleRandomWalk.measure_timePositive_eq`: the law of the time a simple
  random walk spends positive.

## Implementation notes

The proof follows Durrett's induction on `n`. Split the paths at their first return to `0` before
time `2 * n`. The first return is at an even time `2 * m + 2`, and the first excursion is either
positive, contributing `2 * m + 2` to the time spent positive, or negative, contributing nothing.
The walk started afresh at the first return is again a simple random walk, independent of the
first excursion, so the induction hypothesis applies to it. With `g m` the probability of a
positive excursion of length `2 * m + 2`, the recursion closes by the renewal identity
`u (2 * j) = 2 * ∑ m < j, g m * u (2 * (j - m - 1))` for `j ≥ 1`, which comes from the same
decomposition applied to the event `S (2 * j) = 0`. Paths that do not return before time `2 * n`
stay positive or stay negative, each with probability `u (2 * n) / 2`, by
`TauCeti.Probability.IsSimpleRandomWalk.two_mul_measure_forall_pos_eq`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorem 4.9.6.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

section Defs

variable {Ω β : Type*} [AddCommMonoid β] [LT β] [DecidableLT β] {ξ : ℕ → Ω → β} {n a : ℕ}
  {ω : Ω}

/-- The time spent positive up to time `n` by the walk with steps `ξ`: the number of
`k ∈ {1, ..., n}` with `partialSum ξ (k - 1) ω + partialSum ξ k ω > 0`. For a walk with steps `±1`
these are the segments from `(k - 1, S (k - 1))` to `(k, S k)` in the closed upper half-plane. -/
def timePositive (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) : ℕ :=
  ((Icc 1 n).filter fun k ↦ 0 < partialSum ξ (k - 1) ω + partialSum ξ k ω).card

/-- The defining count of `timePositive`. -/
theorem timePositive_def (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    timePositive ξ n ω =
      ((Icc 1 n).filter fun k ↦ 0 < partialSum ξ (k - 1) ω + partialSum ξ k ω).card := by
  rw [timePositive]

/-- The time spent positive up to time `n` is at most `n`. -/
theorem timePositive_le (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) : timePositive ξ n ω ≤ n :=
  (card_filter_le _ _).trans (by simp)

/-- The time spent positive up to time `0` is `0`. -/
@[simp]
theorem timePositive_zero (ξ : ℕ → Ω → β) (ω : Ω) : timePositive ξ 0 ω = 0 := by
  simp [timePositive_def]

/-- The time spent positive up to time `n + 1` adds the segment from time `n` to time `n + 1`
if it is positive. -/
theorem timePositive_succ (ξ : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    timePositive ξ (n + 1) ω = timePositive ξ n ω +
      if 0 < partialSum ξ n ω + partialSum ξ (n + 1) ω then 1 else 0 := by
  rw [timePositive_def, timePositive_def, ← insert_Icc_right_eq_Icc_add_one (by omega),
    filter_insert, Nat.add_sub_cancel]
  split_ifs
  · exact card_insert_of_notMem (by simp)
  · rfl

/-- The walk spends all of its time positive up to time `n` if and only if every segment up to
time `n` is positive. -/
theorem timePositive_eq_self_iff :
    timePositive ξ n ω = n ↔ ∀ k ∈ Icc 1 n, 0 < partialSum ξ (k - 1) ω + partialSum ξ k ω := by
  have hc : (Icc 1 n).card = n := by simp
  rw [timePositive_def]
  exact ⟨fun h ↦ card_filter_eq_iff.1 (h.trans hc.symm),
    fun h ↦ (card_filter_eq_iff.2 h).trans hc⟩

/-- The walk spends no time positive up to time `n` if and only if no segment up to time `n` is
positive. -/
theorem timePositive_eq_zero_iff :
    timePositive ξ n ω = 0 ↔ ∀ k ∈ Icc 1 n, ¬0 < partialSum ξ (k - 1) ω + partialSum ξ k ω := by
  rw [timePositive_def, card_filter_eq_zero_iff]

/-- The time spent positive up to time `n` depends only on the first `n` steps. -/
theorem timePositive_congr {Ω' : Type*} {ξ' : ℕ → Ω' → β} {ω' : Ω'}
    (h : ∀ i < n, ξ i ω = ξ' i ω') : timePositive ξ n ω = timePositive ξ' n ω' := by
  have hS (j : ℕ) (hj : j ≤ n) : partialSum ξ j ω = partialSum ξ' j ω' := by
    simp only [partialSum_apply]
    exact sum_congr rfl fun i hi ↦ h i (by rw [mem_range] at hi; omega)
  rw [timePositive_def, timePositive_def]
  congr 1
  refine filter_congr fun k hk ↦ ?_
  rw [mem_Icc] at hk
  rw [hS k hk.2, hS (k - 1) (by omega)]

/-- If the walk is at `0` at time `a`, its time spent positive up to time `a + m` is the time spent
positive up to time `a` plus that of the walk with the steps from time `a` on, up to time `m`. -/
theorem timePositive_add_of_partialSum_eq_zero (h : partialSum ξ a ω = 0) (m : ℕ) :
    timePositive ξ (a + m) ω = timePositive ξ a ω + timePositive (fun i ↦ ξ (a + i)) m ω := by
  have hshift (j : ℕ) : partialSum ξ (a + j) ω = partialSum (fun i ↦ ξ (a + i)) j ω := by
    rw [partialSum_add_eq_add_partialSum, h, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : partialSum ξ (a + m + 1) ω = partialSum (fun i ↦ ξ (a + i)) (m + 1) ω :=
      hshift (m + 1)
    rw [← add_assoc, timePositive_succ, ih, timePositive_succ, hshift m, hm, add_assoc]

end Defs

/-! ### Measurability -/

section Measurability

variable {Ω β : Type*} [MeasurableSpace Ω] [AddCommMonoid β] [LT β] [DecidableLT β]
  [MeasurableSpace β] [MeasurableAdd₂ β] {ξ : ℕ → Ω → β}

/-- The time spent positive by a walk with measurable steps is measurable, provided the positive
values form a measurable set. -/
theorem measurable_timePositive (hξ : ∀ i, Measurable (ξ i))
    (h0 : MeasurableSet {x : β | 0 < x}) (n : ℕ) : Measurable (timePositive ξ n) := by
  have h : timePositive ξ n = fun ω ↦
      ∑ k ∈ Icc 1 n, if 0 < partialSum ξ (k - 1) ω + partialSum ξ k ω then 1 else 0 :=
    funext fun ω ↦ by rw [timePositive_def, card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite
    (((measurable_partialSum fun i _ ↦ hξ i).add (measurable_partialSum fun i _ ↦ hξ i)) h0)
    measurable_const measurable_const

/-- The time spent positive by a walk with almost everywhere measurable steps is almost
everywhere measurable, provided the positive values form a measurable set. -/
theorem aemeasurable_timePositive {P : Measure Ω} (hξ : ∀ i, AEMeasurable (ξ i) P)
    (h0 : MeasurableSet {x : β | 0 < x}) (n : ℕ) : AEMeasurable (timePositive ξ n) P := by
  refine ⟨timePositive (fun i ↦ (hξ i).mk) n,
    measurable_timePositive (fun i ↦ (hξ i).measurable_mk) h0 n, ?_⟩
  filter_upwards [ae_all_iff.2 fun i ↦ (hξ i).ae_eq_mk] with ω hω
  exact timePositive_congr fun i _ ↦ hω i

end Measurability

/-! ### Paths that stay on one side -/

section OneSided

variable {Ω β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
  [DecidableLT β] {ξ : ℕ → Ω → β} {n : ℕ} {ω : Ω}

/-- A walk that is positive at times `1, ..., n` spends all of its time positive up to time
`n`. -/
theorem timePositive_eq_self_of_forall_pos (h : ∀ j ∈ Icc 1 n, 0 < partialSum ξ j ω) :
    timePositive ξ n ω = n := by
  refine timePositive_eq_self_iff.2 fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
  rcases eq_or_lt_of_le hk1 with rfl | hk1
  · simpa using h 1 hk
  · exact Left.add_pos' (h (k - 1) (mem_Icc.2 ⟨by omega, by omega⟩)) (h k hk)

/-- A walk that is negative at times `1, ..., n` spends no time positive up to time `n`. -/
theorem timePositive_eq_zero_of_forall_neg (h : ∀ j ∈ Icc 1 n, partialSum ξ j ω < 0) :
    timePositive ξ n ω = 0 := by
  refine timePositive_eq_zero_iff.2 fun k hk hpos ↦ lt_asymm hpos ?_
  obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
  rcases eq_or_lt_of_le hk1 with rfl | hk1
  · simpa using h 1 hk
  · exact Left.add_neg' (h (k - 1) (mem_Icc.2 ⟨by omega, by omega⟩)) (h k hk)

end OneSided

namespace IsSimpleRandomWalk

variable {Ω : Type*} {ξ : ℕ → Ω → ℤ}

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The time a simple random walk spends positive is almost everywhere measurable. -/
theorem aemeasurable_timePositive (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    AEMeasurable (timePositive ξ n) P :=
  Probability.aemeasurable_timePositive (fun i ↦ (h.hasLaw i).aemeasurable)
    (MeasurableSet.of_discrete (s := {x : ℤ | 0 < x})) n

/-! ### The decomposition at the first return to zero -/

/-- Splitting an event according to the first zero of the walk at times `1, ..., N`, if any. -/
private theorem measure_eq_add_sum_firstZero (h : IsSimpleRandomWalk P ξ) (E : Set Ω) (N : ℕ) :
    P E = P (E ∩ {ω | ∀ j ∈ Icc 1 N, partialSum ξ j ω ≠ 0}) +
      ∑ j ∈ range N, P (E ∩ {ω | (∀ i ∈ Icc 1 j, partialSum ξ i ω ≠ 0) ∧
        partialSum ξ (j + 1) ω = 0}) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc (r : ℕ → Prop) : (∀ j ∈ Icc 1 (N + 1), r j) ↔ r (N + 1) ∧ ∀ j ∈ Icc 1 N, r j := by
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), forall_mem_insert]
    have hnull : NullMeasurableSet {ω | partialSum ξ (N + 1) ω ≠ 0} P :=
      (h.aemeasurable_partialSum (N + 1)).nullMeasurable
        (MeasurableSet.of_discrete (s := {x : ℤ | x ≠ 0}))
    -- Either the walk is not at `0` at time `N + 1`, or this is its first zero.
    have hstep : P (E ∩ {ω | ∀ j ∈ Icc 1 N, partialSum ξ j ω ≠ 0}) =
        P (E ∩ {ω | ∀ j ∈ Icc 1 (N + 1), partialSum ξ j ω ≠ 0}) +
          P (E ∩ {ω | (∀ i ∈ Icc 1 N, partialSum ξ i ω ≠ 0) ∧ partialSum ξ (N + 1) ω = 0}) := by
      rw [← measure_inter_add_sdiff₀ (E ∩ {ω | ∀ j ∈ Icc 1 N, partialSum ξ j ω ≠ 0}) hnull]
      congr 2 <;> ext ω <;>
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hIcc, not_not] <;> tauto
    rw [ih, hstep, sum_range_succ]
    ring

/-- Splitting an event according to the first return of the walk to `0` before time `2 * n`:
either the walk does not return, or its first return is at an even time `2 * m + 2` after a
positive or a negative excursion. -/
private theorem measure_eq_add_sum_excursion (h : IsSimpleRandomWalk P ξ) (E : Set Ω) (n : ℕ) :
    P E = P (E ∩ {ω | ∀ j ∈ Icc 1 (2 * n), partialSum ξ j ω ≠ 0}) +
      ∑ m ∈ range n, (P (E ∩ {ω | (∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω) ∧
          partialSum ξ (2 * m + 2) ω = 0}) +
        P (E ∩ {ω | (∀ i ∈ Icc 1 (2 * m + 1), partialSum ξ i ω < 0) ∧
          partialSum ξ (2 * m + 2) ω = 0})) := by
  rw [h.measure_eq_add_sum_firstZero E (2 * n), sum_range_two_mul]
  congr 1
  -- A first zero at an odd time `2 * m + 1` is impossible almost surely.
  have hodd : ∀ m ∈ range n, P (E ∩ {ω | (∀ i ∈ Icc 1 (2 * m), partialSum ξ i ω ≠ 0) ∧
      partialSum ξ (2 * m + 1) ω = 0}) = 0 := fun m _ ↦
    measure_mono_null (fun ω hω ↦ hω.2.2) (h.measure_partialSum_two_mul_add_one_eq_zero m)
  rw [sum_eq_zero hodd, zero_add]
  refine sum_congr rfl fun m _ ↦ ?_
  have hsplit := h.measure_inter_forall_ne_zero (E ∩ {ω | partialSum ξ (2 * m + 2) ω = 0})
    (m := 2 * m + 1) (by omega)
  have hset (r : ℤ → Prop) : E ∩ {ω | (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧
      partialSum ξ (2 * m + 2) ω = 0} = E ∩ {ω | partialSum ξ (2 * m + 2) ω = 0} ∩
        {ω | ∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, hset (· ≠ 0), hset (0 < ·), hset (· < 0)]
  exact hsplit

/-! ### Excursions and the walk started afresh -/

/-- Whether the first `2 * m + 2` steps form an excursion of a given sign is determined by these
steps. -/
private theorem excursion_congr (r : ℤ → Prop) (m : ℕ) (x y : ℕ → ℤ)
    (hxy : ∀ i < 2 * m + 2, x i = y i)
    (hx : (∀ i ∈ Icc 1 (2 * m + 1), r (∑ l ∈ range i, x l)) ∧ ∑ l ∈ range (2 * m + 2), x l = 0) :
    (∀ i ∈ Icc 1 (2 * m + 1), r (∑ l ∈ range i, y l)) ∧ ∑ l ∈ range (2 * m + 2), y l = 0 := by
  have hsum (i : ℕ) (hi : i ≤ 2 * m + 2) : ∑ l ∈ range i, x l = ∑ l ∈ range i, y l :=
    sum_congr rfl fun l hl ↦ hxy l (by rw [mem_range] at hl; omega)
  refine ⟨fun i hi ↦ ?_, by rw [← hsum _ le_rfl]; exact hx.2⟩
  rw [← hsum i (by rw [mem_Icc] at hi; omega)]
  exact hx.1 i hi

/-- The event that the first excursion from `0` has length `2 * m + 2` and the excursion has a
given sign is independent of every event of the walk started afresh after it. -/
private theorem measure_excursion_and_shift_eq_mul (h : IsSimpleRandomWalk P ξ) (r : ℤ → Prop)
    (m L : ℕ) {q : (ℕ → ℤ) → Prop} (hq : ∀ x y, (∀ i < L, x i = y i) → q x → q y) :
    P {ω | ((∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧ partialSum ξ (2 * m + 2) ω = 0) ∧
        q (fun i ↦ ξ (2 * m + 2 + i) ω)} =
      P {ω | (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧ partialSum ξ (2 * m + 2) ω = 0} *
        P {ω | q (fun i ↦ ξ (2 * m + 2 + i) ω)} := by
  simp only [partialSum_apply]
  refine h.indep.measure_setOf_and_shift_eq_mul (fun i ↦ (h.hasLaw i).aemeasurable)
    (p := fun x ↦ (∀ i ∈ Icc 1 (2 * m + 1), r (∑ l ∈ range i, x l)) ∧
      ∑ l ∈ range (2 * m + 2), x l = 0) (excursion_congr r m) hq

/-- A negative excursion of length `2 * m + 2` has the probability of a positive one. -/
private theorem measure_negExcursion_eq (h : IsSimpleRandomWalk P ξ) (m : ℕ) :
    P {ω | (∀ i ∈ Icc 1 (2 * m + 1), partialSum ξ i ω < 0) ∧ partialSum ξ (2 * m + 2) ω = 0} =
      P {ω | (∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω) ∧
        partialSum ξ (2 * m + 2) ω = 0} := by
  -- A negative excursion of the walk is a positive excursion of the negated walk.
  have hp := h.neg.measure_setOf_eq_of_isSimpleRandomWalk h (n := 2 * m + 2)
    (p := fun x ↦ (∀ i ∈ Icc 1 (2 * m + 1), 0 < ∑ l ∈ range i, x l) ∧
      ∑ l ∈ range (2 * m + 2), x l = 0) (excursion_congr (0 < ·) m)
  simpa [partialSum_apply, sum_neg_distrib] using hp

/-- **The renewal identity.** For `j ≥ 1`, the return probability `u (2 * j)` is twice the sum over
`m < j` of the probability of a positive first excursion of length `2 * m + 2` times
`u (2 * (j - m - 1))`. -/
private theorem sum_measure_excursion_mul (h : IsSimpleRandomWalk P ξ) {j : ℕ} (hj : j ≠ 0) :
    ∑ m ∈ range j, P {ω | (∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω) ∧
        partialSum ξ (2 * m + 2) ω = 0} *
        ((j - m - 1).centralBinom / 4 ^ (j - m - 1)) =
      j.centralBinom / 4 ^ j / 2 := by
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top,
    ← h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div,
    h.measure_eq_add_sum_excursion _ j]
  -- A walk at `0` at time `2 * j` has returned to `0` by then.
  have hnone : {ω | partialSum ξ (2 * j) ω = 0} ∩
      {ω | ∀ i ∈ Icc 1 (2 * j), partialSum ξ i ω ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω ⟨h0, hne⟩ ↦ hne _ (mem_Icc.2 ⟨by omega, le_rfl⟩) h0
  rw [hnone, measure_empty, zero_add, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  -- After the first return, the walk started afresh must be at `0` at time `2 * (j - m - 1)`.
  have hfresh := h.precomp (add_right_injective (2 * m + 2))
  have hset (r : ℤ → Prop) : {ω | partialSum ξ (2 * j) ω = 0} ∩
      {ω | (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧ partialSum ξ (2 * m + 2) ω = 0} =
      {ω | ((∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧
        partialSum ξ (2 * m + 2) ω = 0) ∧
        ∑ l ∈ range (2 * (j - m - 1)), ξ (2 * m + 2 + l) ω = 0} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [show 2 * j = 2 * m + 2 + 2 * (j - m - 1) by omega, partialSum_add_eq_add_partialSum,
      partialSum_apply (fun i ↦ ξ (2 * m + 2 + i))]
    constructor
    · rintro ⟨hsum, hr, h0⟩
      rw [h0, zero_add] at hsum
      exact ⟨⟨hr, h0⟩, hsum⟩
    · rintro ⟨⟨hr, h0⟩, hsum⟩
      exact ⟨by rw [h0, hsum, add_zero], hr, h0⟩
  have hfactor (r : ℤ → Prop) := h.measure_excursion_and_shift_eq_mul r m (2 * (j - m - 1))
    (q := fun x ↦ ∑ l ∈ range (2 * (j - m - 1)), x l = 0) fun x y hxy hx ↦ by
      rw [← hx]
      exact (sum_congr rfl fun l hl ↦ hxy l (mem_range.1 hl)).symm
  have hu : P {ω | ∑ l ∈ range (2 * (j - m - 1)), ξ (2 * m + 2 + l) ω = 0} =
      (j - m - 1).centralBinom / 4 ^ (j - m - 1) := by
    simpa [partialSum_apply] using
      hfresh.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div (j - m - 1)
  rw [hset (0 < ·), hset (· < 0), hfactor (0 < ·), hfactor (· < 0), hu,
    h.measure_negExcursion_eq]
  ring

/-! ### The law of the time spent positive -/

/-- Paths that do not return to `0` before time `2 * n` spend all or none of their time
positive, each with probability `u (2 * n) / 2`. -/
private theorem measure_timePositive_inter_forall_ne_zero (h : IsSimpleRandomWalk P ξ) {n k : ℕ}
    (hn : n ≠ 0) :
    P ({ω | timePositive ξ (2 * n) ω = 2 * k} ∩
        {ω | ∀ j ∈ Icc 1 (2 * n), partialSum ξ j ω ≠ 0}) =
      (if k = n then (n.centralBinom : ℝ≥0∞) / 4 ^ n / 2 else 0) +
        if k = 0 then (n.centralBinom : ℝ≥0∞) / 4 ^ n / 2 else 0 := by
  have hu := h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div n
  have hpos := h.two_mul_measure_forall_pos_eq hn
  have hneg := h.two_mul_measure_forall_neg_eq hn
  rw [hu] at hpos hneg
  rw [h.measure_inter_forall_ne_zero _ (by omega)]
  congr 1
  · split_ifs with hk
    · rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, ← hpos]
      congr 2
      ext ω
      simpa [hk] using fun hω ↦ timePositive_eq_self_of_forall_pos hω
    · refine measure_mono_null (fun ω ⟨htp, hω⟩ ↦ ?_) measure_empty
      rw [Set.mem_ofPred_eq, timePositive_eq_self_of_forall_pos hω] at htp
      exact hk (by omega)
  · split_ifs with hk
    · rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, ← hneg]
      congr 2
      ext ω
      simpa [hk] using fun hω ↦ timePositive_eq_zero_of_forall_neg hω
    · refine measure_mono_null (fun ω ⟨htp, hω⟩ ↦ ?_) measure_empty
      rw [Set.mem_ofPred_eq, timePositive_eq_zero_of_forall_neg hω] at htp
      exact hk (by omega)

/-- On the paths whose first excursion from `0` has length `2 * m + 2` and a given sign, and
spends `c` units of time positive, the time spent positive up to time `2 * n` is `c` plus that of
the walk started afresh at time `2 * m + 2`, which is independent of the excursion. -/
private theorem measure_timePositive_inter_excursion (h : IsSimpleRandomWalk P ξ) (r : ℤ → Prop)
    {n k m c : ℕ} (hm : m < n)
    (hc : ∀ ω, (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) →
      partialSum ξ (2 * m + 2) ω = 0 → timePositive ξ (2 * m + 2) ω = c) :
    P ({ω | timePositive ξ (2 * n) ω = 2 * k} ∩
        {ω | (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧
          partialSum ξ (2 * m + 2) ω = 0}) =
      P {ω | (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧ partialSum ξ (2 * m + 2) ω = 0} *
        P {ω | c + timePositive (fun i ↦ ξ (2 * m + 2 + i)) (2 * (n - m - 1)) ω = 2 * k} := by
  set L := 2 * (n - m - 1)
  -- The walk started afresh, read as a walk on `Unit` driven by a sequence of steps.
  have htp (ω : Ω) : timePositive (fun i (_ : Unit) ↦ ξ (2 * m + 2 + i) ω) L () =
      timePositive (fun i ↦ ξ (2 * m + 2 + i)) L ω := timePositive_congr fun _ _ ↦ rfl
  have hset : {ω | timePositive ξ (2 * n) ω = 2 * k} ∩
      {ω | (∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧ partialSum ξ (2 * m + 2) ω = 0} =
      {ω | ((∀ i ∈ Icc 1 (2 * m + 1), r (partialSum ξ i ω)) ∧ partialSum ξ (2 * m + 2) ω = 0) ∧
        c + timePositive (fun i (_ : Unit) ↦ ξ (2 * m + 2 + i) ω) L () = 2 * k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, htp]
    refine ⟨fun ⟨_, hr, h0⟩ ↦ ⟨⟨hr, h0⟩, ?_⟩, fun ⟨⟨hr, h0⟩, _⟩ ↦ ⟨?_, hr, h0⟩⟩ <;>
    · have key := timePositive_add_of_partialSum_eq_zero h0 L
      rw [hc ω hr h0, show 2 * m + 2 + L = 2 * n by omega] at key
      omega
  rw [hset, h.measure_excursion_and_shift_eq_mul r m L
    (q := fun x ↦ c + timePositive (fun i (_ : Unit) ↦ x i) L () = 2 * k)
    fun x y hxy hx ↦ by
      rwa [← timePositive_congr (ξ := fun i (_ : Unit) ↦ x i) (ξ' := fun i (_ : Unit) ↦ y i)
        (ω := ()) (ω' := ()) hxy]]
  simp only [htp]

/-- The time spent positive by paths whose first excursion is positive, of length `2 * m + 2`:
they spend all of it positive, so the walk started afresh at time `2 * m + 2` has to spend
`2 * (k - m - 1)` units of time positive. -/
private theorem measure_timePositive_inter_posExcursion (h : IsSimpleRandomWalk P ξ)
    {n k m : ℕ} (hm : m < n) (hk : k ≤ n)
    (ih : ∀ ξ' : ℕ → Ω → ℤ, IsSimpleRandomWalk P ξ' → ∀ k' ≤ n - m - 1,
      P {ω | timePositive ξ' (2 * (n - m - 1)) ω = 2 * k'} =
        k'.centralBinom / 4 ^ k' * ((n - m - 1 - k').centralBinom / 4 ^ (n - m - 1 - k'))) :
    P ({ω | timePositive ξ (2 * n) ω = 2 * k} ∩
        {ω | (∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω) ∧
          partialSum ξ (2 * m + 2) ω = 0}) =
      if m < k then P {ω | (∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω) ∧
          partialSum ξ (2 * m + 2) ω = 0} * ((k - m - 1).centralBinom / 4 ^ (k - m - 1)) *
          ((n - k).centralBinom / 4 ^ (n - k)) else 0 := by
  -- On a positive excursion of length `2 * m + 2`, the walk spends all of this time positive.
  have hc (ω : Ω) (hpos : ∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω)
      (h0 : partialSum ξ (2 * m + 2) ω = 0) : timePositive ξ (2 * m + 2) ω = 2 * m + 2 := by
    have hlast := hpos (2 * m + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by omega] at h0 ⊢
    rw [timePositive_succ, timePositive_eq_self_of_forall_pos hpos, ite_eq_left (by omega)]
  rw [h.measure_timePositive_inter_excursion (0 < ·) hm hc]
  split_ifs with hmk
  · -- The walk started afresh at time `2 * m + 2` is a simple random walk.
    have hfresh := ih _ (h.precomp (add_right_injective (2 * m + 2))) (k - m - 1) (by omega)
    rw [mul_assoc, ← show n - m - 1 - (k - m - 1) = n - k by omega, ← hfresh]
    congr 2
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  · rw [show {ω | 2 * m + 2 + timePositive (fun i ↦ ξ (2 * m + 2 + i)) (2 * (n - m - 1)) ω =
        2 * k} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω hω ↦ hmk (by rw [Set.mem_ofPred_eq] at hω; omega),
      measure_empty, mul_zero]

/-- The time spent positive by paths whose first excursion is negative, of length `2 * m + 2`:
they spend none of it positive, so the walk started afresh at time `2 * m + 2` has to spend
`2 * k` units of time positive. -/
private theorem measure_timePositive_inter_negExcursion (h : IsSimpleRandomWalk P ξ)
    {n k m : ℕ} (hm : m < n)
    (ih : ∀ ξ' : ℕ → Ω → ℤ, IsSimpleRandomWalk P ξ' → ∀ k' ≤ n - m - 1,
      P {ω | timePositive ξ' (2 * (n - m - 1)) ω = 2 * k'} =
        k'.centralBinom / 4 ^ k' * ((n - m - 1 - k').centralBinom / 4 ^ (n - m - 1 - k'))) :
    P ({ω | timePositive ξ (2 * n) ω = 2 * k} ∩
        {ω | (∀ i ∈ Icc 1 (2 * m + 1), partialSum ξ i ω < 0) ∧
          partialSum ξ (2 * m + 2) ω = 0}) =
      if m < n - k then k.centralBinom / 4 ^ k *
          (P {ω | (∀ i ∈ Icc 1 (2 * m + 1), 0 < partialSum ξ i ω) ∧
            partialSum ξ (2 * m + 2) ω = 0} *
          ((n - k - m - 1).centralBinom / 4 ^ (n - k - m - 1))) else 0 := by
  -- On a negative excursion of length `2 * m + 2`, the walk spends no time positive.
  have hc (ω : Ω) (hneg : ∀ i ∈ Icc 1 (2 * m + 1), partialSum ξ i ω < 0)
      (h0 : partialSum ξ (2 * m + 2) ω = 0) : timePositive ξ (2 * m + 2) ω = 0 := by
    have hlast := hneg (2 * m + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by omega] at h0 ⊢
    rw [timePositive_succ, timePositive_eq_zero_of_forall_neg hneg, ite_eq_right (by omega)]
  rw [h.measure_timePositive_inter_excursion (· < 0) hm hc, h.measure_negExcursion_eq]
  simp only [zero_add]
  split_ifs with hmk
  · -- The walk started afresh at time `2 * m + 2` is a simple random walk.
    rw [ih _ (h.precomp (add_right_injective (2 * m + 2))) k (by omega),
      show n - m - 1 - k = n - k - m - 1 by omega]
    ring
  · rw [show {ω | timePositive (fun i ↦ ξ (2 * m + 2 + i)) (2 * (n - m - 1)) ω = 2 * k} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have := timePositive_le (fun i ↦ ξ (2 * m + 2 + i)) (2 * (n - m - 1)) ω
        rw [Set.mem_ofPred_eq] at hω
        omega,
      measure_empty, mul_zero]

/-- **The law of the time spent positive** (Durrett, Theorem 4.9.6), in terms of central binomial
coefficients: for `k ≤ n`, a simple random walk spends `2 * k` units of time positive up to time
`2 * n` with probability `C(2 * k, k) / 4 ^ k * C(2 * (n - k), n - k) / 4 ^ (n - k)`. -/
theorem measure_timePositive_eq_centralBinom (h : IsSimpleRandomWalk P ξ) {n k : ℕ}
    (hk : k ≤ n) :
    P {ω | timePositive ξ (2 * n) ω = 2 * k} =
      k.centralBinom / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k)) := by
  induction n using Nat.strong_induction_on generalizing ξ k with
  | _ n ih =>
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : k = 0 := by omega
    have := (h.hasLaw 0).isProbabilityMeasure
    simp
  -- Split at the first return to `0` before time `2 * n`.
  rw [h.measure_eq_add_sum_excursion _ n, h.measure_timePositive_inter_forall_ne_zero hn,
    sum_congr rfl fun m hm ↦ by
      rw [h.measure_timePositive_inter_posExcursion (mem_range.1 hm) hk
          fun ξ' h' k' hk' ↦ ih _ (by have := mem_range.1 hm; omega) h' hk',
        h.measure_timePositive_inter_negExcursion (mem_range.1 hm)
          fun ξ' h' k' hk' ↦ ih _ (by have := mem_range.1 hm; omega) h' hk'],
    sum_add_distrib, ← sum_filter, ← sum_filter,
    show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (· < n - k) = range (n - k) by ext; simp; omega,
    ← sum_mul, ← mul_sum]
  -- Close the recursion with the renewal identity.
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [sum_range_zero, Nat.sub_zero, h.sum_measure_excursion_mul hn]
    simp [Ne.symm hn]
  rw [h.sum_measure_excursion_mul hk0, ite_eq_right hk0]
  rcases eq_or_ne k n with rfl | hkn
  · simp
  rw [h.sum_measure_excursion_mul (j := n - k) (by omega), ite_eq_right hkn, zero_add,
    zero_add]
  calc _ = (k.centralBinom : ℝ≥0∞) / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k)) *
        (2⁻¹ + 2⁻¹) := by
        simp only [div_eq_mul_inv]
        ring
    _ = _ := by rw [ENNReal.inv_two_add_inv_two, mul_one]

/-- **The law of the time spent positive** (Durrett, Theorem 4.9.6). For `k ≤ n`, a simple random
walk spends `2 * k` units of time positive up to time `2 * n` with probability
`u (2 * k) * u (2 * (n - k))`, where `u (2 * j)` is the probability that the walk is at `0` at
time `2 * j`. -/
theorem measure_timePositive_eq (h : IsSimpleRandomWalk P ξ) {n k : ℕ} (hk : k ≤ n) :
    P {ω | timePositive ξ (2 * n) ω = 2 * k} =
      P {ω | partialSum ξ (2 * k) ω = 0} * P {ω | partialSum ξ (2 * (n - k)) ω = 0} := by
  rw [h.measure_timePositive_eq_centralBinom hk,
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div,
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]

end IsSimpleRandomWalk

end TauCeti.Probability
