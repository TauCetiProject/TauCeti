/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.SuccessorArray
public import TauCeti.Combinatorics.Enumerative.ExcursionProcess
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Successive visits as stopping times

`successiveVisit X a k` is the time of the visit indexed by `k` to `a`, counting the
first entrance as visit zero and assigning infinity when the visit does not exist.
Its sublevel events are characterized by finite visit counts, so it is a stopping
time for every filtration to which `X` is adapted. No topology or countability of
the state space is required; measurability of the singleton of `a` suffices.

The finite-value characterization connects these stopping times to the combinatorial
`visitTime`, whose value at nonexistent visits is zero. The visit indexed by `k` exists exactly
when `k` is below the extended number of visits (`successiveVisit_ne_top_iff_lt_encard`), and
precedes a horizon `t` exactly when more than `k` visits occur strictly before `t`
(`successiveVisit_lt_iff_lt_encard`), a count that is measurable for any measurable horizon
(`measurable_encard_setOf_lt_and_eq`). The next-visit identity uses `hittingAfter` starting
strictly after the current visit, including when there is no next visit. The natural-valued
`returnGap` is the difference of consecutive
combinatorial visit times; for realized consecutive visits it is the excursion length
plus one. Up to any existing visit, summing these gaps recovers the elapsed time
since the first entrance. Missing visits leave only default gap values, not finite
return durations. These identities connect stopping-time and excursion
arguments with sums of return cycles.

## References

* J. R. Norris, *Markov Chains* (1997), §1.5, for successive passage times and excursion lengths.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Probability

variable {Ω α : Type*}

/-- The time of the visit indexed by `k` to `a`, or infinity if it does not exist.
Visit zero is the first entrance, which can occur at time zero. -/
def successiveVisit (X : ℕ → Ω → α) (a : α) (k : ℕ) : Ω → WithTop ℕ :=
  fun ω => Function.hittingAfter (fun n => visitCount (fun i => X i ω) a (n + 1)) (Set.Ioi k) 0

/-- Successive visits are hitting times of the cumulative visit count. -/
theorem successiveVisit_def (X : ℕ → Ω → α) (a : α) (k : ℕ) :
    successiveVisit X a k =
      fun ω => Function.hittingAfter (fun n => visitCount (fun i => X i ω) a (n + 1))
        (Set.Ioi k) 0 := (rfl)

variable {X : ℕ → Ω → α} {a : α} {k n : ℕ} {ω : Ω}

private theorem successiveVisit_le_coe_iff :
    successiveVisit X a k ω ≤ WithTop.some n ↔ k < visitCount (fun i => X i ω) a (n + 1) := by
  rw [successiveVisit_def, Function.hittingAfter_le_iff (t := n)]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact hk.trans_le (visitCount_monotone _ _ (Nat.succ_le_succ hj.2))
  · intro hk
    exact ⟨n, ⟨Nat.zero_le n, le_rfl⟩, hk⟩

/-- The visit indexed by `k` occurs by `n` exactly when at least `k + 1` visits
have occurred through time `n`. -/
@[simp]
theorem successiveVisit_le_iff :
    successiveVisit X a k ω ≤ n ↔ k < visitCount (fun i => X i ω) a (n + 1) := by
  -- The public simp normal form uses the natural-number cast, while hittingAfter uses some.
  simpa only [Nat.cast_withTop] using
    (successiveVisit_le_coe_iff (X := X) (a := a) (k := k) (n := n) (ω := ω))

/-- The visit indexed by `k` occurs strictly before `n` exactly when at least `k + 1`
visits have occurred before time `n`. -/
@[simp]
theorem successiveVisit_lt_iff :
    successiveVisit X a k ω < n ↔ k < visitCount (fun i => X i ω) a n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← successiveVisit_le_iff (n := n)]
    simp only [Nat.cast_withTop]
    rw [WithTop.lt_iff_exists_coe, WithTop.le_coe_iff]
    simp only [WithTop.coe_lt_coe, Nat.lt_succ_iff]

/-- A finite successive visit records both the state and the number of earlier visits. -/
@[simp]
theorem successiveVisit_eq_coe_iff :
    successiveVisit X a k ω = n ↔
      X n ω = a ∧ visitCount (fun i => X i ω) a n = k := by
  classical
  rw [eq_iff_le_not_lt, successiveVisit_le_iff, successiveVisit_lt_iff, not_lt]
  rw [visitCount_succ]
  split_ifs with hx
  · simp only [hx, true_and]
    exact ⟨fun h => Nat.le_antisymm h.2 (Nat.lt_succ_iff.mp h.1),
      fun h => h ▸ ⟨Nat.lt_succ_self _, le_rfl⟩⟩
  · simp only [hx, false_and]
    exact iff_false_intro fun h => (not_lt_of_ge h.2) h.1

/-- At every finite visit to `a`, the stopped process value is `a`. -/
theorem stoppedValue_successiveVisit (h : successiveVisit X a k ω ≠ ⊤) :
    stoppedValue X (successiveVisit X a k) ω = a := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  rw [stoppedValue_of_eq hn.symm]
  exact (successiveVisit_eq_coe_iff.mp hn.symm).1

/-- A missing visit is infinity, rather than the combinatorial visit time's junk value. -/
@[simp]
theorem successiveVisit_eq_top_iff :
    successiveVisit X a k ω = ⊤ ↔
      ¬ ∃ n, X n ω = a ∧ visitCount (fun i => X i ω) a n = k := by
  constructor
  · rintro ht ⟨n, hn⟩
    have := successiveVisit_eq_coe_iff.mpr hn
    simp [ht] at this
  · intro h
    by_contra ht
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
    exact h ⟨n, successiveVisit_eq_coe_iff.mp hn.symm⟩

/-- For finitely many visits, the visit indexed by `k` exists exactly when `k` is below
the total number of visits. -/
theorem successiveVisit_ne_top_iff_lt_ncard (hf : {n | X n ω = a}.Finite) :
    successiveVisit X a k ω ≠ ⊤ ↔ k < {n | X n ω = a}.ncard := by
  classical
  simp only [ne_eq, successiveVisit_eq_top_iff, not_not]
  constructor
  · rintro ⟨n, hn, hk⟩
    rw [← hk, Set.ncard_eq_toFinset_card _ hf]
    exact visitCount_lt_card hf hn
  · intro hk
    have hcard : ∀ h : {n | X n ω = a}.Finite, k < h.toFinset.card := by
      intro h
      rwa [← Set.ncard_eq_toFinset_card _ h]
    -- `visitTime` and `visitCount` are the `Nat.nth` and `Nat.count` wrappers for visits.
    refine ⟨visitTime (fun n => X n ω) a k, ?_, ?_⟩
    · simpa only [visitTime_def] using Nat.nth_mem k hcard
    · simpa only [visitCount_eq_count, visitTime_def] using Nat.count_nth hcard

/-- At an existing visit, the stopping time agrees with the combinatorial enumeration. -/
theorem successiveVisit_eq_visitTime
    (h : ∃ n, X n ω = a ∧ visitCount (fun i => X i ω) a n = k) :
    successiveVisit X a k ω = visitTime (fun i => X i ω) a k := by
  obtain ⟨n, hx, hc⟩ := h
  rw [← hc, visitTime_visitCount hx]
  exact successiveVisit_eq_coe_iff.mpr ⟨hx, rfl⟩

/-- Every successive visit is finite exactly when the state is visited infinitely often. -/
theorem forall_successiveVisit_lt_top_iff :
    (∀ k, successiveVisit X a k ω < ⊤) ↔ {n | X n ω = a}.Infinite := by
  constructor
  · intro h
    by_contra hf
    have hf := Set.not_infinite.mp hf
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (h hf.toFinset.card))
    obtain ⟨hx, hc⟩ := successiveVisit_eq_coe_iff.mp hn.symm
    have := visitCount_lt_card hf hx
    omega
  · intro h k
    exact lt_top_iff_ne_top.mpr fun ht =>
      successiveVisit_eq_top_iff.mp ht (exists_visitCount_of_infinite h k)

/-- The visit indexed by `k` exists exactly when `k` is below the extended number of visits.
Unlike `successiveVisit_ne_top_iff_lt_ncard`, this needs no finiteness assumption. -/
theorem successiveVisit_ne_top_iff_lt_encard :
    successiveVisit X a k ω ≠ ⊤ ↔ (k : ℕ∞) < {n | X n ω = a}.encard := by
  rcases Set.finite_or_infinite {n | X n ω = a} with hf | hf
  · rw [successiveVisit_ne_top_iff_lt_ncard hf, ← hf.cast_ncard_eq, Nat.cast_lt]
  · rw [Set.encard_eq_top_iff.mpr hf]
    exact iff_of_true (forall_successiveVisit_lt_top_iff.mpr hf k).ne (ENat.natCast_lt_top k)

/-- Visit number `k` (numbering from zero) precedes a possibly infinite horizon exactly
when more than `k` visits occur strictly before that horizon. -/
theorem successiveVisit_lt_iff_lt_encard {t : WithTop ℕ} :
    successiveVisit X a k ω < t ↔
      (k : ℕ∞) < {n : ℕ | (n : WithTop ℕ) < t ∧ X n ω = a}.encard := by
  classical
  induction t using WithTop.recTopCoe with
  | top => rw [lt_top_iff_ne_top, successiveVisit_ne_top_iff_lt_encard]; simp
  | coe n =>
    have hset : {i : ℕ | (i : WithTop ℕ) < WithTop.some n ∧ X i ω = a} =
        ↑((Finset.range n).filter fun i => X i ω = a) := by
      ext
      simp
    rw [hset, ← Nat.cast_withTop, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt,
      successiveVisit_lt_iff, visitCount_eq_count, Nat.count_eq_card_filter_range]

/-- Successive visits commute with a change of sample space. In particular, their laws
can be transferred by composing the measurable path functional with a path-law identity. -/
@[simp]
theorem successiveVisit_comp {Ω' : Type*} (X : ℕ → Ω → α) (f : Ω' → Ω)
    (a : α) (k : ℕ) :
    successiveVisit (fun n => X n ∘ f) a k = successiveVisit X a k ∘ f := (rfl)

/-- Visit times increase with the visit index, including after the last visit. -/
theorem successiveVisit_monotone (X : ℕ → Ω → α) (a : α) (ω : Ω) :
    Monotone fun k => successiveVisit X a k ω := by
  intro i j hij
  apply WithTop.forall_le_coe_iff_le.mp
  intro n hn
  exact successiveVisit_le_iff.mpr (hij.trans_lt (successiveVisit_le_iff.mp hn))

/-- After a finite visit, the next visit occurs strictly later, even if it is infinity. -/
theorem successiveVisit_lt_succ (h : successiveVisit X a k ω ≠ ⊤) :
    successiveVisit X a k ω < successiveVisit X a (k + 1) ω := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨hx, hc⟩ := successiveVisit_eq_coe_iff.mp hn.symm
  rw [← hn]
  apply lt_of_not_ge
  intro hnext
  have hcount := successiveVisit_le_iff.mp hnext
  rw [visitCount_succ_of_eq (x := fun i => X i ω) hx, hc] at hcount
  exact (lt_irrefl _) hcount

/-- The indices of the existing visits are as many as the times at which the process is at `a`:
`k ↦ successiveVisit X a k ω` enumerates the visit times. -/
theorem encard_setOf_successiveVisit_ne_top :
    {k | successiveVisit X a k ω ≠ ⊤}.encard = {n | X n ω = a}.encard := by
  classical
  have hinj : Set.InjOn (visitCount (fun i => X i ω) a) {n | X n ω = a} := by
    intro n hn m hm h
    exact Nat.count_injective (p := fun i => X i ω = a) hn hm
      (by simpa only [visitCount_eq_count] using h)
  rw [← hinj.encard_image]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image, ne_eq, successiveVisit_eq_top_iff, not_not]

private theorem successiveVisit_eq_hittingAfter_of_counts {s : ℕ}
    (h : ∀ m, k < visitCount (fun i => X i ω) a (m + 1) ↔
      ∃ j ∈ Set.Icc s m, X j ω = a) :
    successiveVisit X a k ω = Function.hittingAfter (X · ω) {a} s := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  simpa only [successiveVisit_le_coe_iff, Function.hittingAfter_le_iff, Set.mem_singleton_iff]
    using h m

/-- The zeroth visit is the first entrance, with time zero allowed. -/
@[simp]
theorem successiveVisit_zero (X : ℕ → Ω → α) (a : α) :
    successiveVisit X a 0 = fun ω => Function.hittingAfter (X · ω) {a} 0 := by
  funext ω
  apply successiveVisit_eq_hittingAfter_of_counts
  intro n
  simp only [visitCount_pos_iff, Set.mem_Icc]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact ⟨j, ⟨Nat.zero_le j, Nat.le_of_lt_succ hj⟩, hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j, Nat.lt_succ_of_le hj.2, hx⟩

/-- After a finite visit, the next visit is the first entrance strictly after that time.
This equality also covers a nonexistent next visit. -/
theorem successiveVisit_succ_eq_hittingAfter (h : successiveVisit X a k ω = n) :
    successiveVisit X a (k + 1) ω = Function.hittingAfter (X · ω) {a} (n + 1) := by
  obtain ⟨hx, hc⟩ := successiveVisit_eq_coe_iff.mp h
  apply successiveVisit_eq_hittingAfter_of_counts
  intro m
  constructor
  · intro hm
    let j := visitTime (fun i => X i ω) a (k + 1)
    have hj := apply_visitTime_of_lt_visitCount hm
    have hjc : visitCount (fun i => X i ω) a j = k + 1 :=
      visitCount_visitTime_of_lt_visitCount hm
    have hnj : n < j := by
      by_contra hn
      exact Nat.not_succ_le_self k (calc
        k + 1 = visitCount (fun i => X i ω) a j := hjc.symm
        _ ≤ visitCount (fun i => X i ω) a n :=
          visitCount_monotone _ _ (le_of_not_gt hn)
        _ = k := hc)
    exact ⟨j, ⟨hnj, Nat.le_of_lt_succ (visitTime_lt_of_lt_visitCount hm)⟩, hj⟩
  · rintro ⟨j, hj, hjx⟩
    calc
      k + 1 = visitCount (fun i => X i ω) a (n + 1) := by
        rw [visitCount_succ_of_eq (x := fun i => X i ω) hx, hc]
      _ ≤ visitCount (fun i => X i ω) a j := visitCount_monotone _ _ hj.1
      _ < visitCount (fun i => X i ω) a (j + 1) := by
        rw [visitCount_succ_of_eq (x := fun i => X i ω) hjx]
        exact Nat.lt_succ_self _
      _ ≤ visitCount (fun i => X i ω) a (m + 1) :=
        visitCount_monotone _ _ (Nat.succ_le_succ hj.2)

/-- For a process starting at `a`, visit one is the first positive return. -/
theorem successiveVisit_one_eq_hittingAfter_of_zero (h : X 0 ω = a) :
    successiveVisit X a 1 ω = Function.hittingAfter (X · ω) {a} 1 := by
  apply successiveVisit_succ_eq_hittingAfter (k := 0) (n := 0)
  exact successiveVisit_eq_coe_iff.mpr ⟨h, visitCount_zero _ _⟩

/-- The gap between two realized visits includes the return step omitted by the excursion word. -/
theorem successiveVisit_gap_eq_length_excursion_add_one
    (h : successiveVisit X a k ω = n) {m : ℕ}
    (hnext : successiveVisit X a (k + 1) ω = m) :
    m - n = (excursion (fun i => X i ω) a k).length + 1 := by
  obtain ⟨hx, hc⟩ := successiveVisit_eq_coe_iff.mp h
  obtain ⟨hy, hd⟩ := successiveVisit_eq_coe_iff.mp hnext
  have hn : visitTime (fun i => X i ω) a k = n :=
    WithTop.coe_inj.mp ((successiveVisit_eq_visitTime ⟨n, hx, hc⟩).symm.trans h)
  have hm : visitTime (fun i => X i ω) a (k + 1) = m :=
    WithTop.coe_inj.mp ((successiveVisit_eq_visitTime ⟨m, hy, hd⟩).symm.trans hnext)
  have hnm : n < m := by
    have hfinite : successiveVisit X a k ω ≠ ⊤ := by simp [h]
    have hlt := successiveVisit_lt_succ hfinite
    simpa only [h, hnext, Nat.cast_withTop, WithTop.coe_lt_coe] using hlt
  rw [length_excursion, hn, hm]
  omega

/-- The gap between visits `k` and `k + 1`, using the combinatorial visit times.
This is a positive return duration when both visits exist. If a visit is missing, the
value is only a default inherited from `visitTime` and must not be used as a return time. -/
def returnGap (X : ℕ → Ω → α) (a : α) (k : ℕ) (ω : Ω) : ℕ :=
  visitTime (fun i => X i ω) a (k + 1) - visitTime (fun i => X i ω) a k

/-- Evaluation of the gap in terms of the enumerated visit times. -/
theorem returnGap_def (X : ℕ → Ω → α) (a : α) (k : ℕ) (ω : Ω) :
    returnGap X a k ω =
      visitTime (fun i => X i ω) a (k + 1) - visitTime (fun i => X i ω) a k := (rfl)

/-- Return gaps commute with a change of sample space. -/
@[simp]
theorem returnGap_comp {Ω' : Type*} (X : ℕ → Ω → α) (f : Ω' → Ω) (a : α) (k : ℕ) :
    returnGap (fun n => X n ∘ f) a k = returnGap X a k ∘ f := (rfl)

/-- If the next visit exists, the gap is the excursion length plus one. -/
theorem returnGap_eq_length_excursion_add_one
    (h : ∃ n, X n ω = a ∧ visitCount (fun i => X i ω) a n = k + 1) :
    returnGap X a k ω = (excursion (fun i => X i ω) a k).length + 1 := by
  exact successiveVisit_gap_eq_length_excursion_add_one
    (successiveVisit_eq_visitTime (exists_visitCount_of_le h (Nat.le_succ k)))
    (successiveVisit_eq_visitTime h)

/-- The gap between two existing visits is strictly positive. -/
theorem returnGap_pos
    (h : ∃ n, X n ω = a ∧ visitCount (fun i => X i ω) a n = k + 1) :
    0 < returnGap X a k ω := by
  rw [returnGap_eq_length_excursion_add_one h]
  exact Nat.succ_pos _

/-- A process that stays at its base state has a return gap of one, not zero. -/
@[simp]
theorem returnGap_const (a : α) (k : ℕ) (ω : Ω) :
    returnGap (fun _ (_ : Ω) => a) a k ω = 1 := by
  simp [returnGap_def, visitTime_def]

/-- If visit `n` exists, the first `n` return gaps sum to the time from the first visit
(index zero) to visit `n`. -/
theorem sum_returnGap
    (h : ∃ m, X m ω = a ∧ visitCount (fun i => X i ω) a m = n) :
    ∑ k ∈ Finset.range n, returnGap X a k ω =
      visitTime (fun i => X i ω) a n - visitTime (fun i => X i ω) a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (exists_visitCount_of_le h (Nat.le_succ n)), returnGap_def]
    have hnext := visitTime_lt_visitTime_of_le h (Nat.lt_succ_self n) le_rfl
    have hfirst : visitTime (fun i => X i ω) a 0 ≤ visitTime (fun i => X i ω) a n := by
      cases n with
      | zero => rfl
      | succ n => exact (visitTime_lt_visitTime_of_le h (Nat.zero_lt_succ n)
          (Nat.le_succ _)).le
    exact (add_comm _ _).trans (tsub_add_tsub_cancel hnext.le hfirst)

/-- Starting at `a`, each existing successive visit is a partial sum of the return gaps. -/
theorem successiveVisit_eq_sum_returnGap
    (h : ∃ m, X m ω = a ∧ visitCount (fun i => X i ω) a m = n) (h0 : X 0 ω = a) :
    successiveVisit X a n ω = (∑ k ∈ Finset.range n, returnGap X a k ω : ℕ) := by
  rw [sum_returnGap h, visitTime_zero_of_eq h0, Nat.sub_zero]
  exact successiveVisit_eq_visitTime h

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- Measurable coordinates give measurable return gaps, including their default values. -/
@[fun_prop]
theorem measurable_returnGap (hX : ∀ n, Measurable (X n))
    (ha : MeasurableSet ({a} : Set α)) (k : ℕ) : Measurable (returnGap X a k) := by
  have hp : Measurable fun ω n => X n ω := Measurable.of_eval hX
  exact ((measurable_visitTime a (k + 1) ha).comp hp).sub
    ((measurable_visitTime a k ha).comp hp)

/-- Successive visits are stopping times for any filtration to which the process is adapted. -/
theorem _root_.MeasureTheory.Adapted.isStoppingTime_successiveVisit
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} (hX : Adapted ℱ X)
    (ha : MeasurableSet ({a} : Set α)) (k : ℕ) :
    IsStoppingTime ℱ (successiveVisit X a k) := by
  intro n
  simp only [successiveVisit_le_coe_iff]
  -- Supply the domain σ-algebra explicitly; instance inference would choose the ambient one.
  have hm : Measurable[ℱ n] (fun ω => visitCount (fun i => X i ω) a (n + 1)) :=
    @measurable_visitCount_comp (α := α) (β := Ω) (P := fun ω i => X i ω)
      _ (ℱ n) a (n + 1) ha (fun i hi => hX.measurable_le (Nat.le_of_lt_succ hi))
  exact measurableSet_preimage hm (measurableSet_Ioi : MeasurableSet (Set.Ioi k))

/-- With measurable coordinates, each successive visit is measurable. -/
@[fun_prop]
theorem measurable_successiveVisit (hX : ∀ n, Measurable (X n))
    (ha : MeasurableSet ({a} : Set α)) (k : ℕ) : Measurable (successiveVisit X a k) := by
  have h : Adapted (Filtration.const ℕ ‹MeasurableSpace Ω› le_rfl) X := by
    intro n
    -- Measurability depends on the filtration value through its domain instance.
    exact (Filtration.const_apply n).symm ▸ hX n
  exact (h.isStoppingTime_successiveVisit ha k).measurable'

/-- With measurable coordinates, the event that the visit indexed by `k` exists is measurable. -/
theorem measurableSet_setOf_successiveVisit_ne_top (hX : ∀ n, Measurable (X n))
    (ha : MeasurableSet ({a} : Set α)) (k : ℕ) :
    MeasurableSet {ω | successiveVisit X a k ω ≠ ⊤} :=
  (measurableSet_singleton ⊤).compl.preimage (measurable_successiveVisit hX ha k)

/-- With measurable coordinates, the event that the process visits `a` infinitely often is
measurable. -/
theorem measurableSet_setOf_infinite_setOf_eq (hX : ∀ n, Measurable (X n))
    (ha : MeasurableSet ({a} : Set α)) :
    MeasurableSet {ω | {n | X n ω = a}.Infinite} :=
  MeasurableSet.setOfPred_infinite.preimage
    (Measurable.of_mem fun n => measurableSet_setOfPred.1 (hX n ha))

/-- If the coordinates, the singleton `{a}` and the horizon `τ` are measurable, then the number
of visits to `a` strictly before `τ` is measurable. -/
theorem measurable_encard_setOf_lt_and_eq (hX : ∀ n, Measurable (X n))
    (ha : MeasurableSet ({a} : Set α)) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    Measurable fun ω => {n : ℕ | (n : WithTop ℕ) < τ ω ∧ X n ω = a}.encard :=
  measurable_encard.comp <| Measurable.of_mem fun n =>
    ((measurableSet_lt measurable_const hτ).inter (ha.preimage (hX n))).mem

end TauCeti.Probability
