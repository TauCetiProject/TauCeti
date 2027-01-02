/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Basic properties and composition identities for hitting times

General order-theoretic and set-theoretic properties of Mathlib's `Function.hittingAfter` for
arbitrary processes, without measurability, filtration, or topological assumptions, together with
the stopping-time property in countable successor orders.

Postcomposing a process `u` with a state-space map `f` pulls back the target set in
`Function.hittingAfter` along `f` (`MeasureTheory.hittingAfter_comp`), and whenever `f` maps
`s` into `t`, the postcomposed process hits `t` no later than the original process hits `s`
(`Set.MapsTo.hittingAfter_comp_le`). Applying an injective map (such as `Subtype.val`) to the
state space preserves the hitting time of a singleton. In discrete time, a process outside the
target at time `m` hits it after time `m` exactly when it hits it after time `m + 1`
(`MeasureTheory.hittingAfter_succ_of_notMem`), and likewise for hitting times before a horizon
(`MeasureTheory.hittingBtwn_succ_of_notMem`). Between two consecutive times the hitting time and the
value of the process at it are given by a case distinction (`MeasureTheory.hittingBtwn_add_one`,
`MeasureTheory.stoppedValue_hittingBtwn_add_one`). The event `MeasureTheory.firstCrossingSet` that a
process first reaches a height at a given time is measurable at that time for an adapted process
with countable time, and on linearly ordered time these events are pairwise disjoint. On `ℕ` they
cover the event that the height is reached by a given time
(`MeasureTheory.biUnion_firstCrossingSet`). The hitting time
`Function.hittingBtwn` of a set between two times depends only on the path at the times in
between (`MeasureTheory.hittingBtwn_congr`). In well-founded time it is `i ∈ [n, m]` exactly when
the process avoids the target at the times in `[n, i)` and lies in it at `i` unless `i = m`
(`Function.hittingBtwn_eq_iff`); at a time `i ∈ [n, m]` at which the process lies in the target only
the first condition remains (`MeasureTheory.hittingBtwn_eq_iff_of_mem`). Stopping a process at its
hitting time after time `n` of the set where its extended norm exceeds a level `a` (the infimum of
the crossing times, which need not be attained in a general order) keeps the norm of the stopped
value at each time `j` with `n ≤ j ≤ k` at most `a` or at most that of the stopped value at `k`
(`MeasureTheory.eNorm_stoppedProcess_hittingAfter_le_max`).

Mathlib's attainment and stopping-time lemmas for `Function.hittingAfter` assume well-founded
time, which excludes the integers. A conditionally complete linear order with successors, such as
`ℤ`, is enough: the first hit from `t₀` is at most `t` exactly when the path hits the target during
`[t₀, t]` (`Function.hittingAfter_le_coe_iff`), it equals `t` exactly when `t` is a hit preceded by
none (`Function.hittingAfter_eq_iff`), and a path that ever hits the target is in it at its first
hit (`Function.hittingAfter_mem_of_exists`). If time is moreover countable, the first entrance time
is a stopping time once the entrance events are measurable at their own times
(`MeasureTheory.isStoppingTime_hittingAfter_of_measurableSet`).

## Main statements

* `Function.hittingAfter_lt_iff_exists`: a first hit is before a possibly infinite time exactly when
  some hit is.
* `Function.hittingAfter_le_coe_iff`, `Function.hittingAfter_eq_iff`,
  `Function.hittingAfter_mem_of_exists`: in a conditionally complete linear successor order, the
  first hit is at most `t` exactly when some hit is, it equals `t` exactly when `t` is a hit with no
  earlier hit since the start, and it is attained if there is a hit at all.
* `Function.hittingAfter_eq_coe_of_forall_mem_iff`: on a densely ordered time axis without a
  greatest element, a path that is in the target exactly after the time `t` enters it at `t`.
* `Function.hittingAfter_singleton_eq_iff_of_le_succ`: in succ-archimedean time, a path that starts
  at or below `y` and increases by at most one successor at each step before the time `t` first hits
  `y` at `t` exactly when it is at `y` at `t` with all its values since the start below `y`.
* `Function.hittingBtwn_eq_iff`: in well-founded time, the hitting time between two times is the
  first hit, or the final time if there is none before it.
* `MeasureTheory.hittingAfter_comp`: postcomposing the process pulls back the target set.
* `Set.MapsTo.hittingAfter_comp_le`: monotonicity under `Set.MapsTo`.
* `Function.min_hittingAfter_eq_left`: the first hit, cut off at `T`, is `T` if there is no hit up
  to time `T`.
* `Function.hittingAfter_le_natCast_iff`, `Function.hittingAfter_eq_natCast_iff`: in discrete time,
  the sublevel and exact-hit characterizations at a time cast from `ℕ`.
* `Function.Injective.hittingAfter_singleton`: singleton hitting times under injective state
  maps.
* `MeasureTheory.hittingAfter_succ_of_notMem`, `MeasureTheory.hittingBtwn_succ_of_notMem`:
  starting the search one step later does not change the hitting time of a set the process is
  not in.
* `MeasureTheory.hittingBtwn_add_one`, `MeasureTheory.stoppedValue_hittingBtwn_add_one`: the hitting
  time between `m` and `m + 1`, and the value of the process at it.
* `MeasureTheory.firstCrossingSet`, `MeasureTheory.Adapted.measurableSet_firstCrossingSet`,
  `MeasureTheory.pairwise_disjoint_firstCrossingSet`, `MeasureTheory.biUnion_firstCrossingSet`:
  the event of first reaching a height at a given time, with its measurability, disjointness and
  covering lemma.
* `MeasureTheory.isStoppingTime_hittingAfter_of_measurableSet`: in a countable conditionally
  complete linear successor order, a first entrance time is a stopping time if the entrance events
  are measurable.
* `MeasureTheory.hittingBtwn_congr`: processes agreeing at the times in `[n, m]` have the same
  hitting time between `n` and `m`.
* `MeasureTheory.hittingBtwn_eq_iff_of_mem`: the hitting time between `n` and `m` is a time
  `i ∈ [n, m]` at which the process lies in the target exactly when it avoids the target before.
* `MeasureTheory.eNorm_stoppedProcess_hittingAfter_le_max`: at times `j` with `n ≤ j ≤ k`,
  the process stopped at its hitting time after `n` of norms above `a` is bounded in norm by the
  maximum of `a` and its stopped value at `k`.
* `Function.hittingAfter_lt_hittingAfter_iff`: on well-founded time, entering `B` after `m`
  strictly before entering `A` after `n` decomposes by the first entrance time into `B`.
* `Directed.exists_lt_hittingAfter_compl`: a discrete-time path covered by a directed family
  `S` stays inside some `S i` after time `l` beyond any given time `k`.
* `Directed.hittingAfter_eq_top_of_hittingAfter_compl_le`: a discrete-time path covered by a
  directed family `S` that exits every `S i` after time `l` no later than it hits `A` after
  time `m` never hits `A` after time `m`.
-/

public section

open scoped ENNReal

/-- The first hit from time `t₀` is before `τ` exactly when the path hits the target at some time
from `t₀` on that is before `τ`. Here `τ` may be infinite; for finite `τ` this is Mathlib's
`Function.hittingAfter_lt_iff`. -/
theorem Function.hittingAfter_lt_iff_exists {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    {f : ι → α} {A : Set α} {t₀ : ι} {τ : WithTop ι} :
    hittingAfter f A t₀ < τ ↔ ∃ s, t₀ ≤ s ∧ (s : WithTop ι) < τ ∧ f s ∈ A := by
  rw [← not_le, le_hittingAfter_iff]
  simp only [not_forall, not_le, exists_prop]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm

/-- In a conditionally complete linear successor order, the first hit from time `t₀` is at most `t`
exactly when the path hits the target at some time in `[t₀, t]`. Mathlib's
`Function.hittingAfter_le_iff` is the version for well-founded time; this one also covers `ℤ`. -/
theorem Function.hittingAfter_le_coe_iff {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    [SuccOrder ι] {f : ι → α} {A : Set α} {t₀ t : ι} :
    hittingAfter f A t₀ ≤ t ↔ ∃ s ∈ Set.Icc t₀ t, f s ∈ A := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, hsA⟩ ↦
    (hittingAfter_le_of_mem hs.1 hsA).trans (WithTop.coe_le_coe.2 hs.2)⟩
  obtain ⟨s, hs, hst, hsA⟩ :=
    hittingAfter_lt_iff_exists.1 (h.trans_lt (Order.lt_succ_iff_ne_top.2 WithTop.coe_ne_top))
  exact ⟨s, ⟨hs, WithTop.coe_le_coe.1 (Order.le_of_lt_succ hst)⟩, hsA⟩

/-- In a conditionally complete linear successor order, the first hit occurs at `t` exactly when the
path hits at `t` and avoids the target from the start up to but excluding `t`. -/
theorem Function.hittingAfter_eq_iff {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    [SuccOrder ι] {f : ι → α} {A : Set α} {t₀ t : ι} :
    hittingAfter f A t₀ = t ↔ t₀ ≤ t ∧ f t ∈ A ∧ ∀ s ∈ Set.Ico t₀ t, f s ∉ A := by
  rw [le_antisymm_iff, hittingAfter_le_coe_iff, ← not_lt, hittingAfter_lt_iff]
  simp only [Set.mem_Icc, Set.mem_Ico]
  grind

/-- In a conditionally complete linear successor order, a path that hits the target at some time
from `t₀` on is in the target at its first hit from time `t₀`. Mathlib's
`Function.hittingAfter_mem` is the version for well-founded time. -/
theorem Function.hittingAfter_mem_of_exists {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    [SuccOrder ι] {f : ι → α} {A : Set α} {t₀ : ι} (h : ∃ t, t₀ ≤ t ∧ f t ∈ A) :
    f (hittingAfter f A t₀).untopA ∈ A := by
  obtain ⟨t, ht, htA⟩ := h
  have hfin := ((hittingAfter_le_of_mem ht htA).trans_lt (WithTop.coe_lt_top t)).ne
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hfin
  simpa [← hs] using (hittingAfter_eq_iff.1 hs.symm).2.1

/-- On a densely ordered time axis without a greatest element, a path that from `t₀` on is in
the target exactly at the times after `t ≥ t₀` first hits it from time `t₀` at `t`. -/
theorem Function.hittingAfter_eq_coe_of_forall_mem_iff {ι α : Type*}
    [ConditionallyCompleteLinearOrder ι] [DenselyOrdered ι] [NoMaxOrder ι] {f : ι → α} {A : Set α}
    {t₀ t : ι} (ht : t₀ ≤ t) (h : ∀ u ≥ t₀, f u ∈ A ↔ t < u) : hittingAfter f A t₀ = t := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun τ hτ ↦ ?_)
    (le_hittingAfter fun u hu huA ↦ WithTop.coe_le_coe.2 ((h u hu).1 huA).le)
  obtain ⟨u, htu, huτ⟩ := WithTop.lt_iff_exists_coe_btwn.1 hτ
  have htu := WithTop.coe_lt_coe.1 htu
  exact (hittingAfter_le_of_mem (ht.trans htu.le) ((h u (ht.trans htu.le)).2 htu)).trans huτ.le

/-- Let time be a conditionally complete, succ-archimedean linear order, such as `ℕ` or `ℤ`. A path
that is at or below `y` at time `t₀` and increases by at most one successor at each step from `t₀`
up to `t` first hits `y` after `t₀` at time `t` exactly when `t₀ ≤ t`, it is at `y` at time `t`, and
it is strictly below `y` at all times from `t₀` up to but excluding `t`. -/
theorem Function.hittingAfter_singleton_eq_iff_of_le_succ {ι α : Type*}
    [ConditionallyCompleteLinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι] [PartialOrder α]
    [SuccOrder α] {f : ι → α} {y : α} {t₀ t : ι} (h₀ : f t₀ ≤ y)
    (hstep : ∀ i ∈ Set.Ico t₀ t, f (Order.succ i) ≤ Order.succ (f i)) :
    hittingAfter f {y} t₀ = t ↔ t₀ ≤ t ∧ f t = y ∧ ∀ s ∈ Set.Ico t₀ t, f s < y := by
  rw [hittingAfter_eq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s hs ↦ hs.1.lt_of_le_succ_of_forall_ne
      (fun i hi his ↦ hstep i ⟨hi, his.trans hs.2⟩) h₀ fun i hi ↦ h i ⟨hi.1, hi.2.trans_lt hs.2⟩,
      fun h s hs ↦ (h s hs).ne⟩

/-- For `t₀ ≤ t₁`, the hitting time of `A` between `t₀` and `t₁` is `t` exactly when
`t ∈ [t₀, t₁]`, the path avoids the target from the start up to but excluding `t`, and it is in the
target at `t` unless `t` is the final time `t₁`. -/
theorem Function.hittingBtwn_eq_iff {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    [WellFoundedLT ι] {f : ι → α} {A : Set α} {t₀ t₁ t : ι} (h : t₀ ≤ t₁) :
    hittingBtwn f A t₀ t₁ = t ↔
      t ∈ Set.Icc t₀ t₁ ∧ (t < t₁ → f t ∈ A) ∧ ∀ s ∈ Set.Ico t₀ t, f s ∉ A := by
  constructor
  · rintro rfl
    exact ⟨hittingBtwn_mem_Icc h, hittingBtwn_mem_of_hittingBtwn_lt,
      fun s hs ↦ notMem_of_lt_hittingBtwn hs.1 hs.2⟩
  · rintro ⟨ht, hmem, hnot⟩
    refine le_antisymm ?_ (le_hittingBtwn ht.2 fun s hs hsA ↦
      not_lt.1 fun hst ↦ hnot s ⟨hs.1, hst⟩ hsA)
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact hittingBtwn_le_of_mem ht.1 (hmem hlt)
    · exact hittingBtwn_le _ _ _ _

/-- Moving the start forward no further than the first hit leaves the hitting time unchanged. -/
theorem Function.hittingAfter_eq_of_le_hittingAfter {ι α : Type*}
    [ConditionallyCompleteLattice ι] {x : ι → α} {B : Set α} {m n : ι}
    (hmn : m ≤ n) (h : (n : WithTop ι) ≤ hittingAfter x B m) :
    hittingAfter x B n = hittingAfter x B m := by
  refine le_antisymm (le_hittingAfter ?_) (hittingAfter_start_monotone x B hmn)
  intro t ht htB
  have hnt := h.trans (hittingAfter_le_of_mem ht htB)
  exact hittingAfter_le_of_mem (WithTop.coe_le_coe.mp hnt) htB

/-- If a path avoids the set `A` at the times in `[a, T]`, then its first hit of `A` after the time
`a`, cut off at `T`, is `T`. -/
theorem Function.min_hittingAfter_eq_left {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    {f : ι → α} {A : Set α} {a T : ι} (h : ∀ s ∈ Set.Icc a T, f s ∉ A) :
    min (T : WithTop ι) (hittingAfter f A a) = T :=
  min_eq_left (le_hittingAfter fun s has hsA ↦ WithTop.coe_le_coe.2
    (le_of_not_ge fun hsT ↦ h s ⟨has, hsT⟩ hsA))

/-- In discrete time, the first hit from time `m` on is at most `n` exactly when the path hits the
target at some time in `[m, n]`, with `n` cast to `WithTop ℕ` as a natural number. -/
theorem Function.hittingAfter_le_natCast_iff {α : Type*} {f : ℕ → α} {A : Set α} {m n : ℕ} :
    hittingAfter f A m ≤ n ↔ ∃ j ∈ Set.Icc m n, f j ∈ A := by
  rw [Nat.cast_withTop, hittingAfter_le_iff]

/-- In discrete time, the first hit from time `m` on is at `n` exactly when the path hits the target
at `n` and avoids it at the times in `[m, n)`, with `n` cast to `WithTop ℕ` as a natural number. -/
theorem Function.hittingAfter_eq_natCast_iff {α : Type*} {f : ℕ → α} {A : Set α} {m n : ℕ} :
    hittingAfter f A m = n ↔ m ≤ n ∧ f n ∈ A ∧ ∀ j ∈ Set.Ico m n, f j ∉ A := by
  rw [Nat.cast_withTop, hittingAfter_eq_iff]

namespace MeasureTheory

section Composition

variable {ι Ω α β : Type*} [Preorder ι] [InfSet ι]

/-- Hitting a set `t` after time `n` along a post-composed process `i ↦ f (u i ·)` is the same
as hitting the preimage `f ⁻¹' t` after time `n` along `u`. -/
theorem hittingAfter_comp (u : ι → Ω → α) (f : α → β) (t : Set β) (n : ι) :
    (fun ω ↦ Function.hittingAfter (fun i ↦ f (u i ω)) t n) =
      fun ω ↦ Function.hittingAfter (u · ω) (f ⁻¹' t) n :=
  rfl

/-- Applying an injective map to the values of a process preserves the hitting time of the image
singleton. -/
theorem _root_.Function.Injective.hittingAfter_singleton {f : α → β} (hf : Function.Injective f)
    (u : ι → Ω → α) (x : α) (n : ι) :
    (fun ω ↦ Function.hittingAfter (fun i ↦ f (u i ω)) {f x} n) =
      fun ω ↦ Function.hittingAfter (u · ω) {x} n := by
  rw [hittingAfter_comp, ← Set.image_singleton, hf.preimage_image]

end Composition

section Congruence

variable {ι Ω β : Type*} [Preorder ι] [InfSet ι]

/-- The hitting time of `s` between times `n` and `m` depends only on the values of the process
at the times in `[n, m]`. -/
theorem hittingBtwn_congr {u v : ι → Ω → β} {s : Set β} {n m : ι} {ω : Ω}
    (h : ∀ k, n ≤ k → k ≤ m → u k ω = v k ω) :
    Function.hittingBtwn (u · ω) s n m = Function.hittingBtwn (v · ω) s n m := by
  classical
  have hiff (k : ι) (hk : k ∈ Set.Icc n m) : u k ω ∈ s ↔ v k ω ∈ s := by rw [h k hk.1 hk.2]
  have hex : (∃ k ∈ Set.Icc n m, u k ω ∈ s) ↔ ∃ k ∈ Set.Icc n m, v k ω ∈ s :=
    exists_congr fun k ↦ and_congr_right (hiff k)
  have hset : Set.Icc n m ∩ (u · ω) ⁻¹' s = Set.Icc n m ∩ (v · ω) ⁻¹' s :=
    Set.ext fun k ↦ and_congr_right (hiff k)
  simp only [Function.hittingBtwn, hex, hset]

end Congruence

section ExactHit

variable {ι Ω β : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] {u : ι → Ω → β}
  {s : Set β} {n m i : ι} {ω : Ω}

/-- At a time `i ∈ [n, m]` at which the process lies in `s`, the hitting time of `s` between `n`
and `m` is `i` exactly when the process avoids `s` at every time in `[n, i)`. -/
theorem hittingBtwn_eq_iff_of_mem (hni : n ≤ i) (him : i ≤ m) (his : u i ω ∈ s) :
    Function.hittingBtwn (u · ω) s n m = i ↔ ∀ j, n ≤ j → j < i → u j ω ∉ s := by
  rw [Function.hittingBtwn_eq_iff (hni.trans him)]
  exact ⟨fun h j hnj hji ↦ h.2.2 j ⟨hnj, hji⟩,
    fun h ↦ ⟨⟨hni, him⟩, fun _ ↦ his, fun j hj ↦ h j hj.1 hj.2⟩⟩

end ExactHit

section DiscreteTime

variable {Ω β : Type*} {u : ℕ → Ω → β} {s : Set β} {m : ℕ} {ω : Ω}

/-- A process outside `s` at time `m` enters `s` after time `m` exactly when it enters it after
time `m + 1`. -/
theorem hittingAfter_succ_of_notMem (h : u m ω ∉ s) :
    Function.hittingAfter (u · ω) s (m + 1) = Function.hittingAfter (u · ω) s m := by
  refine eq_of_forall_ge_iff fun c => ?_
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe i =>
    rw [Function.hittingAfter_le_iff, Function.hittingAfter_le_iff]
    refine ⟨fun ⟨j, hj, hjs⟩ => ⟨j, ⟨by grind, hj.2⟩, hjs⟩,
      fun ⟨j, hj, hjs⟩ => ⟨j, ⟨?_, hj.2⟩, hjs⟩⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · exact absurd hjs h
    · exact hlt

/-- A process outside `s` at time `m` has the same hitting time of `s` between `m` and `n` as
between `m + 1` and `n`. -/
theorem hittingBtwn_succ_of_notMem {n : ℕ} (h : u m ω ∉ s) :
    Function.hittingBtwn (u · ω) s (m + 1) n = Function.hittingBtwn (u · ω) s m n := by
  refine eq_of_forall_ge_iff fun i => ?_
  rcases lt_or_ge i n with hi | hi
  · rw [Function.hittingBtwn_le_iff_of_lt hi, Function.hittingBtwn_le_iff_of_lt hi]
    refine ⟨fun ⟨j, hj, hjs⟩ => ⟨j, ⟨by grind, hj.2⟩, hjs⟩,
      fun ⟨j, hj, hjs⟩ => ⟨j, ⟨?_, hj.2⟩, hjs⟩⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · exact absurd hjs h
    · exact hlt
  · exact iff_of_true ((Function.hittingBtwn_le _ _ _ _).trans hi)
      ((Function.hittingBtwn_le _ _ _ _).trans hi)

/-- The hitting time of `s` between `m` and `m + 1` is `m` if the process is in `s` at time `m`, and
`m + 1` otherwise. -/
theorem hittingBtwn_add_one [Decidable (u m ω ∈ s)] :
    Function.hittingBtwn (u · ω) s m (m + 1) = if u m ω ∈ s then m else m + 1 := by
  split_ifs with h
  · exact (hittingBtwn_eq_iff_of_mem le_rfl m.le_succ h).2 fun j hj hjm ↦ absurd hjm hj.not_gt
  · rw [← hittingBtwn_succ_of_notMem h, Function.hittingBtwn_of_le le_rfl]

/-- The value of a process at its hitting time of `s` between `m` and `m + 1` is the value at time
`m` if that lies in `s`, and the value at time `m + 1` otherwise. -/
theorem stoppedValue_hittingBtwn_add_one [Decidable (u m ω ∈ s)] :
    stoppedValue u (fun ω ↦ (↑(Function.hittingBtwn (u · ω) s m (m + 1)) : WithTop ℕ)) ω =
      if u m ω ∈ s then u m ω else u (m + 1) ω := by
  rw [stoppedValue_of_eq (ω := ω) (congrArg Nat.cast hittingBtwn_add_one)]
  split_ifs <;> rfl

end DiscreteTime

section FirstCrossingSet

variable {Ω ι β : Type*} {mΩ : MeasurableSpace Ω}

/-- The event that the process `X` reaches the height `ε` for the first time at time `j`. -/
def firstCrossingSet [Preorder ι] [Preorder β] (X : ι → Ω → β) (ε : β) (j : ι) : Set Ω :=
  {ω | ε ≤ X j ω ∧ ∀ i < j, X i ω < ε}

@[simp]
theorem mem_firstCrossingSet [Preorder ι] [Preorder β] {X : ι → Ω → β} {ε : β} {j : ι} {ω : Ω} :
    ω ∈ firstCrossingSet X ε j ↔ ε ≤ X j ω ∧ ∀ i < j, X i ω < ε :=
  Iff.rfl

/-- The first-crossing events at different times are disjoint. -/
theorem pairwise_disjoint_firstCrossingSet [LinearOrder ι] [Preorder β] (X : ι → Ω → β)
    (ε : β) :
    Pairwise (Function.onFun Disjoint (firstCrossingSet X ε)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun ω hi hj ↦ ?_
  rcases hij.lt_or_gt with h | h
  · exact (hj.2 i h).not_ge hi.1
  · exact (hi.2 j h).not_ge hj.1

/-- The first-crossing events up to time `n` cover the event that the process reaches `ε` at
some time `j ≤ n`. -/
theorem biUnion_firstCrossingSet [LinearOrder β] (X : ℕ → Ω → β) (ε : β) (n : ℕ) :
    ⋃ j ∈ Finset.range (n + 1), firstCrossingSet X ε j = {ω | ∃ j ≤ n, ε ≤ X j ω} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range, mem_firstCrossingSet, Set.mem_ofPred_eq,
    exists_prop]
  constructor
  · rintro ⟨j, hj, h, -⟩
    exact ⟨j, Nat.lt_succ_iff.1 hj, h⟩
  · rintro ⟨i, hi, h⟩
    have hex : ∃ j, ε ≤ X j ω := ⟨i, h⟩
    exact ⟨Nat.find hex, Nat.lt_succ_of_le ((Nat.find_min' hex h).trans hi), Nat.find_spec hex,
      fun i' hi' ↦ not_le.1 (Nat.find_min hex hi')⟩

/-- For an adapted process with countable time, the event that it first reaches `ε` at time `j`
is `ℱ j`-measurable. -/
theorem Adapted.measurableSet_firstCrossingSet [Preorder ι] [Countable ι] [LinearOrder β]
    [TopologicalSpace β] [ClosedIciTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {ℱ : Filtration ι mΩ} {X : ι → Ω → β} (hX : Adapted ℱ X) (ε : β) (j : ι) :
    MeasurableSet[ℱ j] (firstCrossingSet X ε j) := by
  simp only [firstCrossingSet, Set.ofPred_and, Set.ofPred_forall]
  exact (hX j measurableSet_Ici).inter <| MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun hi ↦ (hX i).mono (ℱ.mono hi.le) le_rfl measurableSet_Iio

end FirstCrossingSet

/-- In a countable conditionally complete linear successor order, the first entrance time of a
process into `s` after time `n` is a stopping time as soon as each entrance event `{u i ∈ s}` with
`n ≤ i` is `ℱᵢ`-measurable. Mathlib's `MeasureTheory.Adapted.isStoppingTime_hittingAfter` is the
version for an adapted process and a measurable set in well-founded time. -/
theorem isStoppingTime_hittingAfter_of_measurableSet {ι Ω β : Type*}
    [ConditionallyCompleteLinearOrder ι] [SuccOrder ι] [Countable ι] {m : MeasurableSpace Ω}
    {F : Filtration ι m} {u : ι → Ω → β} {s : Set β} {n : ι}
    (hu : ∀ i, n ≤ i → MeasurableSet[F i] {ω | u i ω ∈ s}) :
    IsStoppingTime F (fun ω ↦ Function.hittingAfter (u · ω) s n) := by
  intro i
  have hset : {ω | Function.hittingAfter (u · ω) s n ≤ i} =
      ⋃ j ∈ Set.Icc n i, {ω | u j ω ∈ s} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.hittingAfter_le_coe_iff, Set.mem_iUnion, exists_prop]
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun j hj ↦ F.mono hj.2 _ (hu j hj.1)

section FirstCrossing

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι] [ENorm E]

/-- Stop `u` at its hitting time after `n` of the set where its extended norm exceeds `a`, that
is, at the infimum of the times after `n` at which `‖u i ω‖ₑ > a` (which need not itself be a
crossing time in a general order). Between `n` and any later time `k`, each stopped value has
extended norm at most the maximum of `a` and the extended norm of the stopped value at `k`:
strictly before the hitting time the norm is at most `a`, and from the hitting time on the
stopped process is constant. -/
theorem eNorm_stoppedProcess_hittingAfter_le_max (u : ι → Ω → E) (a : ℝ≥0∞) {n j k : ι}
    (hnj : n ≤ j) (hjk : j ≤ k) (ω : Ω) :
    ‖stoppedProcess u (fun ω ↦ Function.hittingAfter (fun i ↦ ‖u i ω‖ₑ) (Set.Ioi a) n) j ω‖ₑ ≤
      max a ‖stoppedProcess u
        (fun ω ↦ Function.hittingAfter (fun i ↦ ‖u i ω‖ₑ) (Set.Ioi a) n) k ω‖ₑ :=
  eNorm_stoppedProcess_le_max
    (fun h ↦ Set.notMem_Ioi.1
      (Function.notMem_of_lt_hittingAfter (f := fun i ↦ ‖u i ω‖ₑ) hnj h)) hjk

end FirstCrossing

end MeasureTheory

/-- If `f` maps `s` into `t`, then the post-composed process `i ↦ f (u i ·)` hits `t` after time
`n` no later than `u` hits `s` after time `n`. -/
theorem Set.MapsTo.hittingAfter_comp_le {ι Ω α β : Type*} [ConditionallyCompleteLinearOrder ι]
    {f : α → β} {s : Set α} {t : Set β} (hf : Set.MapsTo f s t) (u : ι → Ω → α) (n : ι) :
    (fun ω ↦ Function.hittingAfter (fun i ↦ f (u i ω)) t n) ≤
      (fun ω ↦ Function.hittingAfter (u · ω) s n) := by
  rw [MeasureTheory.hittingAfter_comp]
  exact fun ω ↦ Function.hittingAfter_set_antitone (u · ω) n hf.subset_preimage

/-- On well-founded time, a path enters `B` after time `m` strictly before entering `A` after
time `n` if and only if there is a first entrance time `t ≥ m` into `B` such that the path avoids
`B` on `[m, t)` and avoids `A` on `[n, t]`. -/
theorem Function.hittingAfter_lt_hittingAfter_iff {ι α : Type*}
    [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι]
    {ω : ι → α} {A B : Set α} {m n : ι} :
    Function.hittingAfter ω B m < Function.hittingAfter ω A n ↔
      ∃ t, m ≤ t ∧ ω t ∈ B ∧ (∀ k ∈ Set.Ico m t, ω k ∉ B) ∧ ∀ k ∈ Set.Icc n t, ω k ∉ A := by
  constructor
  · intro hlt
    have hne : Function.hittingAfter ω B m ≠ ⊤ := hlt.ne_top
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    have hmem : ω t ∈ B := by
      simpa [← ht] using Function.hittingAfter_mem_of_ne_top hne
    refine ⟨t, WithTop.coe_le_coe.1 (ht.symm ▸ Function.start_le_hittingAfter ω B m), hmem,
      fun k hk ↦ Function.notMem_of_lt_hittingAfter hk.1 (ht ▸ WithTop.coe_lt_coe.2 hk.2),
      fun k hk hkA ↦ ?_⟩
    exact not_lt.2 ((Function.hittingAfter_le_of_mem hk.1 hkA).trans
      (WithTop.coe_le_coe.2 hk.2)) (ht.symm ▸ hlt)
  · rintro ⟨t, hmt, hmem, -, hnotA⟩
    refine lt_of_le_of_lt (Function.hittingAfter_le_of_mem hmt hmem) ?_
    simpa [← not_le, Function.hittingAfter_le_iff] using hnotA

/-- If `S` is a directed family of sets and every value of a discrete-time path `ω` lies in some
`S i`, then for every time `k` some `S i` is not exited after time `l` until strictly after `k`. -/
theorem Directed.exists_lt_hittingAfter_compl {ι α : Type*} {S : ι → Set α}
    (hdir : Directed (· ⊆ ·) S) {ω : ℕ → α} (hcov : ∀ n, ∃ i, ω n ∈ S i) (l k : ℕ) :
    ∃ i, (k : WithTop ℕ) < Function.hittingAfter ω (S i)ᶜ l := by
  classical
  choose f hf using hcov
  have : Nonempty ι := ⟨f 0⟩
  obtain ⟨i, hi⟩ := hdir.finset_le ((Finset.range (k + 1)).image f)
  refine ⟨i, lt_of_not_ge fun hle ↦ ?_⟩
  rw [Nat.cast_withTop, Function.hittingAfter_le_iff] at hle
  obtain ⟨j, ⟨-, hjk⟩, hjS⟩ := hle
  exact hjS (hi _ (Finset.mem_image_of_mem f (Finset.mem_range_succ_iff.2 hjk)) (hf j))

/-- If `S` is a directed family of sets covering the values of a discrete-time path `ω`, and `ω`
exits every `S i` after time `l` no later than it hits `A` after time `m`, then `ω` never hits
`A` after time `m`. -/
theorem Directed.hittingAfter_eq_top_of_hittingAfter_compl_le {ι α : Type*} {S : ι → Set α}
    (hdir : Directed (· ⊆ ·) S) {ω : ℕ → α} (hcov : ∀ n, ∃ i, ω n ∈ S i)
    {A : Set α} {l m : ℕ}
    (h : ∀ i, Function.hittingAfter ω (S i)ᶜ l ≤ Function.hittingAfter ω A m) :
    Function.hittingAfter ω A m = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨i, hi⟩ := hdir.exists_lt_hittingAfter_compl hcov l k
  exact (hi.trans_le (h i)).ne hk
