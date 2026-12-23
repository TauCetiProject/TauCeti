/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Probability.Process.SkorokhodSpace.Lifetime

import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# Ranking the births of a growth-fragmentation cell

In a growth-fragmentation, the size of a cell follows a nonnegative càdlàg path `w`, and at each
downward jump of `w` strictly inside its lifetime a daughter cell is born whose initial size is the
size lost by the mother. This file defines the loss at each time and labels the daughters
`1, 2, 3, …` in decreasing order of their initial sizes, a later birth coming first among equal
sizes.

* `TauCeti.GrowthFragmentation.loss w s` is the downward jump `(w (s-) - w s)₊` at a time
  `0 < s < life w`, and `0` at all other times.
* `TauCeti.GrowthFragmentation.precede w s` is the set of times `r` ranked before `s`: those with
  a larger loss, or an equal loss at a later time.
* `TauCeti.GrowthFragmentation.age w j` is the age of the mother at the birth of daughter `j`: the
  time `s` of positive loss with exactly `j - 1` predecessors, and `∞` if there is none. In
  particular `age w 0 = ∞`.
* `TauCeti.GrowthFragmentation.daughter w j` is the initial size of daughter `j`, the loss at
  `age w j`, and `0` for an unused label.

These definitions make sense for every real càdlàg path. The labels of finite age always form an
initial segment of the positive integers (`TauCeti.GrowthFragmentation.age_lt_top_of_le`), they are
attached to distinct times (`TauCeti.GrowthFragmentation.injOn_age`), the daughter sizes decrease
with the label (`TauCeti.GrowthFragmentation.daughter_antitoneOn`), and equal sizes are born in
reverse chronological order (`TauCeti.GrowthFragmentation.age_lt_age_of_daughter_eq`).

Every time of positive loss receives a label exactly when each has finitely many predecessors
(`TauCeti.GrowthFragmentation.surjOn_age_iff`). Then the labels of finite age are in bijection with
the times of positive loss (`TauCeti.GrowthFragmentation.bijOn_age`), and sums over daughters become
sums over losses (`TauCeti.GrowthFragmentation.tsum_daughter_eq_tsum_loss`). This holds when the
path has finitely many losses above each positive threshold
(`TauCeti.GrowthFragmentation.finite_precede`), in particular for every path with a finite limit at
infinity (`TauCeti.GrowthFragmentation.finite_setOf_le_loss`,
`TauCeti.GrowthFragmentation.finite_precede_of_tendsto`), such as the paths of cells that tend to
zero and their stopped paths. The loss is jointly Borel in the path and the time
(`TauCeti.GrowthFragmentation.measurable_loss`).

## References

* J. Bertoin, T. Budd, N. Curien and I. Kortchemski, *Martingales in self-similar
  growth-fragmentations and their connections with random planar maps*, Probab. Theory Related
  Fields 172 (2018), 663–724, §2.2.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.GrowthFragmentation

open Cadlag

variable {w : Cadlag ℝ} {r s : ℝ≥0} {i j : ℕ}

/-! ### Losses -/

/-- The size `(w (s-) - w s)₊` lost by the path `w` in a downward jump at time `s`, for times
`0 < s < life w` strictly inside the lifetime, and `0` at every other time. -/
noncomputable def loss (w : Cadlag ℝ) (s : ℝ≥0) : ℝ≥0 :=
  if 0 < s ∧ (s : ℝ≥0∞) < w.life then (Function.leftLim w s - w s).toNNReal else 0

/-- Strictly inside the lifetime, the loss is the positive part of the fall from the left limit. -/
theorem loss_of_lt_life (hs : 0 < s) (h : (s : ℝ≥0∞) < w.life) :
    loss w s = (Function.leftLim w s - w s).toNNReal :=
  ite_eq_left ⟨hs, h⟩

/-- There is no loss from the lifetime onwards. -/
theorem loss_of_life_le (h : w.life ≤ s) : loss w s = 0 :=
  ite_eq_right fun h' ↦ (h'.2.trans_le h).false

/-- There is no loss at time `0`. -/
@[simp] theorem loss_zero (w : Cadlag ℝ) : loss w 0 = 0 :=
  ite_eq_right fun h ↦ h.1.false

/-- A time has positive loss exactly when it lies strictly inside the lifetime and the path jumps
down there. -/
theorem loss_pos_iff :
    0 < loss w s ↔ 0 < s ∧ (s : ℝ≥0∞) < w.life ∧ w s < Function.leftLim w s := by
  by_cases h : 0 < s ∧ (s : ℝ≥0∞) < w.life
  · rw [loss_of_lt_life h.1 h.2, Real.toNNReal_pos, sub_pos]
    exact ⟨fun h' ↦ ⟨h.1, h.2, h'⟩, fun h' ↦ h'.2.2⟩
  · rw [loss, ite_eq_right h]
    exact ⟨fun h' ↦ h'.false.elim, fun h' ↦ (h ⟨h'.1, h'.2.1⟩).elim⟩

/-- The loss at a time is at most the size of the jump there. -/
theorem coe_loss_le_jumpSize (w : Cadlag ℝ) (s : ℝ≥0) : (loss w s : ℝ) ≤ w.jumpSize s := by
  rw [jumpSize_eq_dist, Real.dist_eq, loss]
  split_ifs
  · rw [Real.coe_toNNReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  · exact abs_nonneg _

/-- The loss is jointly Borel in the path and the time. -/
theorem measurable_loss : Measurable fun z : Cadlag ℝ × ℝ≥0 ↦ loss z.1 z.2 := by
  unfold loss
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd.coe_nnreal_ennreal (measurable_life.comp measurable_fst))
  · exact (measurable_leftLim₂.sub measurable_eval₂).real_toNNReal

/-- Above each positive threshold, a path with a finite limit at infinity has only finitely many
times of loss. -/
theorem finite_setOf_le_loss {l : ℝ} (hw : Tendsto (fun s ↦ w s) atTop (𝓝 l)) {ε : ℝ≥0}
    (hε : 0 < ε) : {s | ε ≤ loss w s}.Finite := by
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hw ((ε : ℝ) / 3) (by positivity)
  refine (w.finite_setOf_jumpSize_gt T (ε := (ε : ℝ) / 2) (by positivity)).1.subset
    fun s hs ↦ ?_
  have hjump : (ε : ℝ) ≤ w.jumpSize s :=
    (NNReal.coe_le_coe.2 hs).trans (coe_loss_le_jumpSize w s)
  refine ⟨le_of_not_gt fun hTs ↦ ?_, by linarith⟩
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨T, hTs⟩
  have hleft : dist (Function.leftLim w s) l ≤ ε / 3 :=
    le_of_tendsto ((w.isCadlag.tendsto_nhdsLT_leftLim s).dist tendsto_const_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hTs) fun t ht ↦ (hT t ht.1.le).le)
  have hright := hT s hTs.le
  have := dist_triangle_right (Function.leftLim w s) (w s) l
  rw [jumpSize_eq_dist] at hjump
  linarith

/-! ### The ranking order -/

/-- The times ranked before `s`: those with a larger loss, or with an equal loss at a later time.
For a time of positive loss these are the earlier-labelled births. -/
def precede (w : Cadlag ℝ) (s : ℝ≥0) : Set ℝ≥0 :=
  {r | loss w s < loss w r ∨ (loss w s = loss w r ∧ s < r)}

/-- The defining property of the ranking order. -/
@[simp] theorem mem_precede :
    r ∈ precede w s ↔ loss w s < loss w r ∨ (loss w s = loss w r ∧ s < r) :=
  Iff.rfl

/-- The ranking order is the strict lexicographic order of the pairs `(loss w s, s)`. -/
private theorem mem_precede_iff_toLex :
    r ∈ precede w s ↔ toLex (loss w s, s) < toLex (loss w r, r) :=
  mem_precede.trans (Prod.Lex.toLex_lt_toLex (x := (loss w s, s)) (y := (loss w r, r))).symm

private theorem eq_of_toLex_eq (h : toLex (loss w s, s) = toLex (loss w r, r)) : s = r :=
  (Prod.ext_iff.1 (toLex.injective h)).2

/-- No time is ranked before itself. -/
theorem notMem_precede_self (w : Cadlag ℝ) (s : ℝ≥0) : s ∉ precede w s := by
  simp

/-- The ranking order is transitive. -/
theorem precede_subset_precede (h : r ∈ precede w s) : precede w r ⊆ precede w s := fun _ hq ↦
  mem_precede_iff_toLex.2 ((mem_precede_iff_toLex.1 h).trans (mem_precede_iff_toLex.1 hq))

/-- A time ranked before `s` has strictly fewer predecessors than `s`. -/
theorem precede_ssubset_precede (h : r ∈ precede w s) : precede w r ⊂ precede w s :=
  (ssubset_iff_of_subset (precede_subset_precede h)).2 ⟨r, h, notMem_precede_self w r⟩

/-- Of two distinct times, one is ranked before the other. -/
theorem mem_precede_or_mem_precede (h : r ≠ s) : r ∈ precede w s ∨ s ∈ precede w r := by
  simp only [mem_precede_iff_toLex]
  rcases lt_trichotomy (toLex (loss w s, s)) (toLex (loss w r, r)) with h' | h' | h'
  · exact Or.inl h'
  · exact (h (eq_of_toLex_eq h').symm).elim
  · exact Or.inr h'

/-- A time ranked before `s` has at least the loss at `s`. -/
theorem loss_le_loss_of_mem_precede (h : r ∈ precede w s) : loss w s ≤ loss w r := by
  rcases h with h | h
  exacts [h.le, h.1.le]

/-- When `s` has finitely many predecessors, each of them has strictly fewer. -/
theorem encard_precede_lt (hs : (precede w s).Finite) (h : r ∈ precede w s) :
    (precede w r).encard < (precede w s).encard :=
  (hs.subset (precede_subset_precede h)).encard_lt_encard (precede_ssubset_precede h)

/-- A time of positive loss has finitely many predecessors when the path has finitely many losses
above each positive threshold. -/
theorem finite_precede (hw : ∀ ε : ℝ≥0, 0 < ε → {s | ε ≤ loss w s}.Finite)
    (hs : 0 < loss w s) : (precede w s).Finite :=
  (hw _ hs).subset fun _ ↦ loss_le_loss_of_mem_precede

/-- On a path with a finite limit at infinity, every time of positive loss has finitely many
predecessors. -/
theorem finite_precede_of_tendsto {l : ℝ} (hw : Tendsto (fun s ↦ w s) atTop (𝓝 l))
    (hs : 0 < loss w s) : (precede w s).Finite :=
  finite_precede (fun _ ↦ finite_setOf_le_loss hw) hs

/-- A time with finitely many predecessors has positive loss, since every later time is ranked
before a time of zero loss. -/
theorem loss_pos_of_finite_precede (h : (precede w s).Finite) : 0 < loss w s := by
  refine pos_of_ne_zero fun h0 ↦ (Ioi_infinite s) (h.subset fun r hr ↦ ?_)
  rcases eq_zero_or_pos (loss w r) with hr0 | hr0
  · exact Or.inr ⟨h0.trans hr0.symm, hr⟩
  · exact Or.inl (h0 ▸ hr0)

/-- Two times with the same finite number of predecessors are equal. -/
private theorem eq_of_encard_precede_eq (hs : (precede w s).encard ≠ ⊤)
    (h : (precede w r).encard = (precede w s).encard) : r = s := by
  by_contra hrs
  rcases mem_precede_or_mem_precede hrs with h' | h'
  · exact (encard_precede_lt (encard_ne_top_iff.1 hs) h').ne h
  · exact (encard_precede_lt (encard_ne_top_iff.1 (h ▸ hs)) h').ne h.symm

/-- A nonempty finite set of predecessors is its last element together with that element's own
predecessors. -/
private theorem exists_precede_eq_insert (hs : (precede w s).Finite)
    (hne : (precede w s).Nonempty) : ∃ r ∈ precede w s, precede w s = insert r (precede w r) := by
  obtain ⟨r, hr, hmin⟩ := exists_min_image (precede w s) (fun q ↦ toLex (loss w q, q)) hs hne
  refine ⟨r, hr, Set.ext fun q ↦ ⟨fun hq ↦ ?_, ?_⟩⟩
  · rcases eq_or_ne q r with rfl | hqr
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_precede_iff_toLex.2
        ((hmin q hq).lt_of_ne fun e ↦ hqr (eq_of_toLex_eq e).symm))
  · rintro (rfl | hq)
    exacts [hr, precede_subset_precede hr hq]

/-- The numbers of predecessors of a time and of the times ranked before it fill an initial
segment of the natural numbers. -/
private theorem exists_encard_precede_eq {n : ℕ} (hs : (precede w s).encard = n) {m : ℕ}
    (hm : m ≤ n) : ∃ r, (r = s ∨ r ∈ precede w s) ∧ (precede w r).encard = m := by
  induction n generalizing s with
  | zero => exact ⟨s, Or.inl rfl, by rw [hs, Nat.le_zero.1 hm]⟩
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | hm
    · exact ⟨s, Or.inl rfl, hs⟩
    have hne : (precede w s).Nonempty := by
      rw [← encard_pos, hs]
      exact_mod_cast n.succ_pos
    obtain ⟨r, hr, heq⟩ := exists_precede_eq_insert (finite_of_encard_eq_coe hs) hne
    rw [heq, encard_insert_of_notMem (notMem_precede_self w r), Nat.cast_succ] at hs
    obtain ⟨q, hq, hqm⟩ := ih (ENat.add_left_injective_of_ne_top ENat.one_ne_top hs)
      (Nat.lt_succ_iff.1 hm)
    refine ⟨q, Or.inr ?_, hqm⟩
    rcases hq with rfl | hq
    exacts [hr, precede_subset_precede hr hq]

/-! ### Ages and initial sizes of the daughters -/

/-- The age of the mother at the birth of daughter `j`: the time of positive loss with exactly
`j - 1` predecessors, and `∞` when there is none. In particular the label `0` is never used. -/
noncomputable def age (w : Cadlag ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : 0 < loss w s ∧ (precede w s).encard + 1 = j), (s : ℝ≥0∞)

private theorem eq_of_encard_precede_add_one_eq (hs : (precede w s).encard + 1 = j)
    (hr : (precede w r).encard + 1 = j) : r = s :=
  eq_of_encard_precede_eq (fun h ↦ by simp [h] at hs)
    (ENat.add_left_injective_of_ne_top ENat.one_ne_top (hr.trans hs.symm))

/-- The time with `j - 1` predecessors, which has positive loss, is the age at the birth of
daughter `j`. -/
theorem age_eq (hj : (precede w s).encard + 1 = j) : age w j = s := by
  have hs : 0 < loss w s :=
    loss_pos_of_finite_precede (encard_ne_top_iff.1 fun h ↦ by simp [h] at hj)
  refine le_antisymm (iInf₂_le s ⟨hs, hj⟩) (le_iInf₂ fun r hr ↦ ?_)
  rw [eq_of_encard_precede_add_one_eq hj hr.2]

/-- The label `j` is unused exactly when no time has `j - 1` predecessors. -/
theorem age_eq_top_iff : age w j = ⊤ ↔ ∀ s, (precede w s).encard + 1 ≠ j := by
  refine ⟨fun h s hs ↦ by simp [age_eq hs] at h, fun h ↦ ?_⟩
  simp only [age, iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_and]
  exact fun s _ ↦ h s

/-- The label `j` is used exactly when some time has `j - 1` predecessors. -/
theorem age_lt_top_iff : age w j < ⊤ ↔ ∃ s, (precede w s).encard + 1 = j := by
  rw [lt_top_iff_ne_top, Ne, age_eq_top_iff]
  push Not
  rfl

/-- The label `0` is never used. -/
@[simp] theorem age_zero (w : Cadlag ℝ) : age w 0 = ⊤ :=
  age_eq_top_iff.2 fun _ h ↦ by simp at h

/-- A used label is attached to a time of positive loss. -/
theorem loss_toNNReal_age_pos (h : age w j < ⊤) : 0 < loss w (age w j).toNNReal := by
  obtain ⟨s, hj⟩ := age_lt_top_iff.1 h
  rw [age_eq hj, ENNReal.toNNReal_coe]
  exact loss_pos_of_finite_precede (encard_ne_top_iff.1 fun h ↦ by simp [h] at hj)

/-- The time attached to a used label `j` has `j - 1` predecessors. -/
theorem encard_precede_toNNReal_age (h : age w j < ⊤) :
    (precede w (age w j).toNNReal).encard + 1 = j := by
  obtain ⟨s, hj⟩ := age_lt_top_iff.1 h
  rwa [age_eq hj, ENNReal.toNNReal_coe]

/-- A time with finitely many predecessors is the age at the birth of the daughter labelled by one
more than their number. -/
theorem age_ncard_precede_add_one (hfin : (precede w s).Finite) :
    age w ((precede w s).ncard + 1) = s :=
  age_eq (by rw [Nat.cast_add, hfin.cast_ncard_eq, Nat.cast_one])

/-- The initial size of daughter `j`, the loss at `age w j`, and `0` for an unused label. -/
noncomputable def daughter (w : Cadlag ℝ) (j : ℕ) : ℝ≥0 :=
  if age w j < ⊤ then loss w (age w j).toNNReal else 0

/-- The initial size of a daughter with a used label is the loss at the time of its birth. -/
theorem daughter_of_age_lt_top (h : age w j < ⊤) : daughter w j = loss w (age w j).toNNReal :=
  ite_eq_left h

/-- An unused label has initial size `0`. -/
theorem daughter_of_age_eq_top (h : age w j = ⊤) : daughter w j = 0 :=
  ite_eq_right (by simp [h])

/-- The daughter born at the time with `j - 1` predecessors has initial size the loss there. -/
theorem daughter_eq_loss (hj : (precede w s).encard + 1 = j) : daughter w j = loss w s := by
  rw [daughter_of_age_lt_top (age_lt_top_iff.2 ⟨s, hj⟩), age_eq hj, ENNReal.toNNReal_coe]

/-- The unused label `0` has initial size `0`. -/
@[simp] theorem daughter_zero (w : Cadlag ℝ) : daughter w 0 = 0 :=
  daughter_of_age_eq_top (age_zero w)

/-- A label is used exactly when the daughter it labels has positive initial size. -/
theorem daughter_pos_iff : 0 < daughter w j ↔ age w j < ⊤ := by
  by_cases h : age w j < ⊤
  · simp [daughter_of_age_lt_top h, loss_toNNReal_age_pos h, h]
  · simp [daughter_of_age_eq_top (not_lt_top_iff.1 h), h]

/-! ### The enumeration -/

/-- Used labels are attached to times of positive loss. -/
theorem mapsTo_age : MapsTo (fun j ↦ (age w j).toNNReal) {j | age w j < ⊤} {s | 0 < loss w s} :=
  fun _ hj ↦ loss_toNNReal_age_pos hj

/-- Distinct used labels are attached to distinct times. -/
theorem injOn_age : InjOn (fun j ↦ (age w j).toNNReal) {j | age w j < ⊤} := by
  intro i hi j hj hij
  have h := encard_precede_toNNReal_age hi
  rw [show (age w i).toNNReal = (age w j).toNNReal from hij, encard_precede_toNNReal_age hj] at h
  exact_mod_cast h.symm

/-- Every time of positive loss receives a label exactly when each of them has finitely many
predecessors. -/
theorem surjOn_age_iff :
    SurjOn (fun j ↦ (age w j).toNNReal) {j | age w j < ⊤} {s | 0 < loss w s} ↔
      ∀ s, 0 < loss w s → (precede w s).Finite := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := h hs
    refine encard_ne_top_iff.1 fun htop ↦ ?_
    have := encard_precede_toNNReal_age hj
    simp [htop] at this
  · have hage := age_ncard_precede_add_one (h s hs)
    exact ⟨(precede w s).ncard + 1, by simp [hage], by simp [hage]⟩

/-- When every time of positive loss has finitely many predecessors, for instance when the path has
finitely many losses above each positive threshold (`TauCeti.GrowthFragmentation.finite_precede`),
the used labels are in bijection with the times of positive loss. -/
theorem bijOn_age (hw : ∀ s, 0 < loss w s → (precede w s).Finite) :
    BijOn (fun j ↦ (age w j).toNNReal) {j | age w j < ⊤} {s | 0 < loss w s} :=
  ⟨mapsTo_age, injOn_age, surjOn_age_iff.2 hw⟩

/-- Below a used label `j`, every positive label `i` is used, at the time `j` itself or at a time
ranked before it. -/
private theorem age_lt_top_and_mem (hi : 0 < i) (hij : i ≤ j) (hj : age w j < ⊤) :
    age w i < ⊤ ∧ ((age w i).toNNReal = (age w j).toNNReal ∨
      (age w i).toNNReal ∈ precede w (age w j).toNNReal) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (hi.trans_le hij).ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
  have hs := encard_precede_toNNReal_age hj
  rw [Nat.cast_add, Nat.cast_one] at hs
  obtain ⟨r, hr, hrm⟩ := exists_encard_precede_eq
    (ENat.add_left_injective_of_ne_top ENat.one_ne_top hs) (m := m) (by omega)
  have hage := age_eq (j := m + 1) (by rw [hrm, Nat.cast_add, Nat.cast_one])
  rw [hage, ENNReal.toNNReal_coe]
  exact ⟨hage ▸ ENNReal.coe_lt_top, hr⟩

/-- Every positive label below a used label is used. -/
theorem age_lt_top_of_le (hi : 0 < i) (hij : i ≤ j) (hj : age w j < ⊤) : age w i < ⊤ :=
  (age_lt_top_and_mem hi hij hj).1

/-- The birth of daughter `i` is ranked before the birth of daughter `j` for `0 < i < j`. -/
theorem mem_precede_toNNReal_age (hi : 0 < i) (hij : i < j) (hj : age w j < ⊤) :
    (age w i).toNNReal ∈ precede w (age w j).toNNReal := by
  obtain ⟨hit, h | h⟩ := age_lt_top_and_mem hi hij.le hj
  · exact (hij.ne (injOn_age hit hj h)).elim
  · exact h

/-- The initial sizes of the daughters decrease with their positive labels. -/
theorem daughter_antitoneOn : AntitoneOn (daughter w) (Ioi 0) := by
  intro i hi j _ hij
  by_cases hjt : age w j < ⊤
  · rcases hij.eq_or_lt with rfl | hlt
    · rfl
    rw [daughter_of_age_lt_top hjt, daughter_of_age_lt_top (age_lt_top_of_le hi hij hjt)]
    exact loss_le_loss_of_mem_precede (mem_precede_toNNReal_age hi hlt hjt)
  · rw [daughter_of_age_eq_top (not_lt_top_iff.1 hjt)]
    exact bot_le

/-- Among daughters of equal initial size, the smaller label is the later birth. -/
theorem age_lt_age_of_daughter_eq (hi : 0 < i) (hij : i < j) (hj : age w j < ⊤)
    (h : daughter w i = daughter w j) : age w j < age w i := by
  have hit := age_lt_top_of_le hi hij.le hj
  rw [daughter_of_age_lt_top hit, daughter_of_age_lt_top hj] at h
  rcases mem_precede_toNNReal_age hi hij hj with hlt | ⟨-, hlt⟩
  · exact (hlt.ne' h).elim
  · rw [← ENNReal.coe_toNNReal hj.ne, ← ENNReal.coe_toNNReal hit.ne]
    exact_mod_cast hlt

/-- When every time of positive loss has finitely many predecessors, a sum over the used labels of
a test of the age and the initial size of each daughter is the corresponding sum over the times of
positive loss. -/
theorem tsum_daughter_eq_tsum_loss (hw : ∀ s, 0 < loss w s → (precede w s).Finite)
    (f : ℝ≥0 → ℝ≥0 → ℝ≥0∞) :
    ∑' j, (if age w j < ⊤ then f (age w j).toNNReal (daughter w j) else 0) =
      ∑' s, if 0 < loss w s then f s (loss w s) else 0 := by
  calc ∑' j, (if age w j < ⊤ then f (age w j).toNNReal (daughter w j) else 0)
      = ∑' j : {j | age w j < ⊤}, f (age w j).toNNReal (loss w (age w j).toNNReal) := by
        refine (tsum_congr fun j ↦ ?_).trans (tsum_subtype {j | age w j < ⊤}
          fun j ↦ f (age w j).toNNReal (loss w (age w j).toNNReal)).symm
        by_cases h : age w j < ⊤
        · simp [h, daughter_of_age_lt_top h]
        · simp [h]
    _ = ∑' s : {s | 0 < loss w s}, f s (loss w s) :=
        ((bijOn_age hw).equiv _).tsum_eq fun s : {s | 0 < loss w s} ↦ f s (loss w s)
    _ = ∑' s, if 0 < loss w s then f s (loss w s) else 0 :=
        (tsum_subtype {s | 0 < loss w s} fun s ↦ f s (loss w s)).trans
          (tsum_congr fun s ↦ by simp [indicator])

end TauCeti.GrowthFragmentation
