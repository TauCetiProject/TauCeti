/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Moments.CenteredFiniteVariance
public import TauCeti.Probability.RandomWalk.Killed
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.Restart
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomWalk.Oscillation

/-!
# Descending ladder epochs of a real random walk

The walk `S n = position 0 n w` started at zero has its first descending ladder epoch at the first
positive time at which it leaves the half-line `allowed weak`, and each further epoch is the
first later time at which its displacement since the previous epoch leaves that half-line. For
`weak = false` the half-line is `[0, ∞)` and these are the times of the *strict* descending records
of the walk; for `weak = true` it is `(0, ∞)` and they are those of the *weak* ones. The Boolean is
thus the one of the survival test of the killed walk, a strict test going with a weak ladder: the
walk survives `n` steps from zero exactly when its first ladder epoch is later than `n`.

The epoch `ladderTime weak k` takes values in `WithTop ℕ`, a failed search giving `⊤` for this
and all later epochs. The depth `ladderDepth weak k = -S (ladderTime weak k)` below the origin
is a nonnegative real number, set to zero at an infinite epoch. Ascending ladders are the
descending ladders of the reflected walk (`TauCeti.Probability.RandomWalk.position_neg`), so they
need no separate definition.

The ladder epochs are stopping times for the filtration of past increments. At an almost surely
finite epoch the subsequent increments therefore give a copy of the walk started at zero which is
independent of the past of that epoch. As soon as the first epoch is almost surely finite, so are
all of them, and the pairs of successive time and depth increments are independent and identically
distributed. This is the case when the increments are centered with finite positive variance, and
makes the depths a renewal process.

## Main declarations

* `TauCeti.Probability.RandomWalk.ladderTime`, `TauCeti.Probability.RandomWalk.ladderDepth`,
  `TauCeti.Probability.RandomWalk.ladderIncrement`: the successive epochs and depths, and the pair
  of their increments between two epochs.
* `TauCeti.Probability.RandomWalk.natCast_lt_ladderTime_one_iff`: the first epoch is later than
  `n` exactly when the walk survives `n` steps.
* `TauCeti.Probability.RandomWalk.isStoppingTime_ladderTime`: the epochs are stopping times.
* `TauCeti.Probability.RandomWalk.ladderIncrement_eq_ladderIncrement_zero_shift_iterate`: each
  increment pair is the first one of the walk restarted at the preceding epoch.
* `TauCeti.Probability.RandomWalk.ladderTime_add_fst_ladderIncrement`,
  `TauCeti.Probability.RandomWalk.ladderDepth_add_snd_ladderIncrement`: a finite epoch and its
  depth are the preceding ones plus the increments.
* `TauCeti.Probability.RandomWalk.iIndepFun_ladderIncrement`,
  `TauCeti.Probability.RandomWalk.identDistrib_ladderIncrement`: the increment pairs are i.i.d.
* `MeasureTheory.Measure.CenteredFiniteVariance.ae_forall_ladderTime_ne_top`: for centered
  increments of finite positive variance, almost surely all epochs are finite.

## References

* F. Caravenna and L. Chaumont, *An invariance principle for random walk bridges conditioned to
  stay positive*, arXiv:1204.6148v2, Section 3.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, second
  edition, Wiley, 1971, Chapter XII.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.RandomWalk

variable {weak : Bool} {k m n : ℕ} {w : ℕ → ℝ}

/-! ### Ladder epochs -/

/-- The successive descending ladder epochs of the walk started at zero: the zeroth epoch is `0`,
and the next one is the first time after the current epoch `m` at which the displacement since
time `m` is outside `allowed weak`. The ladder is the weak one for `weak = true` and the strict one
for `weak = false`. The epoch is `⊤` if there is no such time, or if the current epoch is `⊤`. -/
def ladderTime (weak : Bool) : ℕ → (ℕ → ℝ) → WithTop ℕ
  | 0, _ => 0
  | k + 1, w => (ladderTime weak k w).recTopCoe ⊤ fun m : ℕ ↦
      hittingAfter (fun j ↦ position 0 j w - position 0 m w) (allowed weak)ᶜ (m + 1)

@[simp]
theorem ladderTime_zero (weak : Bool) (w : ℕ → ℝ) : ladderTime weak 0 w = 0 := (rfl)

/-- After a failed search all further epochs are infinite. -/
theorem ladderTime_succ_of_eq_top (h : ladderTime weak k w = ⊤) :
    ladderTime weak (k + 1) w = ⊤ := by
  rw [ladderTime, h, WithTop.recTopCoe_top]

/-- After the finite epoch `m`, the next one is the first later time at which the displacement
since time `m` is outside the allowed half-line. -/
theorem ladderTime_succ_of_eq_natCast (h : ladderTime weak k w = m) :
    ladderTime weak (k + 1) w =
      hittingAfter (fun j ↦ position 0 j w - position 0 m w) (allowed weak)ᶜ (m + 1) := by
  rw [ladderTime, h, WithTop.recTopCoe_natCast]

/-- The first epoch is the first positive time at which the walk is outside the allowed
half-line. -/
theorem ladderTime_one (weak : Bool) (w : ℕ → ℝ) :
    ladderTime weak 1 w = hittingAfter (fun j ↦ position 0 j w) (allowed weak)ᶜ 1 := by
  simpa using ladderTime_succ_of_eq_natCast ((ladderTime_zero weak w).trans Nat.cast_zero.symm)

/-- The first descent occurs at time `n` exactly when the walk leaves the allowed half-line
at `n` after staying in it at all earlier positive times. -/
theorem ladderTime_one_eq_natCast_iff :
    ladderTime weak 1 w = n ↔ 1 ≤ n ∧ position 0 n w ∉ allowed weak ∧
      ∀ j ∈ Ico 1 n, position 0 j w ∈ allowed weak := by
  simp [ladderTime_one, hittingAfter_eq_natCast_iff]

/-- The next epoch is at most `n` exactly when the current epoch `m` is finite and the displacement
since time `m` is outside the allowed half-line at some time in `(m, n]`. -/
theorem ladderTime_succ_le_natCast_iff :
    ladderTime weak (k + 1) w ≤ n ↔ ∃ m : ℕ, ladderTime weak k w = m ∧
      ∃ j ∈ Ioc m n, position 0 j w - position 0 m w ∉ allowed weak := by
  by_cases h : ladderTime weak k w = ⊤
  · simp [ladderTime_succ_of_eq_top h, h]
  · obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast h
    simp [ladderTime_succ_of_eq_natCast hm, hm, hittingAfter_le_natCast_iff]

/-- The next epoch is `n` exactly when the current epoch `m` is finite and `n` is the first time
after `m` at which the displacement since time `m` is outside the allowed half-line. -/
theorem ladderTime_succ_eq_natCast_iff :
    ladderTime weak (k + 1) w = n ↔ ∃ m : ℕ, ladderTime weak k w = m ∧ m < n ∧
      position 0 n w - position 0 m w ∉ allowed weak ∧
      ∀ j ∈ Ioo m n, position 0 j w - position 0 m w ∈ allowed weak := by
  by_cases h : ladderTime weak k w = ⊤
  · simp [ladderTime_succ_of_eq_top h, h]
  · obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast h
    simp [ladderTime_succ_of_eq_natCast hm, hm, hittingAfter_eq_natCast_iff]

/-- **Survival and the first ladder epoch.** The walk survives `n` steps from zero exactly when
its first ladder epoch is later than `n`. -/
theorem natCast_lt_ladderTime_one_iff :
    n < ladderTime weak 1 w ↔ w ∈ survives weak 0 n := by
  rw [← not_le, ladderTime_one, hittingAfter_le_natCast_iff]
  simp

/-- A finite epoch is followed by a later one, possibly infinite. -/
theorem ladderTime_lt_ladderTime_succ (h : ladderTime weak k w ≠ ⊤) :
    ladderTime weak k w < ladderTime weak (k + 1) w := by
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast h
  rw [hm, ← not_le, ladderTime_succ_le_natCast_iff]
  simp [hm]

/-- The epochs are ordered. -/
theorem monotone_ladderTime (weak : Bool) (w : ℕ → ℝ) :
    Monotone fun k ↦ ladderTime weak k w := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases h : ladderTime weak k w = ⊤
  · rw [ladderTime_succ_of_eq_top h]
    exact le_top
  · exact (ladderTime_lt_ladderTime_succ h).le

/-- At every time there is a last ladder epoch at or before it. -/
theorem exists_ladderTime_le_lt_succ (weak : Bool) (n : ℕ) (w : ℕ → ℝ) :
    ∃ k, ladderTime weak k w ≤ n ∧ n < ladderTime weak (k + 1) w := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simpa using ladderTime_lt_ladderTime_succ (weak := weak) (k := 0) (w := w) (by simp)
  | succ n ih =>
    obtain ⟨k, hk, hk'⟩ := ih
    by_cases h : ladderTime weak (k + 1) w = ⊤
    · exact ⟨k, hk.trans (Nat.cast_le.mpr n.le_succ), h ▸ WithTop.natCast_lt_top _⟩
    obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast h
    rw [hm, Nat.cast_lt] at hk'
    rcases (Nat.succ_le_of_lt hk').eq_or_lt with he | hlt
    · have heq : ladderTime weak (k + 1) w = ↑(n + 1) := by rw [hm, ← he]
      exact ⟨k + 1, heq.le, heq ▸ ladderTime_lt_ladderTime_succ h⟩
    · exact ⟨k, hk.trans (Nat.cast_le.mpr n.le_succ), by rw [hm, Nat.cast_lt]; exact hlt⟩

/-- Two ladder indices with the same finite epoch coincide. -/
theorem eq_of_ladderTime_eq_natCast (hk : ladderTime weak k w = n)
    (hm : ladderTime weak m w = n) : k = m := by
  have aux {i j : ℕ} (hi : ladderTime weak i w = n) (hj : ladderTime weak j w = n) :
      ¬ i < j := by
    intro hij
    have hlt := (ladderTime_lt_ladderTime_succ (hi ▸ WithTop.natCast_ne_top n)).trans_le
      (monotone_ladderTime weak w hij)
    exact hlt.ne (hi.trans hj.symm)
  exact le_antisymm (not_lt.mp (aux hm hk)) (not_lt.mp (aux hk hm))

/-- **Restarting at an epoch.** After the finite epoch `m`, the next epoch is `m` plus the first
epoch of the walk whose increments are those from time `m` on. Both sides are `⊤` if that walk has
no finite first epoch. -/
theorem ladderTime_succ_eq_ladderTime_one_shift_iterate_add (h : ladderTime weak k w = m) :
    ladderTime weak (k + 1) w = ladderTime weak 1 ((shift ℝ)^[m] w) + m := by
  rw [ladderTime_succ_of_eq_natCast h, add_comm m, hittingAfter_coord_add, ladderTime_one]
  congr 2
  ext j
  rw [shift_iterate_apply, add_comm j, position_add_sub_position]

/-! ### Ladder depths -/

/-- The depth below the origin of the walk at its `k`-th descending ladder epoch, set to zero at an
infinite epoch. -/
def ladderDepth (weak : Bool) (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 :=
  (-position 0 (ladderTime weak k w).untop₀ w).toNNReal

theorem ladderDepth_def (weak : Bool) (k : ℕ) (w : ℕ → ℝ) :
    ladderDepth weak k w = (-position 0 (ladderTime weak k w).untop₀ w).toNNReal :=
  (rfl)

@[simp]
theorem ladderDepth_zero (weak : Bool) (w : ℕ → ℝ) : ladderDepth weak 0 w = 0 := by
  simp [ladderDepth]

theorem ladderDepth_of_eq_top (h : ladderTime weak k w = ⊤) : ladderDepth weak k w = 0 := by
  simp [ladderDepth, h]

/-- The walk is at or below the origin at each finite epoch. -/
theorem position_nonpos_of_ladderTime_eq (h : ladderTime weak k w = m) :
    position 0 m w ≤ 0 := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := by simpa [eq_comm] using h
    simp
  | succ k ih =>
    obtain ⟨l, hl, -, hS, -⟩ := ladderTime_succ_eq_natCast_iff.1 h
    have hneg : position 0 m w - position 0 l w ≤ 0 :=
      not_lt.1 fun hpos ↦ hS (Ioi_subset_allowed weak hpos)
    linarith [ih hl]

/-- At a finite epoch `m` the depth is minus the position of the walk. -/
theorem coe_ladderDepth_of_eq_natCast (h : ladderTime weak k w = m) :
    (ladderDepth weak k w : ℝ) = -position 0 m w := by
  rw [ladderDepth, h, WithTop.untop₀_natCast, Nat.cast_id,
    Real.coe_toNNReal _ (neg_nonneg.2 (position_nonpos_of_ladderTime_eq h))]

/-- Between the finite epoch `m` and the next one, also finite, the depth increases by the first
depth of the walk whose increments are those from time `m` on. -/
theorem ladderDepth_succ_eq_add (h : ladderTime weak k w = m)
    (h' : ladderTime weak (k + 1) w ≠ ⊤) :
    ladderDepth weak (k + 1) w =
      ladderDepth weak k w + ladderDepth weak 1 ((shift ℝ)^[m] w) := by
  have hadd := ladderTime_succ_eq_ladderTime_one_shift_iterate_add h
  obtain ⟨j, hj⟩ := WithTop.exists_eq_natCast (WithTop.add_ne_top.1 (hadd ▸ h')).1
  rw [hj, ← Nat.cast_add] at hadd
  rw [← NNReal.coe_inj, NNReal.coe_add, coe_ladderDepth_of_eq_natCast hadd,
    coe_ladderDepth_of_eq_natCast h, coe_ladderDepth_of_eq_natCast hj, add_comm j,
    ← position_add_sub_position 0]
  ring

/-- A nonzero first weak depth is already the first strict depth. -/
theorem ladderDepth_false_one_of_ne_zero (h : ladderDepth true 1 w ≠ 0) :
    ladderDepth false 1 w = ladderDepth true 1 w := by
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast (mt ladderDepth_of_eq_top h)
  have hweak := ladderTime_one_eq_natCast_iff.1 hn
  simp only [allowed_true, mem_Ioi, not_lt] at hweak
  obtain ⟨hn₁, hle, hpos⟩ := hweak
  have hlt : position 0 n w < 0 := hle.lt_of_ne fun he ↦ h (by simp [ladderDepth_def, hn, he])
  have hs : ladderTime false 1 w = n := by
    simp only [ladderTime_one_eq_natCast_iff, allowed_false, mem_Ici, not_le]
    exact ⟨hn₁, hlt, fun j hj ↦ (hpos j hj).le⟩
  rw [ladderDepth_def, ladderDepth_def, hn, hs]

/-- After a first weak descent back to zero, the first strict depth is that of the walk
restarted at the tie. This includes paths that never go strictly below zero. -/
theorem ladderDepth_false_one_of_eq_zero (hn : ladderTime true 1 w = n)
    (h : ladderDepth true 1 w = 0) :
    ladderDepth false 1 w = ladderDepth false 1 ((shift ℝ)^[n] w) := by
  have hz : position 0 n w = 0 := by
    have he := coe_ladderDepth_of_eq_natCast hn
    simpa [h, eq_comm] using he
  have hp (j : ℕ) : position 0 (j + n) w = position 0 j ((shift ℝ)^[n] w) := by
    rw [add_comm, ← position_add_sub_position 0, hz, sub_zero]
  have ht : ladderTime false 1 w = ladderTime false 1 ((shift ℝ)^[n] w) + n := by
    rw [ladderTime_one, ← hittingAfter_eq_of_le_hittingAfter (Nat.le_add_left 1 n),
      add_comm n, hittingAfter_coord_add, ladderTime_one]
    · congr 2
      ext j
      rw [shift_iterate_apply, hp]
    · apply Function.le_hittingAfter
      intro j hj hj'
      rw [WithTop.coe_le_coe]
      simp only [allowed_false, mem_compl_iff, mem_Ici, not_le] at hj'
      by_contra! hle
      rcases (Nat.le_of_lt_succ hle).eq_or_lt with rfl | hlt
      · exact hj'.ne hz
      · have hpos := (ladderTime_one_eq_natCast_iff.1 hn).2.2 j ⟨hj, hlt⟩
        rw [allowed_true, mem_Ioi] at hpos
        exact hj'.not_ge hpos.le
  by_cases htop : ladderTime false 1 ((shift ℝ)^[n] w) = ⊤
  · rw [ladderDepth_of_eq_top htop, ladderDepth_of_eq_top (by rw [ht, htop, WithTop.top_add])]
  obtain ⟨j, hj⟩ := WithTop.exists_eq_natCast htop
  rw [hj, ← Nat.cast_add] at ht
  rw [← NNReal.coe_inj, coe_ladderDepth_of_eq_natCast ht, coe_ladderDepth_of_eq_natCast hj, hp]

/-- The pair of the time and depth increments between the epochs `k` and `k + 1`. It is meaningful
where both epochs are finite. -/
def ladderIncrement (weak : Bool) (k : ℕ) (w : ℕ → ℝ) : ℕ × ℝ≥0 :=
  ((ladderTime weak (k + 1) w).untop₀ - (ladderTime weak k w).untop₀,
    ladderDepth weak (k + 1) w - ladderDepth weak k w)

theorem ladderIncrement_def (weak : Bool) (k : ℕ) (w : ℕ → ℝ) :
    ladderIncrement weak k w =
      ((ladderTime weak (k + 1) w).untop₀ - (ladderTime weak k w).untop₀,
        ladderDepth weak (k + 1) w - ladderDepth weak k w) :=
  (rfl)

/-- The first increment pair consists of the first epoch and the first depth. -/
@[simp]
theorem ladderIncrement_zero (weak : Bool) (w : ℕ → ℝ) :
    ladderIncrement weak 0 w =
      ((ladderTime weak 1 w).untop₀, ladderDepth weak 1 w) := by
  simp [ladderIncrement]

/-- **Each increment pair is a first one.** From the finite epoch `m` on, the increment pair is the
first increment pair of the walk whose increments are those from time `m` on. If the next epoch is
infinite, both pairs are zero. -/
theorem ladderIncrement_eq_ladderIncrement_zero_shift_iterate (h : ladderTime weak k w = m) :
    ladderIncrement weak k w = ladderIncrement weak 0 ((shift ℝ)^[m] w) := by
  have hadd := ladderTime_succ_eq_ladderTime_one_shift_iterate_add h
  rw [ladderIncrement_zero, ladderIncrement_def]
  by_cases hT : ladderTime weak 1 ((shift ℝ)^[m] w) = ⊤
  · rw [hT, WithTop.top_add] at hadd
    simp [hadd, hT, ladderDepth_of_eq_top]
  · have h' : ladderTime weak (k + 1) w ≠ ⊤ :=
      hadd ▸ WithTop.add_ne_top.2 ⟨hT, WithTop.natCast_ne_top m⟩
    rw [ladderDepth_succ_eq_add h h', add_tsub_cancel_left, hadd, h,
      WithTop.untop₀_add hT (WithTop.natCast_ne_top m), WithTop.untop₀_natCast, Nat.cast_id,
      Nat.add_sub_cancel]

/-- A finite epoch is the preceding epoch plus the time increment between them. -/
theorem ladderTime_add_fst_ladderIncrement (h : ladderTime weak (k + 1) w ≠ ⊤) :
    ladderTime weak k w + (ladderIncrement weak k w).1 = ladderTime weak (k + 1) w := by
  have hle : ladderTime weak k w ≤ ladderTime weak (k + 1) w :=
    monotone_ladderTime weak w k.le_succ
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast h
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast (ne_top_of_le_ne_top h hle)
  rw [hn, hm, Nat.cast_le] at hle
  simp only [ladderIncrement_def, hn, hm, WithTop.untop₀_natCast, Nat.cast_id]
  exact_mod_cast Nat.add_sub_cancel' hle

/-- The depth at a finite epoch is the depth at the preceding epoch plus the depth increment
between them. -/
theorem ladderDepth_add_snd_ladderIncrement (h : ladderTime weak (k + 1) w ≠ ⊤) :
    ladderDepth weak k w + (ladderIncrement weak k w).2 = ladderDepth weak (k + 1) w := by
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast
    (ne_top_of_le_ne_top h (monotone_ladderTime weak w k.le_succ))
  rw [ladderIncrement_def, ladderDepth_succ_eq_add hm h, add_tsub_cancel_left]

/-! ### Measurability -/

/-- The ladder epochs are stopping times for the filtration of past increments. -/
theorem isStoppingTime_ladderTime (weak : Bool) (k : ℕ) :
    IsStoppingTime pastSteps (ladderTime weak k) := by
  induction k with
  | zero => exact isStoppingTime_const pastSteps 0
  | succ k ih =>
    intro n
    rw [← Nat.cast_withTop]
    have hset : {w | ladderTime weak (k + 1) w ≤ n} = ⋃ m ≤ n, ⋃ j ∈ Ioc m n,
        {w | ladderTime weak k w = m} ∩
          {w | position 0 j w - position 0 m w ∈ (allowed weak)ᶜ} := by
      ext w
      simp only [mem_ofPred_eq, ladderTime_succ_le_natCast_iff, mem_iUnion, mem_inter_iff,
        mem_compl_iff, exists_prop]
      grind
    rw [hset]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun hm ↦ MeasurableSet.iUnion
      fun j ↦ MeasurableSet.iUnion fun hj ↦ ?_
    exact (pastSteps.mono hm _ (ih.measurableSet_eq_natCast m)).inter
      (((adapted_position 0).measurable_le hj.2).sub ((adapted_position 0).measurable_le hm)
        (measurableSet_allowed weak).compl)

@[fun_prop]
theorem measurable_ladderTime (weak : Bool) (k : ℕ) : Measurable (ladderTime weak k) :=
  (isStoppingTime_ladderTime weak k).measurable'

/-- The `k`-th depth is known at the `k`-th epoch. -/
theorem measurable_measurableSpace_ladderDepth (weak : Bool) (k : ℕ) :
    Measurable[(isStoppingTime_ladderTime weak k).measurableSpace] (ladderDepth weak k) := by
  classical
  have hτ := isStoppingTime_ladderTime weak k
  have heq : ladderDepth weak k = fun w ↦
      if ladderTime weak k w = ⊤ then 0
      else (-stoppedValue (position 0) (ladderTime weak k) w).toNNReal := by
    ext w
    split_ifs with h
    · rw [ladderDepth_of_eq_top h]
    · obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast h
      rw [ladderDepth, stoppedValue_of_eq_natCast hm, hm, WithTop.untop₀_natCast, Nat.cast_id]
  rw [heq]
  exact Measurable.ite (hτ.measurable (measurableSet_singleton ⊤)) measurable_const
    ((adapted_position 0).measurable_stoppedValue hτ).neg.real_toNNReal

@[fun_prop]
theorem measurable_ladderDepth (weak : Bool) (k : ℕ) : Measurable (ladderDepth weak k) :=
  (measurable_measurableSpace_ladderDepth weak k).mono
    (isStoppingTime_ladderTime weak k).measurableSpace_le le_rfl

/-- The `k`-th increment pair is known at the epoch `k + 1`. -/
theorem measurable_measurableSpace_ladderIncrement (weak : Bool) (k : ℕ) :
    Measurable[(isStoppingTime_ladderTime weak (k + 1)).measurableSpace]
      (ladderIncrement weak k) := by
  have hle := (isStoppingTime_ladderTime weak k).measurableSpace_mono
    (isStoppingTime_ladderTime weak (k + 1)) fun w ↦ monotone_ladderTime weak w k.le_succ
  have huntop : Measurable fun t : WithTop ℕ ↦ t.untop₀ := by fun_prop
  exact ((huntop.comp (isStoppingTime_ladderTime weak (k + 1)).measurable).sub
    (huntop.comp ((isStoppingTime_ladderTime weak k).measurable.mono hle le_rfl))).prodMk
    ((measurable_measurableSpace_ladderDepth weak (k + 1)).sub
      ((measurable_measurableSpace_ladderDepth weak k).mono hle le_rfl))

@[fun_prop]
theorem measurable_ladderIncrement (weak : Bool) (k : ℕ) :
    Measurable (ladderIncrement weak k) :=
  (measurable_measurableSpace_ladderIncrement weak k).mono
    (isStoppingTime_ladderTime weak (k + 1)).measurableSpace_le le_rfl

/-! ### Regeneration at the ladder epochs -/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- If the first ladder epoch is almost surely finite, then almost surely all of them are. -/
theorem ae_forall_ladderTime_ne_top
    (hfin : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) :
    ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ ↦ μ, ∀ k, ladderTime weak k w ≠ ⊤ := by
  refine ae_all_iff.2 fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have hlaw := (isStoppingTime_ladderTime weak k).hasLaw_stoppedValue_shift_iterate ih
    filter_upwards [ih, hlaw.ae hfin] with w hw hw'
    obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast hw
    rw [stoppedValue_of_eq_natCast hm] at hw'
    rw [ladderTime_succ_eq_ladderTime_one_shift_iterate_add hm]
    exact WithTop.add_ne_top.2 ⟨hw', WithTop.natCast_ne_top m⟩

/-- Almost surely, each increment pair is the first one of the walk restarted at the preceding
epoch. -/
private theorem ladderIncrement_ae_eq_comp_stoppedValue_shift_iterate
    (hfin : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    ladderIncrement weak k =ᵐ[Measure.infinitePi fun _ : ℕ ↦ μ] ladderIncrement weak 0 ∘
      stoppedValue (fun n w ↦ (shift ℝ)^[n] w) (ladderTime weak k) := by
  filter_upwards [ae_forall_ladderTime_ne_top hfin] with w hw
  obtain ⟨m, hm⟩ := WithTop.exists_eq_natCast (hw k)
  rw [comp_apply, stoppedValue_of_eq_natCast hm]
  exact ladderIncrement_eq_ladderIncrement_zero_shift_iterate hm

/-- If the first ladder epoch is almost surely finite, the pairs of successive time and depth
increments all have the law of the first epoch and depth. -/
theorem identDistrib_ladderIncrement
    (hfin : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    IdentDistrib (ladderIncrement weak k) (ladderIncrement weak 0)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hlaw := (isStoppingTime_ladderTime weak k).hasLaw_stoppedValue_shift_iterate
    ((ae_forall_ladderTime_ne_top hfin).mono fun w hw ↦ hw k)
  exact (IdentDistrib.of_ae_eq (measurable_ladderIncrement weak k).aemeasurable
    (ladderIncrement_ae_eq_comp_stoppedValue_shift_iterate hfin k)).trans
      ((hlaw.identDistrib HasLaw.id).comp (measurable_ladderIncrement weak 0))

/-- If the first ladder epoch is almost surely finite, each increment pair is independent of the
events known at the preceding epoch. -/
theorem indep_comap_ladderIncrement
    (hfin : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) (k : ℕ) :
    Indep (.comap (ladderIncrement weak k) inferInstance)
      (isStoppingTime_ladderTime weak k).measurableSpace
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hind := (isStoppingTime_ladderTime weak k).indep_stoppedValue_shift_iterate
    ((ae_forall_ladderTime_ne_top hfin).mono fun w hw ↦ hw k)
  exact (indep_of_indep_of_le_left hind (MeasurableSpace.comap_le_comap_of_eq_comp _
    (measurable_ladderIncrement weak 0) rfl)).comap_congr_left
      (ladderIncrement_ae_eq_comp_stoppedValue_shift_iterate hfin k).symm

/-- **The ladder increments are independent.** If the first ladder epoch is almost surely finite,
the pairs of successive time and depth increments are mutually independent. By
`TauCeti.Probability.RandomWalk.identDistrib_ladderIncrement` they are identically distributed. -/
theorem iIndepFun_ladderIncrement
    (hfin : ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ ↦ μ, ladderTime weak 1 w ≠ ⊤) :
    iIndepFun (ladderIncrement weak) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  -- The increments are adapted to the filtration of the events known at the epochs.
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun k ↦ (isStoppingTime_ladderTime weak (k + 1)).measurableSpace
      mono' := fun _ _ h ↦ (isStoppingTime_ladderTime weak _).measurableSpace_mono
        (isStoppingTime_ladderTime weak _) fun w ↦
          monotone_ladderTime weak w (Nat.succ_le_succ h)
      le' := fun k ↦ (isStoppingTime_ladderTime weak (k + 1)).measurableSpace_le }
  have hX : Adapted ℱ (ladderIncrement weak) := measurable_measurableSpace_ladderIncrement weak
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s B hB ↦ ?_
  exact hX.measure_biInter_preimage_eq_prod (n := s.sup id + 1)
    (fun i _ ↦ indep_comap_ladderIncrement hfin (i + 1))
    (fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hB

end TauCeti.Probability.RandomWalk

namespace MeasureTheory.Measure.CenteredFiniteVariance

open TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ}

/-- **Finite ladder epochs.** For centered increments with finite positive variance, almost surely
all ladder epochs of the walk are finite, for the strict and for the weak ladder. -/
theorem ae_forall_ladderTime_ne_top (h : μ.CenteredFiniteVariance) (weak : Bool) :
    ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∀ k, ladderTime weak k w ≠ ⊤ := by
  by_cases hμ : IsProbabilityMeasure μ
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ μ) fun h ↦ hμ (h 0)]
  refine TauCeti.Probability.RandomWalk.ae_forall_ladderTime_ne_top ?_
  filter_upwards [h.ae_not_bddBelow_range_position 0] with w hw htop
  refine hw ⟨0, forall_mem_range.2 fun n ↦ ?_⟩
  -- If the first epoch is infinite, the walk survives forever, so it is bounded below by zero.
  have hsurv : w ∈ survives weak 0 n :=
    natCast_lt_ladderTime_one_iff.1 (htop ▸ WithTop.natCast_lt_top n)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have := mem_survives.1 hsurv n ⟨hn, le_rfl⟩
    cases weak
    · simpa using this
    · exact (by simpa using this : 0 < position 0 n w).le

end MeasureTheory.Measure.CenteredFiniteVariance
