/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime

/-!
# The first meeting time of two processes

Two processes `X` and `Y` with values in `α` *meet* at time `n` when `X n ω = Y n ω`. Their first
meeting time

```text
τ := inf {n ≥ 0 | X n = Y n}   (τ = ⊤ if they never meet)
```

is the first entrance of the pair process `(X, Y)` into the diagonal of `α × α`, that is
`fun ω ↦ Function.hittingAfter (fun n ↦ (X n ω, Y n ω)) (Set.diagonal α) 0`. More generally, for a
process `u` with values in `α × α` the meeting time of its two coordinates is
`fun ω ↦ Function.hittingAfter (u · ω) (Set.diagonal α) 0`; on a path space `ℕ → α × α` it is the
entrance time of the coordinate process `fun n ω ↦ ω n`. Meeting times are the switching times of
coupling constructions, which follow one process until the two meet and the other one from then on.

This file translates the meeting time in discrete time into the elementary events of meeting by a
given time, and shows that it is a stopping time.

## Main statements

* `MeasureTheory.hittingAfter_diagonal_le_iff`, `MeasureTheory.lt_hittingAfter_diagonal_iff`: the
  meeting time is at most `n` exactly when the coordinates agree at some time `k ≤ n`, and it is
  larger than `n` exactly when they differ at every time `k ≤ n`.
* `MeasureTheory.hittingAfter_diagonal_eq_coe_iff`: the coordinates first meet at time `n` exactly
  when they agree at time `n` and differ at every earlier time.
* `MeasureTheory.hittingAfter_diagonal_ne_top_iff`: the meeting time is finite exactly when the
  coordinates agree at some time.
* `MeasureTheory.Adapted.isStoppingTime_hittingAfter_diagonal`: if `X` and `Y` are adapted to a
  filtration, their first meeting time after any time is a stopping time of it; in particular the
  first meeting time is a stopping time of the joint natural filtration.

## References

* T. Lindvall, *Lectures on the Coupling Method*, Wiley (1992), Chapter II.
-/

public section

open Set

namespace MeasureTheory

section DiscreteTime

variable {Ω α : Type*} {u : ℕ → Ω → α × α} {ω : Ω} {n : ℕ}

/-- The meeting time of the two coordinates of `u` is at most `n` exactly when they agree at some
time `k ≤ n`. -/
theorem hittingAfter_diagonal_le_iff :
    Function.hittingAfter (u · ω) (diagonal α) 0 ≤ n ↔ ∃ k ≤ n, (u k ω).1 = (u k ω).2 := by
  rw [Nat.cast_withTop, Function.hittingAfter_le_iff]
  simp [mem_diagonal_iff]

/-- The meeting time of the two coordinates of `u` is larger than `n` exactly when they differ at
every time `k ≤ n`. -/
theorem lt_hittingAfter_diagonal_iff :
    (n : WithTop ℕ) < Function.hittingAfter (u · ω) (diagonal α) 0 ↔
      ∀ k ≤ n, (u k ω).1 ≠ (u k ω).2 := by
  rw [← not_le, hittingAfter_diagonal_le_iff]
  simp

/-- The meeting time of the two coordinates of `u` is finite exactly when they agree at some
time. -/
theorem hittingAfter_diagonal_ne_top_iff :
    Function.hittingAfter (u · ω) (diagonal α) 0 ≠ ⊤ ↔ ∃ k, (u k ω).1 = (u k ω).2 := by
  simp [Function.hittingAfter_eq_top_iff, mem_diagonal_iff]

/-- **The first meeting time.** The two coordinates of `u` first meet at time `n` exactly when they
agree at time `n` and differ at every earlier time. -/
theorem hittingAfter_diagonal_eq_coe_iff :
    Function.hittingAfter (u · ω) (diagonal α) 0 = n ↔
      (u n ω).1 = (u n ω).2 ∧ ∀ k < n, (u k ω).1 ≠ (u k ω).2 := by
  constructor
  · intro h
    have hne : ∀ k < n, (u k ω).1 ≠ (u k ω).2 := fun k hk =>
      lt_hittingAfter_diagonal_iff.1 (h ▸ WithTop.coe_lt_coe.2 hk) k le_rfl
    obtain ⟨k, hk, hkm⟩ := hittingAfter_diagonal_le_iff.1 h.le
    rcases hk.lt_or_eq with hlt | rfl
    · exact absurd hkm (hne k hlt)
    · exact ⟨hkm, hne⟩
  · rintro ⟨hn, hne⟩
    refine le_antisymm (hittingAfter_diagonal_le_iff.2 ⟨n, le_rfl, hn⟩) (not_lt.1 fun h => ?_)
    obtain ⟨k, hk, hkm⟩ := Function.hittingAfter_lt_iff.1 (Nat.cast_withTop n ▸ h)
    exact hne k hk.2 (mem_diagonal_iff.1 hkm)

end DiscreteTime

variable {Ω ι α : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] [Countable ι]
  [MeasurableSpace α] [MeasurableEq α] {m : MeasurableSpace Ω} {F : Filtration ι m}
  {X Y : ι → Ω → α}

/-- **The first meeting time is a stopping time.** If `X` and `Y` are adapted to `F`, then the
first time at least `i` at which `X` and `Y` agree is a stopping time of `F`. In particular the
first meeting time of two processes is a stopping time of their joint natural filtration. -/
theorem Adapted.isStoppingTime_hittingAfter_diagonal (hX : Adapted F X) (hY : Adapted F Y)
    (i : ι) : IsStoppingTime F
      (fun ω ↦ Function.hittingAfter (fun n ↦ (X n ω, Y n ω)) (diagonal α) i) :=
  Adapted.isStoppingTime_hittingAfter (fun n => (hX n).prodMk (hY n)) measurableSet_diagonal

end MeasureTheory
