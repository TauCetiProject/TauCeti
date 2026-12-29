/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.OptimalStopping.Secretary.RelativeRanks
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Rules that wait for a given relative rank

The optimal rules of the secretary problem and of its variants have the same form: pass over the
first `k` of the `n` candidates, and then take the first candidate `j` whose relative rank `R j`
lies in a target set `S j`, or the last candidate `n - 1` if there is none. This file defines the
rule, `TauCeti.rankRule n k S R`. The target is `{0}` for the best candidate, `{1}` for the second
best one, and `{0, j}` for the best or the worst one.

## Main definitions

* `TauCeti.rankRule n k S R`: the first `j ∈ [k, n - 1]` with `R j ∈ S j`, and `n - 1` if there is
  none.

## Main results

* `TauCeti.le_rankRule`, `TauCeti.rankRule_le`, `TauCeti.rankRule_eq_iff`: for `k ≤ n - 1` the rule
  stops at a time in `[k, n - 1]`, and it stops at a given `i` in this range exactly when no
  candidate in `[k, i)` has its relative rank in the target and candidate `i` does, unless
  `i = n - 1`.
* `TauCeti.isStoppingTime_rankRule`: the rule is a stopping time of the rank filtration.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {n k i : ℕ} {S : ℕ → Set ℕ} {R : ℕ → Ω → ℕ} {ω : Ω}

/-- The rule for `n` candidates that passes over the candidates `0, …, k - 1` and then takes the
first candidate `j ∈ [k, n - 1]` whose relative rank `R j` lies in `S j`, and the last candidate
`n - 1` if there is none. -/
noncomputable def rankRule (n k : ℕ) (S : ℕ → Set ℕ) (R : ℕ → Ω → ℕ) : Ω → WithTop ℕ :=
  fun ω ↦ (Function.hittingBtwn (fun j ↦ (j, R j ω)) {x | x.2 ∈ S x.1} k (n - 1) : ℕ)

/-- The rule unfolded as a hitting time of the pairs of a time and the relative rank at that
time. -/
theorem rankRule_apply (n k : ℕ) (S : ℕ → Set ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    rankRule n k S R ω =
      (Function.hittingBtwn (fun j ↦ (j, R j ω)) {x | x.2 ∈ S x.1} k (n - 1) : ℕ) :=
  (rfl)

/-- If the target `s` is the same for all candidates, the rule is the hitting time of `s` by the
relative ranks. -/
theorem rankRule_const_apply (n k : ℕ) (s : Set ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    rankRule n k (fun _ ↦ s) R ω = (Function.hittingBtwn (R · ω) s k (n - 1) : ℕ) :=
  (rfl)

/-- The rule stops at the last candidate at the latest. -/
theorem rankRule_le (n k : ℕ) (S : ℕ → Set ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    rankRule n k S R ω ≤ (n - 1 : ℕ) := by
  rw [rankRule_apply, Nat.cast_le]
  exact Function.hittingBtwn_le _ _ _ _

/-- For `k ≤ n - 1` the rule passes over the first `k` candidates. -/
theorem le_rankRule (hk : k ≤ n - 1) (S : ℕ → Set ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    (k : WithTop ℕ) ≤ rankRule n k S R ω := by
  rw [rankRule_apply, Nat.cast_le]
  exact Function.start_le_hittingBtwn hk

/-- If the rule passes over at least `n - 1` candidates, it always stops at `n - 1`, the last
candidate when `n ≥ 1`. -/
@[simp]
theorem rankRule_of_le (hk : n - 1 ≤ k) (S : ℕ → Set ℕ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    rankRule n k S R ω = (n - 1 : ℕ) := by
  rw [rankRule_apply, Function.hittingBtwn_of_le hk]

/-- For `k ≤ n - 1` the rule stops at `i` exactly when `k ≤ i ≤ n - 1`, the relative rank of
candidate `i` lies in `S i` unless `i` is the last candidate `n - 1`, and no candidate `j` with
`k ≤ j < i` has its relative rank in `S j`. -/
theorem rankRule_eq_iff (hk : k ≤ n - 1) :
    rankRule n k S R ω = (i : WithTop ℕ) ↔
      i ∈ Set.Icc k (n - 1) ∧ (i < n - 1 → R i ω ∈ S i) ∧ ∀ j ∈ Set.Ico k i, R j ω ∉ S j := by
  simp only [rankRule_apply, Nat.cast_inj, Function.hittingBtwn_eq_iff hk, Set.mem_ofPred_eq]

/-- A candidate `i ≥ k` whom the rule passes over does not have its relative rank in `S i`. -/
theorem rank_notMem_of_lt_rankRule (hi : k ≤ i) (h : (i : WithTop ℕ) < rankRule n k S R ω) :
    R i ω ∉ S i := by
  rw [rankRule_apply, Nat.cast_lt] at h
  exact Function.notMem_of_lt_hittingBtwn (f := fun j ↦ (j, R j ω)) hi h

/-- For measurable relative ranks, the rule is a stopping time of the rank filtration. -/
theorem isStoppingTime_rankRule (hR : ∀ i, Measurable (R i)) :
    IsStoppingTime (rankFiltration R hR) (rankRule n k S R) :=
  Adapted.isStoppingTime_hittingBtwn (u := fun j ω ↦ (j, R j ω))
    (fun _ ↦ measurable_const.prodMk (measurable_rankFiltration hR le_rfl))
    (Set.to_countable _).measurableSet

end TauCeti
