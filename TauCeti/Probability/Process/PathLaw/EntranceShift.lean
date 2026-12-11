/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Entrance times of a path and of its shifts

For a path `ω : ℕ → α` and a set `s`, let `τ_s ω = hittingAfter (fun k w => w k) s 0 ω` be the
first time `k ≥ 0` with `ω k ∈ s`. The path seen from time `n` is `(shift α)^[n] ω`. A visit of
that path to `s` at time `j` is a visit of `ω` to `s` at time `j + n`, so
`τ_s ω ≤ n + τ_s ((shift α)^[n] ω)`. Strong Markov arguments use this bound to compare an entrance
time with the entrance time after a stopping time.

## Main statements

* `TauCeti.Probability.hittingAfter_le_add_hittingAfter_shift_iterate`: the bound
  `τ_s ω ≤ n + τ_s ((shift α)^[n] ω)`.
-/

public section

open MeasureTheory

namespace TauCeti.Probability

variable {α : Type*}

/-- A path enters a set `s` no later than `n` plus the entrance time of `s` by the path seen
from time `n`. -/
theorem hittingAfter_le_add_hittingAfter_shift_iterate (s : Set α) (n : ℕ) (ω : ℕ → α) :
    hittingAfter (fun k (w : ℕ → α) => w k) s 0 ω ≤
      n + hittingAfter (fun k (w : ℕ → α) => w k) s 0 ((shift α)^[n] ω) := by
  rcases eq_or_ne (hittingAfter (fun k (w : ℕ → α) => w k) s 0 ((shift α)^[n] ω)) ⊤ with h | h
  · rw [h, WithTop.add_top]
    exact le_top
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h
    have hmem := hittingAfter_mem_set_of_ne_top h
    simp only [← hm, WithTop.untopA, WithTop.untopD_coe, shift_iterate_apply] at hmem
    rw [← hm, add_comm]
    have hle := hittingAfter_le_of_mem (u := fun k (w : ℕ → α) => w k) (n := 0) (i := m + n)
      zero_le hmem
    exact_mod_cast hle

end TauCeti.Probability
