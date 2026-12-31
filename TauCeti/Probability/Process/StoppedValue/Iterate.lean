/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Iterates of a self-map stopped at a random time

For a self-map `T` of `X` and a time `τ : X → WithTop ℕ`, the stopped value of the iterates of `T`
at `τ` is the random iterate `x ↦ T^[τ x] x`, itself a self-map of `X`. Examples are the first
return map of a set, and the map which restarts a path at a random time, where `T` is the shift.
This file shows that iterating it `k` times applies `T` as many times as the sum of the `k` times
met on the way, when these are finite.

## Main results

* `MeasureTheory.iterate_stoppedValue_iterate`
-/

public section

namespace MeasureTheory

/-- **Iterates of a random iterate.** Applying the map `x ↦ T^[τ x] x` to `x`, `k` times in a row,
gives the iterate of `T` at `x` whose order is the sum of the `k` successive values of `τ`, provided
that these are finite. -/
theorem iterate_stoppedValue_iterate {X : Type*} {T : X → X} {τ : X → WithTop ℕ} {x : X} {k : ℕ}
    (h : ∀ i < k, τ ((stoppedValue (fun n => T^[n]) τ)^[i] x) ≠ ⊤) :
    (stoppedValue (fun n => T^[n]) τ)^[k] x =
      T^[∑ i ∈ Finset.range k, (τ ((stoppedValue (fun n => T^[n]) τ)^[i] x)).untopD 0] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (h k k.lt_succ_self)
    rw [Function.iterate_succ_apply', Finset.sum_range_succ, add_comm, Function.iterate_add_apply,
      ← ih fun i hi => h i (hi.trans k.lt_succ_self), stoppedValue_of_eq hn.symm, ← hn,
      WithTop.untopD_coe]

end MeasureTheory
