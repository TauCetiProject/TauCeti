/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage

/-!
# Concatenating dynamical entourages

Orbit pairs that remain in an entourage for two consecutive windows remain in it for the
concatenated window.
-/

public section

namespace Dynamics

open scoped Function

variable {X : Type*} {T : X → X} {U : SetRel X X} {m n : ℕ}

/-- If an orbit pair stays in an entourage for `m` steps and then for a further `n` steps, it
stays there for `m + n` steps. -/
theorem dynEntourage_add_of_mem {x y : X} (hm : (x, y) ∈ dynEntourage T U m)
    (hn : (T^[m] x, T^[m] y) ∈ dynEntourage T U n) :
    (x, y) ∈ dynEntourage T U (m + n) := by
  rw [mem_dynEntourage] at hm hn ⊢
  intro k hk
  by_cases hkm : k < m
  · exact hm k hkm
  have h : k - m < n := by omega
  have heq : k - m + m = k := by omega
  simpa only [← Function.iterate_add_apply, heq] using hn (k - m) h

end Dynamics
