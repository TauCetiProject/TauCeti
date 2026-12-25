/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# The opening word of a perfect matching

An arc of a perfect matching of a linearly ordered type opens at its smaller end and closes at its
larger end. The opening word (`TauCeti.PerfectMatching.openingWord`) is the function to `Bool` that
is `true` at the points where an arc opens. A planar matching is determined by it
(`TauCeti.PlanarMatching.openingWord_injective`, in
`TauCeti.Combinatorics.PlanarMatching.DyckWord`).
-/

public section

namespace TauCeti.PerfectMatching

variable {α : Type*} [LinearOrder α]

/-- The opening word of a perfect matching: `true` at the points where an arc opens and `false` at
the points where an arc closes. -/
def openingWord (σ : PerfectMatching α) (a : α) : Bool := decide (a < σ.val a)

/-- The opening word of a perfect matching is `true` exactly where an arc opens. -/
@[simp]
theorem openingWord_eq_true_iff {σ : PerfectMatching α} {a : α} :
    σ.openingWord a = true ↔ a < σ.val a := decide_eq_true_iff

/-- The opening word of a perfect matching is `false` exactly where an arc closes. -/
@[simp]
theorem openingWord_eq_false_iff {σ : PerfectMatching α} {a : α} :
    σ.openingWord a = false ↔ σ.val a < a := by
  rw [← Bool.not_eq_true, openingWord_eq_true_iff, not_lt]
  exact ⟨fun h ↦ h.lt_of_ne (σ.apply_ne a), le_of_lt⟩

end TauCeti.PerfectMatching
