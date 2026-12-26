/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign

/-!
# Generation by adjacent transpositions, indexed by `Fin (n - 1)`

Mathlib's `Equiv.Perm.mclosure_swap_castSucc_succ` says that the adjacent transpositions
`(i i+1)` generate the permutations of `Fin (n + 1)` as a monoid, indexing them by
`i : Fin n`. Operators on `n` variables are often indexed instead by `i : Fin (n - 1)`, with the
transposition of `⟨i, _⟩` and `⟨i + 1, _⟩` in `Fin n`, which also covers `n = 0`. This file
restates the generation theorem in that indexing.

## Main results

* `Equiv.Perm.mclosure_swap_adjacent`: the transpositions of `⟨i, _⟩` and `⟨i + 1, _⟩` for
  `i : Fin (n - 1)` generate the permutations of `Fin n` as a monoid.
-/

public section

namespace Equiv.Perm

/-- The transpositions of the adjacent points `i` and `i + 1` of `Fin n`, indexed by
`i : Fin (n - 1)`, generate the permutations of `Fin n` as a monoid. -/
theorem mclosure_swap_adjacent (n : ℕ) :
    Submonoid.closure (Set.range fun i : Fin (n - 1) ↦
      swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩) = ⊤ := by
  cases n with
  | zero => exact eq_top_iff.mpr fun g _ ↦ Subsingleton.elim g 1 ▸ one_mem _
  | succ m =>
    -- `Fin (m + 1 - 1)` reduces to `Fin m`, and `⟨i, _⟩` and `⟨i + 1, _⟩` are by definition
    -- `i.castSucc` and `i.succ`, so this is Mathlib's generation by adjacent transpositions.
    exact mclosure_swap_castSucc_succ m

end Equiv.Perm
