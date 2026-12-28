/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Tree.DyadicIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic intervals of small binary trees

Worked examples for `BinaryTree.dyadicIntervals`.

* The tree `nil △ (nil △ nil)` subdivides `[0, 1]` into `[0, 1/2]`, `[1/2, 3/4]`, `[3/4, 1]`, and
  the tree `(nil △ nil) △ nil` into `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 1]`. These are the two trees
  in the diagram of the first generator of Thompson's group `F`.
* The intervals `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]` are consecutive from `0` to `1` and have dyadic
  endpoints, but they do not come from a tree: `[1/4, 3/4]` is not a standard dyadic interval
  `[a / 2 ^ n, (a + 1) / 2 ^ n]`. So the condition on the form of the intervals in
  `List.IsDyadicSubdivision` cannot be weakened to dyadic endpoints.
-/

public section

open BinaryTree

namespace TauCeti.Examples.DyadicIntervals

/-- The intervals of the tree `nil △ (nil △ nil)`. -/
theorem dyadicIntervals_nil_node_nil_nil :
    (nil △ (nil △ nil)).dyadicIntervals = [(0, 1 / 2), (1 / 2, 3 / 4), (3 / 4, 1)] := by
  norm_num

/-- The intervals of the tree `(nil △ nil) △ nil`. -/
theorem dyadicIntervals_node_nil_nil_nil :
    ((nil △ nil) △ nil).dyadicIntervals = [(0, 1 / 4), (1 / 4, 1 / 2), (1 / 2, 1)] := by
  norm_num

/-- The intervals `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]` are consecutive from `0` to `1`. -/
theorem isConsecutive_quarters :
    [((0 : ℝ), (1 / 4 : ℝ)), (1 / 4, 3 / 4), (3 / 4, 1)].IsConsecutive 0 1 := by
  simp

/-- The subdivision `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]` of `[0, 1]`, whose endpoints are dyadic,
does not come from a binary tree. -/
theorem dyadicIntervals_ne_quarters {α : Type*} (T : BinaryTree α) :
    T.dyadicIntervals ≠ [(0, 1 / 4), (1 / 4, 3 / 4), (3 / 4, 1)] := by
  intro hT
  have hI : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ T.dyadicIntervals := by simp [hT]
  obtain ⟨a, n, -, h⟩ := exists_eq_of_mem_dyadicIntervals hI
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  -- The interval has length `1 / 2 ^ n = 1 / 2`, so `n = 1` and `a / 2 = 1 / 4`.
  have hpow : (2 : ℝ) ^ n = 2 := by
    have : (1 : ℝ) / 2 ^ n = 1 / 2 := by
      rw [show (1 : ℝ) / 2 ^ n = (a + 1) / 2 ^ n - a / 2 ^ n by ring, ← h₁, ← h₂]
      norm_num
    rwa [one_div, one_div, inv_inj] at this
  rw [hpow] at h₁
  have : (2 * a : ℝ) = 1 := by linarith
  have : 2 * a = 1 := by exact_mod_cast this
  omega

/-- The list `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]` is not a dyadic subdivision of `[0, 1]`. -/
theorem not_isDyadicSubdivision_quarters :
    ¬[((0 : ℝ), (1 / 4 : ℝ)), (1 / 4, 3 / 4), (3 / 4, 1)].IsDyadicSubdivision 0 1 := by
  rw [List.isDyadicSubdivision_zero_one_iff]
  rintro ⟨T, hT⟩
  exact dyadicIntervals_ne_quarters T hT

end TauCeti.Examples.DyadicIntervals
