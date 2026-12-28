/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Tree.Recursion

/-!
# The percolation recursion on the `b`-ary tree

Every subtree of the `b`-ary tree at a child of the root is the `b`-ary tree itself, so the
recursion `TauCeti.LocallyFiniteTree.percolationProb_eq_one_sub_prod` is a fixed-point equation for
its percolation probability `θ(p)`: `θ(p) = 1 - (1 - p θ(p)) ^ b`. For `b = 0` it gives `θ(p) = 0`
on the one-vertex tree. For `b = 1`, the infinite path, it gives `θ(p) = 0` for `p < 1`, while
`θ(1) = 1`. On the binary tree at `p = 2 / 3` the only solutions are `0` and `3 / 4`.
-/

public section

open unitInterval

namespace TauCeti.Examples.Percolation

open LocallyFiniteTree

/-- The percolation probability of the `b`-ary tree solves `θ = 1 - (1 - p θ) ^ b`. -/
theorem percolationProb_prune_const_eq (b : ℕ) (p : I) :
    (prune fun _ ↦ b).percolationProb p =
      1 - (1 - p * (prune fun _ ↦ b).percolationProb p) ^ b := by
  conv_lhs => rw [percolationProb_eq_one_sub_prod]
  rw [Finset.prod_congr rfl fun j hj ↦ by
    rw [child_prune (d := fun _ ↦ b) (by simpa using hj)]]
  simp

/-- On the one-vertex tree the product is empty and there is no percolation. -/
example (p : I) : (prune fun _ ↦ 0).percolationProb p = 0 := by
  simpa using percolationProb_prune_const_eq 0 p

/-- On the infinite path there is no percolation for `p < 1`. -/
example {p : I} (hp : p ≠ 1) : (prune fun _ ↦ 1).percolationProb p = 0 := by
  have h : (1 - p : ℝ) * (prune fun _ ↦ 1).percolationProb p = 0 := by
    linear_combination percolationProb_prune_const_eq 1 p
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun h ↦ hp (Subtype.ext h.symm))

/-- On the infinite path every vertex is joined to the root when `p = 1`. -/
example : (prune fun _ ↦ 1).percolationProb 1 = 1 := by
  refine percolationProb_one_of_not_isFinite fun h ↦ ?_
  obtain ⟨n, hn⟩ := isFinite_iff_exists_generationSize_eq_zero.1 h
  simp at hn

/-- On the binary tree at `p = 2 / 3` the recursion leaves only the values `0` and `3 / 4`. -/
example {p : I} (hp : (p : ℝ) = 2 / 3) :
    (prune fun _ ↦ 2).percolationProb p = 0 ∨ (prune fun _ ↦ 2).percolationProb p = 3 / 4 := by
  have h := percolationProb_prune_const_eq 2 p
  rw [hp] at h
  have h' : (prune fun _ ↦ 2).percolationProb p *
      ((prune fun _ ↦ 2).percolationProb p - 3 / 4) = 0 := by
    linear_combination (9 / 4) * h
  exact (mul_eq_zero.1 h').imp_right sub_eq_zero.1

end TauCeti.Examples.Percolation
