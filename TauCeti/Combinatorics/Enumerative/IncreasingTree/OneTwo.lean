/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncreasingTree.Unordered
public import TauCeti.Combinatorics.Enumerative.Zigzag
import TauCeti.Combinatorics.Enumerative.IncreasingTree.Derivation

/-!
# Increasing (1,2)-trees

An *increasing (1,2)-tree* is an unordered increasing tree in which every vertex has at most two
children. The increasing (1,2)-trees on `n + 1` vertices are counted by the Euler zigzag number
`E_{n+1}`, which also counts the alternating permutations of `n + 1` letters. Hence their numbers
`1, 1, 2, 5, 16, 61, 272, …` satisfy Stanley's recursion, which splits a tree at its root.

## Main definitions

* `TauCeti.increasingOneTwoTrees n`: the increasing (1,2)-trees on the vertices `0, 1, …, n`.

## Main results

* `TauCeti.card_increasingOneTwoTrees`: there are `E_{n+1}` increasing (1,2)-trees on
  `0, 1, …, n`.
* `TauCeti.two_mul_card_increasingOneTwoTrees_succ`: the recursion for their numbers.

## Implementation notes

The count compares two expressions for the `n`-th derivative of `y′`, where `y = sec x + tan x` is
the exponential generating function of the zigzag numbers. As `y′′ = y′ y`, this derivative is a sum
over the increasing (1,2)-trees on `n + 1` vertices, in which a vertex without children has the
weight `y′`, a vertex with one child the weight `y`, and a vertex with two children the weight `1`.
All three weights have the constant coefficient `1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.2, pp. 56–57.
* R. P. Stanley, *A survey of alternating permutations*, Contemporary Mathematics 531 (2010),
  165–196, §3.2.
* The definition and the statements follow `oneTwoTrees`, `card_oneTwoTrees` and
  `two_mul_card_oneTwoTrees_succ` in `EnumerativeCombinatorics/Permutation/FlipEquivalence.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the recursion is proved first, by splitting
  binary trees at the root, and gives the count; here the count comes first.
-/

public section

open Finset PowerSeries

namespace TauCeti

/-- The set of **increasing (1,2)-trees** on the vertices `0, 1, …, n`: the increasing trees, given
by their parent functions, in which every vertex has at most two children. -/
def increasingOneTwoTrees (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  {p ∈ increasingTrees n | ∀ v, #{i | p i = v} ≤ 2}

@[simp]
theorem mem_increasingOneTwoTrees {n : ℕ} {p : Fin n → Fin (n + 1)} :
    p ∈ increasingOneTwoTrees n ↔ p ∈ increasingTrees n ∧ ∀ v, #{i | p i = v} ≤ 2 := by
  simp [increasingOneTwoTrees]

/-- **Increasing (1,2)-trees are counted by the zigzag numbers**: there are `E_{n+1}` of them on the
`n + 1` vertices `0, 1, …, n`. -/
@[simp]
theorem card_increasingOneTwoTrees (n : ℕ) : #(increasingOneTwoTrees n) = zigzag (n + 1) := by
  let y : ℚ⟦X⟧ := egf fun n ↦ (zigzag n : ℚ)
  -- The weight of a vertex with `k` children.
  let w : ℕ → ℚ⟦X⟧
    | 0 => d⁄dX y
    | 1 => y
    | 2 => 1
    | _ => 0
  have hw : ∀ k, d⁄dX (w k) = w 0 * w (k + 1)
    | 0 => derivative_derivative_egf_zigzag
    | 1 => (mul_one _).symm
    | 2 => by simp [w]
    | _ + 3 => by simp [w]
  have hw_const : ∀ k, constantCoeff (w k) = if k ≤ 2 then 1 else 0
    | 0 => by simp [w, y, derivative_egf]
    | 1 => by simp [w, y]
    | 2 => by simp [w]
    | _ + 3 => by simp [w]
  have h := congrArg constantCoeff (d⁄dX.iterate_apply_eq_sum_increasingTrees hw n)
  have hleft : constantCoeff (d⁄dX^[n] (w 0)) = zigzag (n + 1) := by
    rw [constantCoeff_iterate_derivative]
    simp only [w, y, derivative_egf, factorial_mul_coeff_egf]
  simp only [hleft, map_sum, map_prod, hw_const, Fintype.prod_boole] at h
  rw [increasingOneTwoTrees, card_filter]
  exact_mod_cast h.symm

/-- **The recursion for increasing (1,2)-trees.** If `f m` is the number of increasing (1,2)-trees
on `m ≥ 1` vertices, then `2 f(n + 1) = 2 f(n) + ∑_{k=1}^{n-1} (n choose k) f(k) f(n - k)` for
`n ≥ 1`. As `increasingOneTwoTrees n` consists of trees with `n + 1` vertices, here `n` and `k` are
replaced by `n + 1` and `k + 1`. -/
theorem two_mul_card_increasingOneTwoTrees_succ (n : ℕ) :
    2 * #(increasingOneTwoTrees (n + 1)) = 2 * #(increasingOneTwoTrees n) +
      ∑ k ∈ range n, (n + 1).choose (k + 1) * #(increasingOneTwoTrees k) *
        #(increasingOneTwoTrees (n - 1 - k)) := by
  simp only [card_increasingOneTwoTrees]
  rw [two_mul_zigzag_succ n.succ_ne_zero, sum_range_succ, sum_range_succ']
  have h : ∑ k ∈ range n, (n + 1).choose (k + 1) * zigzag (k + 1) * zigzag (n + 1 - (k + 1)) =
      ∑ k ∈ range n, (n + 1).choose (k + 1) * zigzag (k + 1) * zigzag (n - 1 - k + 1) :=
    sum_congr rfl fun k hk ↦ by grind
  rw [h]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, zigzag_zero]
  ring

end TauCeti
