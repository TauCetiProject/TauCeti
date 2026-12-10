/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Degree
public import TauCeti.Combinatorics.DecisionTree.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The degree is at most the decision-tree complexity

The degree `deg(f)` of a Boolean function `f` on `n` variables is the least total degree of a
real polynomial that agrees with `f` on the cube `{0, 1}ⁿ`, and the decision-tree complexity
`D(f)` is the least depth of a decision tree that computes `f`. This file proves `deg(f) ≤ D(f)`.

A decision tree yields a representing polynomial level by level: a leaf with output `b` is
represented by the constant `1` or `0`, and a node that queries the variable `i` by
`(1 - X i) * p₀ + X i * p₁`, where `p₀` and `p₁` represent its two subtrees. Each level raises
the total degree by at most one.

## Main results

* `TauCeti.DecisionTree.exactDegree_eval_le_depth`: the function computed by a decision tree has
  degree at most the depth of the tree.
* `TauCeti.exactDegree_le_decisionTreeDepth`: `deg(f) ≤ D(f)`.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Theorem 10.
-/

public section

open MvPolynomial

namespace TauCeti

variable {n : ℕ}

namespace DecisionTree

/-- The function computed by a decision tree has degree at most the depth of the tree. -/
theorem exactDegree_eval_le_depth (T : DecisionTree n) : exactDegree T.eval ≤ T.depth := by
  -- Build a representing polynomial of total degree at most the depth, by induction on `T`.
  suffices ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ T.depth ∧ ExactlyRepresents p T.eval from
    exactDegree_le_iff.2 this
  induction T with
  | leaf b =>
    refine ⟨C (if b then 1 else 0), by rw [totalDegree_C, depth_leaf],
      exactlyRepresents_iff.2 fun x ↦ ?_⟩
    rw [eval_leaf]
    exact (exactlyRepresents_C_ite b).eval_bit x
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨p₀, hd₀, hp₀⟩ := ih₀
    obtain ⟨p₁, hd₁, hp₁⟩ := ih₁
    refine ⟨(1 - X i) * p₀ + X i * p₁, ?_, exactlyRepresents_iff.2 fun x ↦ ?_⟩
    · have h1 : (1 - X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (by simp)
      refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        refine (totalDegree_mul _ _).trans ?_ <;> rw [depth_node]
      · exact (add_le_add h1 hd₀).trans (by omega)
      · exact (add_le_add (totalDegree_X i).le hd₁).trans (by omega)
    · rw [eval_node, map_add, map_mul, map_mul, map_sub, map_one, eval_X, hp₀.eval_bit,
        hp₁.eval_bit]
      cases hx : x i <;> simp [hx]

end DecisionTree

/-- **The degree is at most the depth.** The degree of a Boolean function is at most its
decision-tree complexity: `deg(f) ≤ D(f)`. -/
theorem exactDegree_le_decisionTreeDepth (f : (Fin n → Bool) → Bool) :
    exactDegree f ≤ decisionTreeDepth f := by
  obtain ⟨T, rfl, hT⟩ := DecisionTree.exists_eval_eq_and_depth_eq_decisionTreeDepth f
  exact hT ▸ T.exactDegree_eval_le_depth

end TauCeti
