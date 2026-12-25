/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Abel

/-!
# Variation of a function along a path

Let `f` and `c` be functions on the vertices of a simple graph with values in a linearly ordered
additive group, such that `|f a - f b| ≤ c a + c b` whenever `a` and `b` are adjacent. Along a path
`p` from `u` to `v`, summing these bounds over the edges counts each vertex of `p` at most twice,
since a path visits each vertex once, so
`|f u - f v| + c u + c v ≤ 2 • ∑ x ∈ p.support.toFinset, c x`
(`SimpleGraph.Walk.IsPath.abs_sub_add_add_le_two_nsmul_sum`).

Unlike a bound by the length of the path times the largest weight, the right-hand side is controlled
by the total weight of the vertices that a path may visit. For instance, comparing local polynomial
approximations on the cells around a point of a simplicial mesh across shared facets bounds the
difference of any two of them by the sum of the local errors over all those cells.
-/

public section

namespace SimpleGraph.Walk

variable {V R : Type*} [DecidableEq V] {G : SimpleGraph V}
  [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Variation along a path.** If `|f a - f b| ≤ c a + c b` for all adjacent vertices `a` and `b`,
then along every path `p` from `u` to `v`,
`|f u - f v| + c u + c v ≤ 2 • ∑ x ∈ p.support.toFinset, c x`. -/
theorem IsPath.abs_sub_add_add_le_two_nsmul_sum {f c : V → R}
    (hf : ∀ ⦃a b⦄, G.Adj a b → |f a - f b| ≤ c a + c b) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : |f u - f v| + c u + c v ≤ 2 • ∑ x ∈ p.support.toFinset, c x := by
  induction p with
  | nil => simp [two_nsmul]
  | @cons u w v h p ih =>
    obtain ⟨hp, hu⟩ := (cons_isPath_iff h p).1 hp
    rw [support_cons, List.toFinset_cons,
      Finset.sum_insert (fun h' ↦ hu (List.mem_toFinset.1 h')), nsmul_add]
    have h₂ := ih hp
    rw [two_nsmul] at h₂ ⊢
    calc |f u - f v| + c u + c v ≤ (c u + c w + |f w - f v|) + c u + c v := by
          gcongr
          exact (abs_sub_le (f u) (f w) (f v)).trans (add_le_add_left (hf h) _)
      _ = c u + c u + (|f w - f v| + c w + c v) := by abel
      _ ≤ c u + c u + (∑ x ∈ p.support.toFinset, c x + ∑ x ∈ p.support.toFinset, c x) := by
          gcongr
      _ = _ := by abel

end SimpleGraph.Walk
