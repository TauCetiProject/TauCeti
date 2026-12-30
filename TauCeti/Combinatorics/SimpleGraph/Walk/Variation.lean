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
# Variation of a function along a walk

Let `f` and `c` be functions on the vertices of a simple graph with values in a linearly ordered
additive group, such that `|f a - f b| ≤ c a + c b` whenever `a` and `b` are adjacent. Along a walk
`p` from `u` to `v`, summing these bounds over the edges counts each visit to an interior vertex
twice and each endpoint once, so `|f u - f v| + c u + c v ≤ 2 • (p.support.map c).sum`
(`SimpleGraph.Walk.abs_sub_add_add_le_two_nsmul_sum`). A path visits each vertex once, so along a
path `|f u - f v| + c u + c v ≤ 2 • ∑ x ∈ p.support.toFinset, c x`
(`SimpleGraph.Walk.IsPath.abs_sub_add_add_le_two_nsmul_sum`).

If instead `|f a - f b| ≤ c` for a constant `c` whenever `a` and `b` are adjacent, then
`|f u - f v| ≤ p.length • c` along a walk `p` from `u` to `v`
(`SimpleGraph.Walk.abs_sub_le_length_nsmul`). Here the values can be in any lattice-ordered additive
commutative group.

Unlike a bound by the length of the path times the largest weight, the right-hand side of the bound
for paths is controlled by the total weight of the vertices that a path may visit. For instance,
comparing local polynomial approximations on the cells around a point of a simplicial mesh across
shared facets bounds the difference of any two of them by the sum of the local errors over all those
cells.
-/

public section

namespace SimpleGraph.Walk

variable {V R : Type*} {G : SimpleGraph V} [AddCommGroup R]

/-- Let `f` take values in a lattice-ordered additive commutative group. If `|f a - f b| ≤ c` for
all adjacent vertices `a` and `b`, then along every walk `p` from `u` to `v`,
`|f u - f v| ≤ p.length • c`. -/
theorem abs_sub_le_length_nsmul [Lattice R] [IsOrderedAddMonoid R] {f : V → R} {c : R}
    (hf : ∀ ⦃a b⦄, G.Adj a b → |f a - f b| ≤ c) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ p.length • c := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [length_cons, add_nsmul, one_nsmul, add_comm, ← sub_add_sub_cancel (f u) (f w) (f v)]
    exact (abs_add_le _ _).trans (add_le_add (hf h) ih)

variable [LinearOrder R] [IsOrderedAddMonoid R]

/-- **Variation along a walk.** If `|f a - f b| ≤ c a + c b` for all adjacent vertices `a` and `b`,
then along every walk `p` from `u` to `v`, `|f u - f v| + c u + c v ≤ 2 • (p.support.map c).sum`. -/
theorem abs_sub_add_add_le_two_nsmul_sum {f c : V → R}
    (hf : ∀ ⦃a b⦄, G.Adj a b → |f a - f b| ≤ c a + c b) {u v : V} (p : G.Walk u v) :
    |f u - f v| + c u + c v ≤ 2 • (p.support.map c).sum := by
  induction p with
  | nil => simp [two_nsmul]
  | @cons u w v h p ih =>
    rw [support_cons, List.map_cons, List.sum_cons, two_nsmul]
    rw [two_nsmul] at ih
    calc |f u - f v| + c u + c v ≤ (c u + c w + |f w - f v|) + c u + c v := by
          gcongr
          exact (abs_sub_le (f u) (f w) (f v)).trans (add_le_add_left (hf h) _)
      _ = c u + c u + (|f w - f v| + c w + c v) := by abel
      _ ≤ c u + c u + ((p.support.map c).sum + (p.support.map c).sum) := by gcongr
      _ = _ := by abel

/-- **Variation along a path.** If `|f a - f b| ≤ c a + c b` for all adjacent vertices `a` and `b`,
then along every path `p` from `u` to `v`,
`|f u - f v| + c u + c v ≤ 2 • ∑ x ∈ p.support.toFinset, c x`. -/
theorem IsPath.abs_sub_add_add_le_two_nsmul_sum [DecidableEq V] {f c : V → R}
    (hf : ∀ ⦃a b⦄, G.Adj a b → |f a - f b| ≤ c a + c b) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : |f u - f v| + c u + c v ≤ 2 • ∑ x ∈ p.support.toFinset, c x := by
  rw [List.sum_toFinset c hp.support_nodup]
  exact p.abs_sub_add_add_le_two_nsmul_sum hf

end SimpleGraph.Walk
