/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Growth of a function along a walk

If a function `f` on the vertices of a simple graph changes by at most a factor `c ≥ 0` across
each edge, `f a ≤ c * f b` whenever `a` and `b` are adjacent, then along a walk from `u` to `v`
it changes by at most `c` to the power of the length of the walk:
`f u ≤ c ^ p.length * f v` (`SimpleGraph.Walk.apply_le_pow_length_mul`).

If instead a function into a metric space moves by at most `w a + w b` across the edge from `a` to
`b`, with `w ≥ 0`, then along a walk it moves by at most twice the sum of `w` over the vertices of
the walk (`SimpleGraph.Walk.dist_apply_le_two_mul_sum_support`). On a finite graph this bounds its
distance between any two vertices of a connected component by twice the sum of `w` over all
vertices, since a path visits each vertex at most once
(`SimpleGraph.Reachable.dist_apply_le_two_mul_sum`).

Combined with a bound on the length of a path, the first estimate turns a comparison between
neighbours into a comparison between any two vertices of a connected component. For instance, it
compares the diameters of any two cells of a shape-regular simplicial mesh that contain a common
point, by walking through the cells around that point across shared facets.
-/

public section

namespace SimpleGraph.Walk

variable {V R : Type*} {G : SimpleGraph V} [MonoidWithZero R] [Preorder R] [PosMulMono R]

/-- If `f a ≤ c * f b` for all adjacent vertices `a` and `b`, with `0 ≤ c`, then
`f u ≤ c ^ p.length * f v` along every walk `p` from `u` to `v`. -/
theorem apply_le_pow_length_mul {f : V → R} {c : R} (hc : 0 ≤ c)
    (hf : ∀ ⦃a b⦄, G.Adj a b → f a ≤ c * f b) {u v : V} (p : G.Walk u v) :
    f u ≤ c ^ p.length * f v := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    calc _ ≤ c * f _ := hf h
      _ ≤ c * (c ^ _ * f _) := mul_le_mul_of_nonneg_left ih hc
      _ = _ := by rw [length_cons, pow_succ', mul_assoc]

end SimpleGraph.Walk

namespace SimpleGraph

variable {V E : Type*} {G : SimpleGraph V} [PseudoMetricSpace E] {f : V → E} {w : V → ℝ}

/-- If `dist (f a) (f b) ≤ w a + w b` for all adjacent vertices `a` and `b`, with `w ≥ 0`, then
along every walk `p` from `u` to `v` the distance from `f u` to `f v` is at most twice the sum of
`w` over the vertices of `p`, counted with multiplicity. -/
theorem Walk.dist_apply_le_two_mul_sum_support (hw : ∀ a, 0 ≤ w a)
    (hf : ∀ ⦃a b⦄, G.Adj a b → dist (f a) (f b) ≤ w a + w b) {u v : V} (p : G.Walk u v) :
    dist (f u) (f v) ≤ 2 * (p.support.map w).sum := by
  -- Every vertex but the first is met by two edges, so the bound improves by `w u`.
  suffices dist (f u) (f v) + w u ≤ 2 * (p.support.map w).sum by linarith [hw u]
  induction p with
  | nil => simpa [two_mul] using hw _
  | @cons a b c h q ih =>
    rw [support_cons, List.map_cons, List.sum_cons]
    linarith [dist_triangle (f a) (f b) (f c), hf h]

/-- If `dist (f a) (f b) ≤ w a + w b` for all adjacent vertices `a` and `b` of a finite graph, with
`w ≥ 0`, then `dist (f u) (f v) ≤ 2 * ∑ a, w a` whenever `v` is reachable from `u`. -/
theorem Reachable.dist_apply_le_two_mul_sum [Fintype V] (hw : ∀ a, 0 ≤ w a)
    (hf : ∀ ⦃a b⦄, G.Adj a b → dist (f a) (f b) ≤ w a + w b) {u v : V} (h : G.Reachable u v) :
    dist (f u) (f v) ≤ 2 * ∑ a, w a := by
  classical
  obtain ⟨p, hp⟩ := h.exists_isPath
  refine (p.dist_apply_le_two_mul_sum_support hw hf).trans ?_
  rw [← List.sum_toFinset w hp.support_nodup]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hw) zero_le_two

end SimpleGraph
