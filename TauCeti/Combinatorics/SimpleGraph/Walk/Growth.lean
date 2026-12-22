/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Growth of a function along a walk

If a function `f` on the vertices of a simple graph changes by at most a factor `c ≥ 0` across
each edge, `f a ≤ c * f b` whenever `a` and `b` are adjacent, then along a walk from `u` to `v`
it changes by at most `c` to the power of the length of the walk:
`f u ≤ c ^ p.length * f v` (`SimpleGraph.Walk.apply_le_pow_length_mul`).

Combined with a bound on the length of a path, this turns a comparison between neighbours into a
comparison between any two vertices of a connected component. For instance, it compares the
diameters of any two cells of a shape-regular simplicial mesh that contain a common point, by
walking through the cells around that point across shared facets.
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
