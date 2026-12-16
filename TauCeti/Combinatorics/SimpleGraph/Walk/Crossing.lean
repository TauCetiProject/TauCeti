/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Counting the darts along which a function of the vertices changes

Along a walk `p` in a simple graph, these lemmas count the darts `d` of `p` along which a function
`f` of the vertices changes, that is, with `f d.fst ≠ f d.snd`.

* For a two-valued function, every such dart switches the value, so their number is even exactly
  when `f` takes the same value at both ends of the walk. For the indicator of a set of vertices,
  this says that a walk crosses the boundary of the set an even number of times exactly when its
  ends lie on the same side.
* For a function with values in an ordered ring, such as `ℤ` or `ℝ`, that changes by at most `1`
  along each edge, their number is at
  least the total change `|f u - f v|` between the ends. On a closed walk through `v` and `w` it is
  at least `2 |f v - f w|`, since the walk goes from `v` to `w` and back.

## Main results

* `SimpleGraph.Walk.even_countP_darts_ne_iff`: for `f : V → Bool`, the number of darts along
  which `f` changes is even iff `f u = f v`;
* `SimpleGraph.Walk.abs_sub_le_countP_darts_ne`: `|f u - f v|` is at most the number of darts
  along which `f` changes;
* `SimpleGraph.Walk.two_mul_abs_sub_le_countP_darts_ne`: on a closed walk through `v` and `w`,
  `2 |f v - f w|` is at most that number.
-/

public section

namespace SimpleGraph.Walk

variable {V R : Type*} {G : SimpleGraph V} {u v w : V} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Along a walk, a two-valued function of the vertices changes value an even number of times
exactly when it takes the same value at both ends. -/
theorem even_countP_darts_ne_iff (f : V → Bool) (p : G.Walk u v) :
    Even (p.darts.countP fun d => f d.fst ≠ f d.snd) ↔ f u = f v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [darts_cons, List.countP_cons]
    rename_i a b c
    cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
      simp_all [Nat.even_add_one]

/-- If a function with values in an ordered ring changes by at most `1` along each edge, then
along a walk from `u` to `v` it changes along at least `|f u - f v|` darts. -/
theorem abs_sub_le_countP_darts_ne (f : V → R) (hf : ∀ ⦃a b⦄, G.Adj a b → |f a - f b| ≤ 1)
    (p : G.Walk u v) : |f u - f v| ≤ p.darts.countP fun d => f d.fst ≠ f d.snd := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    rw [darts_cons, List.countP_cons]
    have htri := abs_sub_le (f a) (f b) (f c)
    by_cases hab : f a = f b
    · simpa [hab] using ih
    · simp only [hab, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      exact htri.trans ((add_le_add (hf h) ih).trans_eq (add_comm _ _))

/-- If a function with values in an ordered ring changes by at most `1` along each edge, then
along a closed walk through `v` and `w` it changes along at least `2 |f v - f w|` darts. -/
theorem two_mul_abs_sub_le_countP_darts_ne (f : V → R)
    (hf : ∀ ⦃a b⦄, G.Adj a b → |f a - f b| ≤ 1) {c : G.Walk u u} (hv : v ∈ c.support)
    (hw : w ∈ c.support) :
    2 * |f v - f w| ≤ c.darts.countP fun d => f d.fst ≠ f d.snd := by
  classical
  -- Rotate `c` to start at `v`, and split the rotated walk at `w`.
  have hw' : w ∈ (c.rotate v hv).support := (c.mem_support_rotate_iff v hv).2 hw
  rw [← (c.rotate_darts v hv).perm.countP_eq, ← (c.rotate v hv).take_spec hw', darts_append,
    List.countP_append, Nat.cast_add, two_mul]
  have h₁ := abs_sub_le_countP_darts_ne f hf ((c.rotate v hv).takeUntil w hw')
  have h₂ := abs_sub_le_countP_darts_ne f hf ((c.rotate v hv).dropUntil w hw')
  rw [abs_sub_comm] at h₂
  exact add_le_add h₁ h₂

end SimpleGraph.Walk
