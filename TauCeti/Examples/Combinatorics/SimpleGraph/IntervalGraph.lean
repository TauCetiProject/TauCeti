/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.SimpleGraph.IntervalGraph

import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Examples of interval graphs

This file exercises the theory of interval graphs, the intersection graphs of families of
order-connected sets in a linear order, on small families of real intervals.

* *Closed and open intervals give different graphs.* The closed intervals `[0, 2]`, `[1, 3]`,
  `[2, 4]` pairwise meet, so their intersection graph is a triangle and its complement has no
  edges. The open intervals `(0, 2)`, `(1, 3)`, `(2, 4)` give the path `0 1 2`, and the only edge
  of the complement joins `0` and `2`; it is oriented by `(0, 2)` lying entirely below `(2, 4)`.
  Both graphs are chordal and perfect.
* *An empty set gives an isolated vertex.* For the family `[0, 1]`, `∅`, `[1, 2]` the relation
  saying that every point of the first set lies below every point of the second holds from the
  empty set to itself, so it is not a strict order; the complement of the intersection graph is
  nevertheless a comparability graph, through an order that puts the empty set first.
* *An infinite interval graph.* The intervals `[n, n + 1]` for `n : ℤ` have the two-way infinite
  path on `ℤ` as intersection graph, which is therefore perfect.

Order-connectedness cannot be dropped: the sets `{0, 1}`, `{1, 2}`, `{2, 3}`, `{3, 0}` of `ℕ` have
the 4-cycle as intersection graph (`SimpleGraph.not_isChordal_intersectionGraph_pair`).

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Chapter 5,
  Exercise 44.
-/

public section

open SimpleGraph Set

namespace TauCeti.IntervalGraphExample

/-! ### Closed and open intervals -/

/-- The closed intervals `[0, 2]`, `[1, 3]`, `[2, 4]` of `ℝ`. -/
def closedIntervals : Fin 3 → Set ℝ :=
  ![Icc 0 2, Icc 1 3, Icc 2 4]

/-- The open intervals `(0, 2)`, `(1, 3)`, `(2, 4)` of `ℝ`. -/
def openIntervals : Fin 3 → Set ℝ :=
  ![Ioo 0 2, Ioo 1 3, Ioo 2 4]

/-- The closed intervals `[0, 2]`, `[1, 3]`, `[2, 4]` pairwise meet: their intersection graph is a
triangle. -/
theorem intersectionGraph_closedIntervals : intersectionGraph closedIntervals = ⊤ := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [closedIntervals, Icc_inter_Icc] <;> norm_num

/-- The complement of the triangle of closed intervals has no edges. -/
example : (intersectionGraph closedIntervals)ᶜ = ⊥ := by
  rw [compl_eq_bot, intersectionGraph_closedIntervals]

/-- The open intervals `(0, 2)`, `(1, 3)`, `(2, 4)` form the path `0 1 2`: the endpoints `(0, 2)`
and `(2, 4)` do not meet. -/
theorem intersectionGraph_openIntervals : intersectionGraph openIntervals = pathGraph 3 := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [openIntervals, Ioo_inter_Ioo, pathGraph_adj] <;> norm_num

/-- Closed and open intervals with the same endpoints can have different intersection graphs:
`[0, 2]` and `[2, 4]` meet, while `(0, 2)` and `(2, 4)` do not. -/
example : intersectionGraph closedIntervals ≠ intersectionGraph openIntervals := by
  rw [intersectionGraph_closedIntervals, intersectionGraph_openIntervals]
  exact fun h ↦ by simpa [pathGraph_adj] using congr_arg (Adj · 0 2) h

/-- The complement of the path of open intervals has the single edge `02`. -/
example : (intersectionGraph openIntervals)ᶜ = fromEdgeSet {s(0, 2)} := by
  ext u v
  rw [compl_intersectionGraph_adj]
  fin_cases u <;> fin_cases v <;> simp [openIntervals, Ioo_disjoint_Ioo] <;> norm_num

/-- The edge `02` of the complement is oriented from `0` to `2`: the interval `(0, 2)` lies entirely
below `(2, 4)`. -/
example : ∀ x ∈ openIntervals 0, ∀ y ∈ openIntervals 2, x < y := by
  simp only [openIntervals, Matrix.cons_val, mem_Ioo]
  intro x hx y hy
  linarith [hx.2, hy.1]

/-- The intersection graphs of the closed and of the open intervals are chordal. -/
example : (intersectionGraph closedIntervals).IsChordal ∧
    (intersectionGraph openIntervals).IsChordal :=
  ⟨isChordal_intersectionGraph fun v ↦ by fin_cases v <;> exact ordConnected_Icc,
    isChordal_intersectionGraph fun v ↦ by fin_cases v <;> exact ordConnected_Ioo⟩

/-- The intersection graphs of the closed and of the open intervals are perfect. -/
example : (intersectionGraph closedIntervals).IsPerfect ∧
    (intersectionGraph openIntervals).IsPerfect :=
  ⟨isPerfect_intersectionGraph fun v ↦ by fin_cases v <;> exact ordConnected_Icc,
    isPerfect_intersectionGraph fun v ↦ by fin_cases v <;> exact ordConnected_Ioo⟩

/-! ### An empty set -/

/-- The family `[0, 1]`, `∅`, `[1, 2]` of subsets of `ℝ`. -/
def withEmpty : Fin 3 → Set ℝ :=
  ![Icc 0 1, ∅, Icc 1 2]

/-- Every set of the family `[0, 1]`, `∅`, `[1, 2]` is order-connected. -/
theorem ordConnected_withEmpty (v : Fin 3) : (withEmpty v).OrdConnected := by
  fin_cases v
  exacts [ordConnected_Icc, ordConnected_empty, ordConnected_Icc]

/-- The empty set gives an isolated vertex: the only edge of the intersection graph of `[0, 1]`,
`∅`, `[1, 2]` joins `0` and `2`, whose sets meet in `1`. -/
example : intersectionGraph withEmpty = fromEdgeSet {s(0, 2)} := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [withEmpty, Icc_inter_Icc]

/-- The relation saying that every point of the first set lies below every point of the second holds
from the empty set to itself, so on a family with an empty set it is not a strict order. -/
example : ¬IsStrictOrder (Fin 3) fun u v ↦ ∀ x ∈ withEmpty u, ∀ y ∈ withEmpty v, x < y :=
  fun h ↦ h.irrefl 1 (by simp [withEmpty])

/-- The complement of the intersection graph of `[0, 1]`, `∅`, `[1, 2]` is a comparability graph,
and the intersection graph and its complement are perfect. -/
example : (intersectionGraph withEmpty)ᶜ.IsComparabilityGraph ∧
    (intersectionGraph withEmpty).IsPerfect ∧ (intersectionGraph withEmpty)ᶜ.IsPerfect :=
  ⟨isComparabilityGraph_compl_intersectionGraph ordConnected_withEmpty,
    isPerfect_intersectionGraph ordConnected_withEmpty,
    isPerfect_compl_intersectionGraph ordConnected_withEmpty⟩

/-! ### An infinite interval graph -/

/-- The intervals `[n, n + 1]` of `ℝ`, for `n : ℤ`, have the two-way infinite path on `ℤ` as
intersection graph. -/
theorem intersectionGraph_Icc_intCast_add_one :
    intersectionGraph (fun n : ℤ ↦ Icc (n : ℝ) (n + 1)) = hasse ℤ := by
  ext m n
  simp only [intersectionGraph_adj, Icc_inter_Icc, nonempty_Icc, max_le_iff, le_min_iff,
    hasse_adj, Order.covBy_iff_add_one_eq]
  norm_cast
  omega

/-- The two-way infinite path on `ℤ` is an interval graph, so it is perfect. -/
example : (hasse ℤ).IsPerfect :=
  intersectionGraph_Icc_intCast_add_one ▸ isPerfect_intersectionGraph fun _ ↦ ordConnected_Icc

end TauCeti.IntervalGraphExample
