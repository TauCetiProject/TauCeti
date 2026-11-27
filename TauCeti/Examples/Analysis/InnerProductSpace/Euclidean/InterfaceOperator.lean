/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.InterfaceOperator
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Checks: the interface operator

* **Three intervals.** For the cluster of three intervals of the line, `A_12 = φ(a)`,
  `A_23 = φ(b)` and `A_13 = 0`; with any `p, r > 0` in place of `φ(a)`, `φ(b)`, the edges `{1, 2}`
  and `{2, 3}` connect the graph, `⟨a, L_A a⟩ = p (a_1 − a_2)² + r (a_2 − a_3)²`, and it vanishes
  on `E^{(2)}` only at `a = 0`. (Indices are `0, 1, 2` in Lean.)
* **A boundary point of the simplex.** The cluster `(E, ∅, ∅)` has `A = 0`, and `L_0 = 0`, which
  is not positive definite on `E^{(2)}`.
* **`q = 2`.** `L_A (e_1 − e_2) = 2 A_12 (e_1 − e_2)`, and `L_A` reads only the entries with
  `i < j`: changing `A_21` changes nothing.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.Examples.InterfaceOperator

open TauCeti

/-- The interface areas `A_12 = p`, `A_23 = r`, `A_13 = 0` of three cells in a row. -/
def threeIntervals (p r : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, p, 0], ![p, 0, r], ![0, r, 0]]

/-- For three cells in a row, `⟨a, L_A a⟩ = p (a_1 − a_2)² + r (a_2 − a_3)²`. -/
theorem inner_interfaceOperator_threeIntervals (p r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, interfaceOperator 3 (threeIntervals p r) a⟫_ℝ =
      p * (a 0 - a 1) ^ 2 + r * (a 1 - a 2) ^ 2 := by
  rw [inner_interfaceOperator_self]
  simp [Fin.sum_univ_three, threeIntervals]

/-- For `p, r > 0`, the interface operator of three cells in a row is positive definite on
`E^{(2)}`: the edges `{1, 2}` and `{2, 3}` form the connected path graph. -/
theorem inner_interfaceOperator_threeIntervals_pos {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ simplexTangent 3) (ha0 : a ≠ 0) :
    0 < ⟪a, interfaceOperator 3 (threeIntervals p r) a⟫_ℝ := by
  refine inner_interfaceOperator_self_pos (fun i j _ => ?_)
    (SimpleGraph.connected_pathGraph_add_one 2) (fun i j hij hadj => ?_) ha ha0
  · fin_cases i <;> fin_cases j <;> simp [threeIntervals, hp.le, hr.le]
  · rw [SimpleGraph.pathGraph_adj] at hadj
    fin_cases i <;> fin_cases j <;> simp_all [threeIntervals]

/-- At a boundary point of the simplex, such as the cluster `(E, ∅, ∅)` with all interface areas
`0`, the interface operator vanishes. -/
theorem interfaceOperator_zero (q : ℕ) : interfaceOperator q (fun _ _ => 0) = 0 := by
  ext a : 1
  simp [interfaceOperator_apply]

/-- `L_0` is not positive definite on `E^{(2)}`: it kills `(1, −1, 0)`. -/
example : ⟪(EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)),
    interfaceOperator 3 (fun _ _ => 0)
      (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
  simp [interfaceOperator_zero]

/-- For `q = 2`, `L_A (e_1 − e_2) = 2 A_12 (e_1 − e_2)`. -/
theorem interfaceOperator_two (A : Fin 2 → Fin 2 → ℝ) :
    interfaceOperator 2 A (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) =
      (2 * A 0 1) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2)) := by
  rw [interfaceOperator_apply]
  simp [Fin.sum_univ_two]
  ring_nf

/-- `L_A` reads only the entries with `i < j`: changing `A_21` changes nothing. -/
example (A : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    interfaceOperator 2 (Function.update A 1 (Function.update (A 1) 0 c)) =
      interfaceOperator 2 A := by
  ext a : 1
  simp [interfaceOperator_apply, Fin.sum_univ_two]

end TauCeti.Examples.InterfaceOperator
