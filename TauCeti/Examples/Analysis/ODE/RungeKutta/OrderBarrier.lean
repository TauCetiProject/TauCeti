/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Order.Explicit
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
public import TauCeti.Analysis.ODE.RungeKutta.StabilityFunction

/-!
# The order barrier for explicit Runge–Kutta methods: checks

Checks of `TauCeti.ButcherTableau.not_hasLocalOrder_of_isExplicit`: an explicit method with `s`
stages has order at most `s`.

* The explicit Euler method has order `1` and not `2`; Heun's method and the explicit midpoint
  method satisfy the tree conditions through `2` and do not have order `3`.
* A tableau without stages has no order `p ≥ 1`.
* The bound `p ≤ s` for the tree conditions is attained for `s = 3` and `s = 4`, by Kutta's
  third-order method and by the classical Runge–Kutta method.
* Implicit methods are not bound by it: the implicit midpoint method has one stage and satisfies the
  tree conditions through `2`.
-/

public section

namespace TauCeti.Examples.RungeKuttaOrderBarrier

open TauCeti ButcherTableau OrderedTree Matrix

/-! ### Methods with at most two stages -/

/-- The explicit Euler method has order exactly `1`. -/
theorem explicitEuler_hasLocalOrder :
    explicitEuler.HasLocalOrder 1 ∧ ¬explicitEuler.HasLocalOrder 2 :=
  ⟨hasLocalOrder_one_iff.2 (by simp),
    not_hasLocalOrder_of_isExplicit explicitEuler_isExplicit (by norm_num)⟩

/-- Heun's method satisfies the tree conditions through `2` and does not have order `3`. -/
theorem heun_treeConditions : heun.TreeConditions 2 ∧ ¬heun.HasLocalOrder 3 :=
  ⟨heun_treeConditions_two,
    not_hasLocalOrder_of_isExplicit heun_isExplicit (by norm_num)⟩

/-- The explicit midpoint method satisfies the tree conditions through `2` and does not have order
`3`. -/
theorem explicitMidpoint_treeConditions :
    explicitMidpoint.TreeConditions 2 ∧ ¬explicitMidpoint.HasLocalOrder 3 :=
  ⟨treeConditions_two_iff.2
    ⟨by simp [explicitMidpoint_b],
      by simp [Fin.sum_univ_two, explicitMidpoint_A, explicitMidpoint_b]⟩,
    not_hasLocalOrder_of_isExplicit explicitMidpoint_isExplicit (by norm_num)⟩

/-- A tableau without stages does not have order `p ≥ 1`. -/
theorem not_hasLocalOrder_of_zero (T : ButcherTableau 0) {p : ℕ} (hp : 0 < p) :
    ¬T.HasLocalOrder p :=
  not_hasLocalOrder_of_isExplicit (isExplicit_iff.2 fun i ↦ i.elim0) hp

/-- The implicit midpoint method satisfies the tree conditions through `2` with one stage, so the
bound fails for implicit methods. -/
theorem implicitMidpoint_treeConditions : implicitMidpoint.TreeConditions 2 :=
  treeConditions_two_iff.2 (by simp [implicitMidpoint_A, implicitMidpoint_b])

/-! ### Methods with three and four stages -/

/-- Kutta's third-order method. -/
noncomputable def kuttaThree : ButcherTableau 3 :=
  ⟨!![0, 0, 0; 1 / 2, 0, 0; -1, 2, 0], ![1 / 6, 2 / 3, 1 / 6], ![0, 1 / 2, 1]⟩

theorem kuttaThree_A : kuttaThree.A = !![0, 0, 0; 1 / 2, 0, 0; -1, 2, 0] := (rfl)

theorem kuttaThree_b : kuttaThree.b = ![1 / 6, 2 / 3, 1 / 6] := (rfl)

/-- The classical Runge–Kutta method. -/
noncomputable def rkFour : ButcherTableau 4 :=
  ⟨!![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0], ![1 / 6, 1 / 3, 1 / 3, 1 / 6],
    ![0, 1 / 2, 1 / 2, 1]⟩

theorem rkFour_A :
    rkFour.A = !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0] := (rfl)

theorem rkFour_b : rkFour.b = ![1 / 6, 1 / 3, 1 / 3, 1 / 6] := (rfl)

/-- **The bound is attained with three stages**: Kutta's method is explicit, satisfies the tree
conditions through `3` and does not have order `4`. -/
theorem kuttaThree_treeConditions : kuttaThree.IsExplicit ∧ kuttaThree.TreeConditions 3 ∧
    ¬kuttaThree.HasLocalOrder 4 := by
  have hE : kuttaThree.IsExplicit := isExplicit_iff.2 fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [kuttaThree_A]
  refine ⟨hE, treeConditions_three_iff.2 ⟨treeConditions_two_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩,
    not_hasLocalOrder_of_isExplicit hE (by norm_num)⟩ <;>
    norm_num [kuttaThree_A, kuttaThree_b, Fin.sum_univ_three]

/-- **The bound is attained with four stages**: the classical Runge–Kutta method is explicit,
satisfies the tree conditions through `4` and does not have order `5`. -/
theorem rkFour_treeConditions : rkFour.IsExplicit ∧ rkFour.TreeConditions 4 ∧
    ¬rkFour.HasLocalOrder 5 := by
  have hE : rkFour.IsExplicit := isExplicit_iff.2 fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [rkFour_A]
  refine ⟨hE, treeConditions_four_iff.2
    ⟨treeConditions_three_iff.2 ⟨treeConditions_two_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    not_hasLocalOrder_of_isExplicit hE (by norm_num)⟩ <;>
    norm_num [rkFour_A, rkFour_b, Fin.sum_univ_four]

end TauCeti.Examples.RungeKuttaOrderBarrier
