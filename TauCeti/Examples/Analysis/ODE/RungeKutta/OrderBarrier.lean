/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ClassicalRK4
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.Order.Explicit
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
public import TauCeti.Examples.Analysis.ODE.RungeKutta.OrderConditions
import TauCeti.Analysis.ODE.RungeKutta.Order.Sufficiency

/-!
# The order barrier for explicit Runge–Kutta methods: checks

Checks of `TauCeti.ButcherTableau.not_hasLocalOrder_of_isExplicit` and
`TauCeti.ButcherTableau.not_hasOrder_of_isExplicit`: an explicit method with `s` stages has order at
most `s`.

* The bound is attained for `s = 1, 2, 3, 4`: by the explicit Euler method, by Heun's method and the
  explicit midpoint method, by Kutta's third-order method, and by the classical Runge–Kutta method.
* A tableau without stages has no order `p ≥ 1`.
* Implicit methods are not bound by it: the implicit midpoint method has one stage and order `2`.
-/

public section

namespace TauCeti.Examples.RungeKuttaOrderBarrier

open TauCeti ButcherTableau TauCeti.Examples.OrderConditions Matrix

/-- **The bound is attained with one stage**: the explicit Euler method has order exactly `1`. -/
theorem explicitEuler_hasLocalOrder :
    explicitEuler.HasLocalOrder 1 ∧ ¬explicitEuler.HasLocalOrder 2 :=
  ⟨hasLocalOrder_one_iff.2 (by simp),
    not_hasLocalOrder_of_isExplicit explicitEuler_isExplicit (by norm_num)⟩

/-- **The bound is attained with two stages**: Heun's method has order exactly `2`. -/
theorem heun_hasLocalOrder : heun.HasLocalOrder 2 ∧ ¬heun.HasLocalOrder 3 :=
  ⟨(hasLocalOrder_iff_orderConditions (by simp [Fin.forall_fin_two]) (by norm_num)).2
    (orderConditions_two_iff.2 (by norm_num [Fin.sum_univ_two])),
    not_hasLocalOrder_of_isExplicit heun_isExplicit (by norm_num)⟩

/-- The explicit midpoint method has order exactly `2`. -/
theorem explicitMidpoint_hasLocalOrder :
    explicitMidpoint.HasLocalOrder 2 ∧ ¬explicitMidpoint.HasLocalOrder 3 :=
  ⟨(hasLocalOrder_iff_orderConditions (by simp [Fin.forall_fin_two]) (by norm_num)).2
    (orderConditions_two_iff.2 (by norm_num [Fin.sum_univ_two])),
    not_hasLocalOrder_of_isExplicit explicitMidpoint_isExplicit (by norm_num)⟩

/-- **The bound is attained with three stages**: Kutta's method has order exactly `3`. -/
theorem kutta3_hasLocalOrder : kutta3.HasLocalOrder 3 ∧ ¬kutta3.HasLocalOrder 4 := by
  have hc (i : Fin 3) : kutta3.c i = ∑ j, kutta3.A i j := by
    fin_cases i <;> norm_num [Fin.sum_univ_three]
  have hE : kutta3.IsExplicit := isExplicit_iff.2 (by simp [Fin.forall_fin_succ])
  exact ⟨(hasLocalOrder_iff_orderConditions hc (by norm_num)).2 kutta3_orderConditions.1,
    not_hasLocalOrder_of_isExplicit hE (by norm_num)⟩

/-- **The bound is attained with four stages**: the classical Runge–Kutta method has order exactly
`4`. -/
theorem rk4_hasOrder : rk4.HasOrder 4 ∧ ¬rk4.HasOrder 5 :=
  ⟨rk4_hasOrder_iff.2 le_rfl, not_hasOrder_of_isExplicit rk4_isExplicit (by norm_num)⟩

/-- A tableau without stages does not have order `p ≥ 1`. -/
theorem not_hasLocalOrder_of_zero (T : ButcherTableau 0) {p : ℕ} (hp : 0 < p) :
    ¬T.HasLocalOrder p :=
  not_hasLocalOrder_of_isExplicit (isExplicit_iff.2 fun i ↦ i.elim0) hp

/-- **The bound fails for implicit methods**: the implicit midpoint method has one stage and
order `2`. -/
theorem implicitMidpoint_hasLocalOrder : implicitMidpoint.HasLocalOrder 2 :=
  (hasLocalOrder_iff_orderConditions (by simp [implicitMidpoint_A, implicitMidpoint_c])
    (by norm_num)).2 (orderConditions_two_iff.2 (by simp [implicitMidpoint_b, implicitMidpoint_c]))

end TauCeti.Examples.RungeKuttaOrderBarrier
