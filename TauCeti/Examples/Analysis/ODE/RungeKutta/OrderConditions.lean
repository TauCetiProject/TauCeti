/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ClassicalRK4
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
public import TauCeti.Analysis.ODE.RungeKutta.Order.Defect
public import TauCeti.Analysis.ODE.RungeKutta.Order.Sufficiency
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Analysis.ODE.RungeKutta.Order.Necessity

/-!
# Checks for the order conditions

These examples evaluate `TauCeti.ButcherTableau.OrderConditions` on explicit methods with one, two
and three stages, and compare the result with the known order of the method: the explicit Euler
method has order one, the explicit midpoint method and Heun's method have order two, and Kutta's
method with three stages has order three. Since the order conditions characterise the order of an
explicit method with `c = A 𝟙` (`TauCeti.ButcherTableau.hasOrder_iff_orderConditions`), these are
the exact orders, in the uniform sense of `TauCeti.ButcherTableau.HasOrder`. The characterisation
stops at order four: the classical Runge–Kutta method satisfies the order conditions through five,
which are those through four, but it does not have order five.

The last example shows that the row-sum condition `c = A 𝟙` cannot be dropped: for the matrix and
the weights of Heun's method with `1 / 2` in place of `1` in the matrix, but the nodes `(0, 1)`,
the order conditions through order two hold, while the method has order one only.

The order barrier `TauCeti.ButcherTableau.not_hasOrder_of_isExplicit` bounds the order of an
explicit method by its number of stages. The explicit Euler method, Heun's method, Kutta's method
and the classical Runge–Kutta method attain the bound with one to four stages, and a tableau with
no stages has no order `p ≥ 1`.
-/

public section

namespace TauCeti.Examples.OrderConditions

open TauCeti TauCeti.ButcherTableau Matrix

/-- The explicit Euler method satisfies the order conditions through one but not through two. -/
example : explicitEuler.OrderConditions 1 ∧ ¬ explicitEuler.OrderConditions 2 := by
  rw [orderConditions_one_iff, orderConditions_two_iff]
  simp

/-- Heun's method satisfies the order conditions through two but not through three. -/
example : heun.OrderConditions 2 ∧ ¬ heun.OrderConditions 3 := by
  rw [orderConditions_two_iff, orderConditions_three_iff]
  norm_num [Fin.sum_univ_two]

/-- The explicit midpoint method satisfies the order conditions through two but not through
three. -/
example : explicitMidpoint.OrderConditions 2 ∧ ¬ explicitMidpoint.OrderConditions 3 := by
  rw [orderConditions_two_iff, orderConditions_three_iff]
  norm_num [Fin.sum_univ_two]

/-- **Kutta's third-order method**, with nodes `(0, 1/2, 1)` and the weights of Simpson's rule. -/
noncomputable def kutta3 : ButcherTableau 3 :=
  { A := !![0, 0, 0; 1 / 2, 0, 0; -1, 2, 0], b := ![1 / 6, 2 / 3, 1 / 6], c := ![0, 1 / 2, 1] }

/-- Kutta's third-order tableau is explicit. -/
theorem kutta3_isExplicit : kutta3.IsExplicit := isExplicit_iff.2 fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [kutta3]

/-- The nodes of Kutta's third-order tableau are the row sums of its matrix. -/
theorem kutta3_c_eq_sum (i : Fin 3) : kutta3.c i = ∑ j, kutta3.A i j := by
  fin_cases i <;> norm_num [kutta3, Fin.sum_univ_three]

/-- Kutta's third-order method satisfies the order conditions through three but not through
four. -/
theorem kutta3_orderConditions : kutta3.OrderConditions 3 ∧ ¬ kutta3.OrderConditions 4 := by
  rw [orderConditions_three_iff, orderConditions_four_iff]
  norm_num [kutta3, Fin.sum_univ_three, mulVec, dotProduct]

/-- Kutta's third-order method has local order three but not four. -/
example : kutta3.HasLocalOrder 3 ∧ ¬ kutta3.HasLocalOrder 4 := by
  rw [hasLocalOrder_iff_orderConditions kutta3_c_eq_sum (by norm_num),
    hasLocalOrder_iff_orderConditions kutta3_c_eq_sum le_rfl]
  exact kutta3_orderConditions

/-- The explicit Euler method has order one and not two. -/
example : explicitEuler.HasOrder 1 ∧ ¬ explicitEuler.HasOrder 2 := by
  have hc (i : Fin 1) : explicitEuler.c i = ∑ j, explicitEuler.A i j := by simp
  rw [hasOrder_iff_orderConditions explicitEuler_isExplicit hc (by norm_num),
    hasOrder_iff_orderConditions explicitEuler_isExplicit hc (by norm_num),
    orderConditions_one_iff, orderConditions_two_iff]
  simp

/-- Heun's method has order two and not three. -/
example : heun.HasOrder 2 ∧ ¬ heun.HasOrder 3 := by
  have hc (i : Fin 2) : heun.c i = ∑ j, heun.A i j := by
    fin_cases i <;> simp [Fin.sum_univ_two]
  rw [hasOrder_iff_orderConditions heun_isExplicit hc (by norm_num),
    hasOrder_iff_orderConditions heun_isExplicit hc (by norm_num),
    orderConditions_two_iff, orderConditions_three_iff]
  norm_num [Fin.sum_univ_two]

/-- The explicit midpoint method has order two and not three. -/
example : explicitMidpoint.HasOrder 2 ∧ ¬ explicitMidpoint.HasOrder 3 := by
  have hc (i : Fin 2) : explicitMidpoint.c i = ∑ j, explicitMidpoint.A i j := by
    fin_cases i <;> simp [Fin.sum_univ_two]
  rw [hasOrder_iff_orderConditions explicitMidpoint_isExplicit hc (by norm_num),
    hasOrder_iff_orderConditions explicitMidpoint_isExplicit hc (by norm_num),
    orderConditions_two_iff, orderConditions_three_iff]
  norm_num [Fin.sum_univ_two]

/-- Kutta's third-order method has order three and not four. -/
example : kutta3.HasOrder 3 ∧ ¬ kutta3.HasOrder 4 := by
  rw [hasOrder_iff_orderConditions kutta3_isExplicit kutta3_c_eq_sum (by norm_num),
    hasOrder_iff_orderConditions kutta3_isExplicit kutta3_c_eq_sum le_rfl]
  exact kutta3_orderConditions

/-- The characterisation of the order by the order conditions fails beyond order four: the
classical Runge–Kutta method satisfies the order conditions through five, which are those
through four, but does not have order five. -/
example : rk4.OrderConditions 5 ∧ ¬ rk4.HasOrder 5 :=
  ⟨(orderConditions_iff_of_four_le (by norm_num)).2 rk4_orderConditions,
    by rw [rk4_hasOrder_iff]; norm_num⟩

/-- The order barrier: an explicit tableau with three stages, such as Kutta's, has no order four,
whatever its weights and nodes. -/
example (T : ButcherTableau 3) (hT : T.IsExplicit) : ¬T.HasOrder 4 :=
  not_hasOrder_of_isExplicit hT (by norm_num)

/-- A tableau with no stages has no order `p ≥ 1`. -/
example (T : ButcherTableau 0) {p : ℕ} (hp : 1 ≤ p) : ¬T.HasOrder p :=
  not_hasOrder_of_isExplicit (isExplicit_iff.2 fun i ↦ Fin.elim0 i) hp

/-- A tableau whose nodes `(0, 1)` are not the row sums `(0, 1/2)` of its matrix. -/
noncomputable def wrongNodes : ButcherTableau 2 :=
  { A := !![0, 0; 1 / 2, 0], b := ![1 / 2, 1 / 2], c := ![0, 1] }

/-- The order conditions do not give the order without the row-sum condition: `wrongNodes` satisfies
them through order two, but it does not have local order two, since its tree condition
`∑ i, b i * ∑ j, A i j = 1 / 2` fails. -/
example : wrongNodes.OrderConditions 2 ∧ ¬ wrongNodes.HasLocalOrder 2 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [orderConditions_two_iff]
    norm_num [wrongNodes, Fin.sum_univ_two]
  · have := (treeConditions_two_iff.1 h.hasAutonomousOrder.treeConditions).2
    norm_num [wrongNodes, Fin.sum_univ_two] at this

end TauCeti.Examples.OrderConditions
