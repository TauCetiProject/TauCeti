/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ClassicalRK4
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
public import TauCeti.Analysis.ODE.RungeKutta.Order.Defect
public import TauCeti.Analysis.ODE.RungeKutta.Order.Sufficiency
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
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

The tableau `wrongNodes` shows that the row-sum condition `c = A 𝟙` cannot be dropped: for the
matrix and the weights of Heun's method with `1 / 2` in place of `1` in the matrix, but the nodes
`(0, 1)`, the order conditions through order two hold, while the method has order one only.

The order barrier `TauCeti.ButcherTableau.not_hasOrder_of_isExplicit` bounds the order of an
explicit method by its number of stages. The explicit Euler method, Heun's method, Kutta's method
and the classical Runge–Kutta method attain the bound with one to four stages, and a tableau with
no stages has no order `p ≥ 1`.

That the tableau is explicit cannot be dropped in the characterisation either. The implicit midpoint
method satisfies `c = A 𝟙` and the order conditions through two, but it does not even have order
one. The reason is that for `u' = u ^ 2` and small steps its stage equation has two solutions, and
then the increment function, which is defined by the unique stage vector, is `0`.
-/

public section

namespace TauCeti.Examples.OrderConditions

open Function Matrix Set TauCeti TauCeti.ButcherTableau
open scoped ContDiff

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

/-! ### The implicit midpoint method -/

/-- The field `u ↦ u ^ 2` on the one-dimensional Euclidean space. -/
private noncomputable def squareField (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  u 0 ^ 2 • EuclideanSpace.single 0 1

/-- The value of the field at a multiple of the basis vector. -/
private theorem squareField_smul_single (r : ℝ) :
    squareField (r • EuclideanSpace.single 0 1) = r ^ 2 • EuclideanSpace.single 0 1 := by
  simp [squareField]

/-- The field is smooth. -/
private theorem contDiff_squareField : ContDiff ℝ ∞ squareField := by
  unfold squareField
  fun_prop

/-- The curve `t ↦ 1 / (1 - t)` solves `u' = u ^ 2` on `[0, 1 / 2]`. -/
private theorem isIntegralCurveOn_squareField :
    IsIntegralCurveOn (fun t : ℝ ↦ (1 - t)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (fun _ ↦ squareField) (Icc 0 (1 / 2)) := fun t ht ↦ by
  have hne : 1 - t ≠ 0 := by linarith [ht.2]
  simpa [squareField_smul_single] using
    (((hasDerivAt_id' t).const_sub 1).fun_inv hne).smul_const _ |>.hasDerivWithinAt

/-- For `h < 1 / 2`, `h ≠ 0`, the stage equation `k = (1 + (h / 2) k) ^ 2` of the implicit midpoint
method does not have exactly one solution, since `((1 ± √(1 - 2 h)) / h) ^ 2` are two distinct
solutions. -/
private theorem not_existsUnique_isStage_implicitMidpoint_squareField {h : ℝ} (hh : h ≠ 0)
    (hh2 : h < 1 / 2) (t : ℝ) :
    ¬∃! k, implicitMidpoint.IsStage (fun _ ↦ squareField) t (EuclideanSpace.single 0 1) h k := by
  intro hu
  have hsq : √(1 - 2 * h) ^ 2 = 1 - 2 * h := Real.sq_sqrt (by linarith)
  have hpos : 0 < √(1 - 2 * h) := Real.sqrt_pos.2 (by linarith)
  have hstage {r : ℝ} (hr : r ^ 2 = 1 - 2 * h) :
      implicitMidpoint.IsStage (fun _ ↦ squareField) t (EuclideanSpace.single 0 1) h
        fun _ ↦ ((1 + r) / h) ^ 2 • EuclideanSpace.single 0 1 := by
    have hz : 1 + h / 2 * ((1 + r) / h) ^ 2 = (1 + r) / h := by
      field_simp
      linear_combination hr
    rw [implicitMidpoint_isStage_iff, smul_smul]
    nth_rw 2 [← one_smul ℝ (EuclideanSpace.single 0 1)]
    rw [← add_smul, hz, squareField_smul_single]
  have heq := congrArg (· 0) (congrFun (hu.unique (hstage hsq)
    (hstage (r := -√(1 - 2 * h)) (by rwa [neg_sq]))) 0)
  simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, div_pow] at heq
  have := (div_left_inj₀ (by positivity)).1 heq
  linarith

/-- **Explicitness is needed for the order conditions to give the order.** The implicit midpoint
method does not have order one in the sense of `TauCeti.ButcherTableau.HasOrder`: for `u' = u ^ 2`
and small steps its stage equation has two solutions, so that `TauCeti.ButcherTableau.increment` is
`0`. -/
theorem implicitMidpoint_not_hasOrder_one : ¬implicitMidpoint.HasOrder 1 := by
  intro hT
  have hf : ContDiff ℝ ∞ (uncurry fun _ : ℝ ↦ squareField) := by
    simpa [uncurry_def, comp_def] using contDiff_squareField.comp contDiff_snd
  obtain ⟨C, hC⟩ := hasOrder_iff.1 hT 1 _ _ 0 (1 / 2) hf isIntegralCurveOn_squareField
  -- The defect of the step from `0` is at least `h`, which is not `O(h ^ 2)`.
  have hle {h : ℝ} (hh : 0 < h) (hh2 : h < 1 / 2) : 1 ≤ C * h := by
    have hd := hC 0 h le_rfl hh.le (by linarith)
    rw [oneStepDefect_def, sub_zero, inv_one, one_smul, increment_def, stages_of_not_existsUnique
      (not_existsUnique_isStage_implicitMidpoint_squareField hh.ne' hh2 0)] at hd
    have hcomp := (PiLp.norm_apply_le _ 0).trans hd
    simp only [zero_add, Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Real.norm_eq_abs] at hcomp
    have hinv : h ≤ (1 - h)⁻¹ - 1 := by
      rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    have := hinv.trans ((le_abs_self _).trans hcomp)
    exact le_of_mul_le_mul_right (by rwa [one_mul, mul_assoc, ← sq]) hh
  have hC0 : 0 < |C| + 4 := by positivity
  have h1 := hle (h := (|C| + 4)⁻¹) (by positivity)
    (by rw [inv_lt_comm₀ hC0 (by norm_num)]; linarith [abs_nonneg C])
  rw [← div_eq_mul_inv, one_le_div hC0] at h1
  linarith [le_abs_self C]

/-- The implicit midpoint method satisfies the row-sum condition and the order conditions through
two, but it does not have order one. -/
example : (∀ i, implicitMidpoint.c i = ∑ j, implicitMidpoint.A i j) ∧
    implicitMidpoint.OrderConditions 2 ∧ ¬implicitMidpoint.HasOrder 1 := by
  refine ⟨by simp, ?_, implicitMidpoint_not_hasOrder_one⟩
  rw [orderConditions_two_iff]
  simp

end TauCeti.Examples.OrderConditions
