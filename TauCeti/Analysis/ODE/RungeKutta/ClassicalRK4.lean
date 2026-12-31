/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Order.Defect
public import TauCeti.Analysis.ODE.RungeKutta.Stability.Function
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The classical fourth-order Runge–Kutta method

`TauCeti.ButcherTableau.rk4` is the explicit four-stage tableau with nodes `(0, 1/2, 1/2, 1)` and
weights `(1/6, 1/3, 1/3, 1/6)`, whose stage `i + 1` evaluates the field at the point reached from
stage `i`. For a field that depends on time only it is Simpson's rule. It satisfies the eight order
conditions through order four, so it has order four; it does not have order five, since no
explicit method with four stages does. Its stability function is the Taylor polynomial of degree
four of the exponential, `R z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24`.

For a field that is `L`-Lipschitz in the state, the increment function is Lipschitz with constant
`L (1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24)`, `x = h L`, the value of
`TauCeti.ButcherTableau.explicitLipschitzConst` for this tableau. With the defect bound
`C h ^ 5` of a field of class `C⁴`, the convergence theorem then bounds the global error on a mesh
with steps at most `hmax` by
`gronwallBound ‖y a - y₀‖ (L (1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24)) (C hmax ^ 4) (t_n - a)`,
`x = hmax L`.

## Main declarations

* `TauCeti.ButcherTableau.rk4`: the classical fourth-order tableau.

## Main results

* `TauCeti.ButcherTableau.rk4_stages`, `TauCeti.ButcherTableau.rk4_increment`: the four field
  evaluations of one step, and their combination with the weights.
* `TauCeti.ButcherTableau.rk4_orderConditions`: it satisfies the order conditions through four.
* `TauCeti.ButcherTableau.rk4_hasOrder_iff`: it has order `p` exactly for `p ≤ 4`.
* `TauCeti.ButcherTableau.stabilityFunction_rk4`: its stability function.
* `TauCeti.ButcherTableau.explicitLipschitzConst_rk4`: the Lipschitz constant of its increment
  function.
* `TauCeti.ButcherTableau.exists_norm_sub_oneStepSeq_rk4_le`: for a field of class `C⁴` its
  defect is `O(h ^ 5)` and its global error `O(hmax ^ 4)`, with the Lipschitz constant above in
  the Grönwall bound.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.1, Table 1.2, p. 138.
-/

public section

namespace TauCeti

namespace ButcherTableau

/-- The **classical fourth-order Runge–Kutta** tableau, with nodes `(0, 1/2, 1/2, 1)` and weights
`(1/6, 1/3, 1/3, 1/6)`. -/
noncomputable def rk4 : ButcherTableau 4 :=
  { A := !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0],
    b := ![1 / 6, 1 / 3, 1 / 3, 1 / 6], c := ![0, 1 / 2, 1 / 2, 1] }

/-- The stage matrix of the `rk4` tableau. -/
@[simp]
theorem rk4_A : rk4.A = !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0] := (rfl)

/-- The weights of the `rk4` tableau. -/
@[simp]
theorem rk4_b : rk4.b = ![1 / 6, 1 / 3, 1 / 3, 1 / 6] := (rfl)

/-- The stage nodes of the `rk4` tableau. -/
@[simp]
theorem rk4_c : rk4.c = ![0, 1 / 2, 1 / 2, 1] := (rfl)

/-- The `rk4` tableau is explicit. -/
theorem rk4_isExplicit : rk4.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_succ])

/-- The nodes of the `rk4` tableau are the row sums of its matrix. -/
theorem rk4_c_eq_sum (i : Fin 4) : rk4.c i = ∑ j, rk4.A i j := by
  fin_cases i <;> simp [Fin.sum_univ_four]

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `rk4` stages evaluate the field at the start of the step, twice at the midpoint and once at
the end, from the second one on at the point reached with the preceding stage. -/
@[simp]
theorem rk4_stages (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    rk4.stages f t u h = ![f t u, f (t + h / 2) (u + (h / 2) • f t u),
      f (t + h / 2) (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)),
      f (t + h) (u + h • f (t + h / 2)
        (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)))] := by
  have hk : rk4.IsStage f t u h ![f t u, f (t + h / 2) (u + (h / 2) • f t u),
        f (t + h / 2) (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)),
        f (t + h) (u + h • f (t + h / 2)
          (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)))] := by
    rw [isStage_iff]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four, smul_smul, div_eq_inv_mul, mul_comm]
  exact (existsUnique_isStage_of_isExplicit rk4_isExplicit f t u h).unique
    rk4_isExplicit.isStage_stages hk

/-- The `rk4` increment is the combination of the four field evaluations with the weights
`(1/6, 1/3, 1/3, 1/6)`. -/
@[simp]
theorem rk4_increment (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    rk4.increment f t u h =
      (1 / 6 : ℝ) • f t u + (1 / 3 : ℝ) • f (t + h / 2) (u + (h / 2) • f t u) +
        (1 / 3 : ℝ) • f (t + h / 2) (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)) +
        (1 / 6 : ℝ) • f (t + h) (u + h • f (t + h / 2)
          (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u))) := by
  simp [increment_def, Fin.sum_univ_four]

end Algebra

/-- The `rk4` tableau satisfies the eight order conditions through order four. -/
theorem rk4_orderConditions : rk4.OrderConditions 4 := by
  rw [orderConditions_four_iff]
  norm_num [Fin.sum_univ_four, Matrix.mulVec, dotProduct]

/-- **The classical Runge–Kutta method has order four and no higher.** -/
theorem rk4_hasOrder_iff {p : ℕ} : rk4.HasOrder p ↔ p ≤ 4 :=
  ⟨fun hT ↦ not_lt.1 fun hp ↦ not_hasOrder_of_isExplicit rk4_isExplicit hp hT,
    (rk4_orderConditions.hasOrder le_rfl rk4_isExplicit rk4_c_eq_sum).mono⟩

/-- The stability function of the classical Runge–Kutta method is
`R z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24`. -/
@[simp]
theorem stabilityFunction_rk4 (z : ℂ) :
    rk4.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
  rw [stabilityFunction_eq_sum_of_orderConditions rk4_isExplicit rk4_c_eq_sum le_rfl
    rk4_orderConditions]
  simp [Finset.sum_range_succ, Nat.factorial]

/-- The classical Runge–Kutta method has Lipschitz constant
`L (1 + h L / 2 + (h L) ^ 2 / 6 + (h L) ^ 3 / 24)`. -/
theorem explicitLipschitzConst_rk4 (L h : ℝ) :
    rk4.explicitLipschitzConst L h =
      L * (1 + h * L / 2 + (h * L) ^ 2 / 6 + (h * L) ^ 3 / 24) := by
  have hA : rk4.A.map abs = rk4.A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [explicitLipschitzConst_eq_sum, hA]
  congr 1
  simp [Finset.sum_range_succ, pow_succ, Fin.sum_univ_four, Matrix.mulVec, dotProduct]
  ring

open Function Set in
/-- **The global error of the classical Runge–Kutta method.** Let `f` be of class `C⁴` in
`(t, y)` and `L`-Lipschitz in `y`, and let `y` solve `y' = f(t, y)` on `[a, b]`. Then there is a
constant `C` that bounds the defect of `y` by `C h ^ 5` for all steps `h ≥ 0` inside `[a, b]`,
and such that, on every mesh from `a` inside `[a, b]` with steps in `[0, hmax]`, the numerical
solution `Y` from `y₀` satisfies
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ (L (1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24)) (C hmax ^ 4)
(t_n - a)` with `x = hmax L`. -/
theorem exists_norm_sub_oneStepSeq_rk4_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {y : ℝ → E} {a b : ℝ} (hf : ContDiff ℝ 4 (uncurry f)) {L : NNReal}
    (hL : ∀ t, LipschitzWith L (f t)) (hy : IsIntegralCurveOn y f (Icc a b)) :
    ∃ C : ℝ, (∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
        ‖oneStepDefect (rk4.increment f) y t h‖ ≤ C * h ^ 5) ∧
      ∀ (y₀ : E) (hmax : ℝ) (N : ℕ) (h : ℕ → ℝ), (∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) →
        meshNode a h N ≤ b → ∀ n ≤ N,
          ‖y (meshNode a h n) - oneStepSeq (rk4.increment f) a h y₀ n‖ ≤
            gronwallBound ‖y a - y₀‖
              (L * (1 + hmax * L / 2 + (hmax * L) ^ 2 / 6 + (hmax * L) ^ 3 / 24)) (C * hmax ^ 4)
              (meshNode a h n - a) := by
  obtain ⟨C, hC⟩ := exists_norm_oneStepDefect_le_of_orderConditions rk4_isExplicit rk4_c_eq_sum
    le_rfl rk4_orderConditions hf hy
  refine ⟨C, hC, fun y₀ hmax N h hh hb n hn ↦ ?_⟩
  rw [← explicitLipschitzConst_rk4]
  exact norm_sub_oneStepSeq_increment_le_of_isExplicit rk4_isExplicit hL y₀ hh hb
    (fun t r ht hr _ htr ↦ hC t r ht hr htr) hn

end ButcherTableau

end TauCeti
