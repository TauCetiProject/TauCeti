/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Hamiltonian
public import TauCeti.Analysis.OptimalControl.ValueFunction
public import TauCeti.Analysis.OptimalControl.Verification
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.OptimalControl.Trajectory

/-!
# Examples for Pontryagin's minimum principle

Three one-dimensional control problems with the control set `U = [-1, 1]`, where the costate of
Pontryagin's minimum principle can be written down and checked by hand. Points of `ℝ¹` are
elements of `EuclideanSpace ℝ (Fin 1)`, the unit vector is `e = EuclideanSpace.single 0 1`, and a
covector `p` is read as the number `p e`. For an admissible pair `(α, y)` the costate is a curve
`p` of covectors solving the adjoint equation
`p s = Dg(y T) + ∫ r in s..T, (p r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))`, that is,
`p' = -p ∘ ∂ₓf(y, α) - ∂ₓL(y, α)` with `p T = Dg(y T)`, and the minimum principle says that an
optimal control minimizes `u ↦ p s (f(y s, u)) + L(y s, u)` over `U`.

* *The sign of the adjoint equation.* For `y' = u`, the running cost `L(x, u) = x` and no
  terminal cost, the constant control `-1` is optimal from every `(t, x)` with `t ≤ T`, with cost
  `x (T - t) - (T - t)² / 2` (`isLeast_costs_runningCostProblem`, through the verification
  theorem); so this is the value function (`valueFunction_runningCostProblem`), and from
  `x = 0.7` with `T = 1.5` it is `-0.075`. The costate `p s = T - s` solves the adjoint equation
  (`runningCostCostate_eq_fderiv_add_integral`) and `u ↦ p s u + y s` is minimized at `u = -1`
  (`runningCostProblem_minimum_condition`). With the sign of the integral reversed, the solution
  `q s = s - T` (`wrongCostate_eq_fderiv_sub_integral`) would select `u = 1` instead, so the
  optimal control would violate the condition (`lt_wrongCostate_apply_neg`).
* *The costate is the spatial derivative of the value function.* In the same problem
  `∂ₓv(s, x) = T - s = p s` (`spatialFDeriv_runningCostValue_eq_runningCostCostate`), the
  Hamiltonian is `H(x, p) = |p| - x` (`hamiltonian_runningCostProblem`), and `v` solves the
  Hamilton–Jacobi–Bellman equation `-∂ₜv + H(x, ∂ₓv) = 0` before the horizon
  (`neg_timeFDeriv_add_hamiltonian_runningCostValue`).
* *Damped dynamics.* For `y' = -y + u`, no running cost and `g(x) = x`, the constant control `-1`
  is optimal, with cost `e^(t - T) (x + 1) - 1` (`isLeast_costs_dampedProblem`); the costate
  `p s = e^(s - T)` solves the adjoint equation (`dampedCostate_eq_fderiv_add_integral`), is
  positive, and selects `u = -1` (`dampedProblem_minimum_condition`).
* *A quadratic terminal cost.* For `y' = u`, no running cost, `g(x) = x² / 2`, `T = 1` and the
  initial state `2` at time `0`, the control `-1` is optimal with `y 1 = 1` and cost `1 / 2`
  (`isLeast_costs_quadraticProblem`), the costate is constant `1`
  (`coord_eq_fderiv_add_integral_quadraticProblem`), and it selects `u = -1`
  (`quadraticProblem_minimum_condition`).

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, lecture notes, Chapter 4,
  Theorem 4.3, for maximization of a payoff `r = -L` with costate `-p`.
* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §4.2 and §5.1.4.
-/

public section

noncomputable section

namespace TauCeti.PontryaginExample

open MeasureTheory Set ControlProblem

/-! ### Points and controls in `ℝ¹` -/

/-- The coordinate `x ↦ x 0` of `ℝ¹`, as a covector. A covector `p` on `ℝ¹` is `p e • coord`. -/
def coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

@[simp]
theorem coord_apply (x : EuclideanSpace ℝ (Fin 1)) : coord x = x 0 :=
  (rfl)

/-- Every point of `ℝ¹` is its coordinate times the unit vector. -/
private theorem eq_smul_single (u : EuclideanSpace ℝ (Fin 1)) :
    u = u 0 • EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  simp

/-- The coordinate of the state is a smooth function on space-time. -/
private theorem contDiff_apply_snd :
    ContDiff ℝ 1 fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 :=
  coord.contDiff.comp contDiff_snd

/-- A control value in the closed unit ball has coordinate in `[-1, 1]`. -/
private theorem abs_apply_le_one {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : |u 0| ≤ 1 :=
  (PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.1 hu)

private theorem neg_single_mem_closedBall :
    -EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Metric.closedBall 0 1 := by
  simp

/-- For dynamics `f(x, u) = u` with a control set containing `-e` and a running cost continuous
along the straight line, the constant control `-e` and the line `s ↦ x - (s - t) e` form an
admissible pair from `(t, x)`. -/
private theorem isAdmissiblePair_neg_single {P : ControlProblem 1 1} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hU : -EuclideanSpace.single 0 1 ∈ P.U)
    (hf : ∀ x u, P.f x u = u)
    (hL : Continuous fun s ↦ P.L (x - (s - t) • EuclideanSpace.single 0 1)
      (-EuclideanSpace.single 0 1)) :
    P.IsAdmissiblePair t x (fun _ ↦ -EuclideanSpace.single 0 1)
      (fun s ↦ x - (s - t) • EuclideanSpace.single 0 1) := by
  refine ⟨measurable_const, fun _ ↦ hU, by fun_prop, ?_, hL.integrableOn_Icc, fun s _ ↦ ?_⟩
  · simpa only [hf] using integrableOn_const measure_Icc_lt_top.ne
  · simp [hf, sub_eq_add_neg]

/-! ### The sign of the adjoint equation -/

/-- The problem `y' = u` in `ℝ¹` with `|u| ≤ 1`, running cost `L(x, u) = x`, no terminal cost
and horizon `T`. -/
@[expose, simps -fullyApplied]
def runningCostProblem (T : ℝ) : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f _ u := u
  L x _ := x 0
  g _ := 0
  T := T

/-- The constant control `-1` and its trajectory `s ↦ x - (s - t)` form an admissible pair of
`runningCostProblem T` from `(t, x)`. -/
theorem isAdmissiblePair_runningCostProblem (T t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (runningCostProblem T).IsAdmissiblePair t x (fun _ ↦ -EuclideanSpace.single 0 1)
      (fun s ↦ x - (s - t) • EuclideanSpace.single 0 1) :=
  isAdmissiblePair_neg_single neg_single_mem_closedBall (fun _ _ ↦ rfl) (by
    simp only [runningCostProblem_L]
    fun_prop)

/-- The value function `v(t, x) = x (T - t) - (T - t)² / 2` of `runningCostProblem T`. -/
def runningCostValue (T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  z.2 0 * (T - z.1) - (T - z.1) ^ 2 / 2

theorem contDiff_runningCostValue (T : ℝ) : ContDiff ℝ 1 (runningCostValue T) := by
  unfold runningCostValue
  have := contDiff_apply_snd
  fun_prop

/-- `∂ₜv(s, x) = T - s - x`. -/
theorem timeFDeriv_runningCostValue (T s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    timeFDeriv (runningCostValue T) s x = T - s - x 0 := by
  refine (hasDerivAt_parameterCurve ((contDiff_runningCostValue T).differentiable
    one_ne_zero _)).unique ?_
  have h1 : HasDerivAt (fun s ↦ T - s) (-1) s := by simpa using (hasDerivAt_id' s).const_sub T
  convert (h1.const_mul (x 0)).sub ((h1.pow 2).div_const 2) using 1
  · funext r
    simp [runningCostValue]
  · norm_num
    ring

/-- `∂ₓv(s, x) = T - s`. -/
theorem spatialFDeriv_runningCostValue (T s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialFDeriv (𝕜 := ℝ) (runningCostValue T) x s = (T - s) • coord := by
  rw [← fderiv_timeSlice ((contDiff_runningCostValue T).differentiable one_ne_zero _)]
  refine HasFDerivAt.fderiv ?_
  have := (coord.hasFDerivAt (x := x)).mul_const (T - s)
    |>.sub_const ((T - s) ^ 2 / 2)
  convert this using 1
  · ext v
    simp [runningCostValue, mul_comm]

/-- **Optimality for the running cost `x`.** From `(t, x)` with `t ≤ T`, the constant control `-1`
costs `x (T - t) - (T - t)² / 2`, and this is the least cost. -/
theorem isLeast_costs_runningCostProblem {T t : ℝ} (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    (runningCostProblem T).cost t (fun _ ↦ -EuclideanSpace.single 0 1)
        (fun s ↦ x - (s - t) • EuclideanSpace.single 0 1) =
      x 0 * (T - t) - (T - t) ^ 2 / 2 ∧
    IsLeast ((runningCostProblem T).costs t x) (x 0 * (T - t) - (T - t) ^ 2 / 2) := by
  refine isLeast_costs_of_hjb (contDiff_runningCostValue T) (fun x ↦ by simp [runningCostValue])
    ht (fun s hs x' u hu ↦ ?_) (isAdmissiblePair_runningCostProblem T t x)
    (ae_of_all _ fun s _ ↦ ?_)
  · have hu1 := abs_apply_le_one hu
    have hsT : 0 ≤ T - s := sub_nonneg.2 hs.2.le
    rw [timeFDeriv_runningCostValue, spatialFDeriv_runningCostValue]
    simp only [runningCostProblem_f, runningCostProblem_L]
    simp
    nlinarith [neg_abs_le (u 0)]
  · rw [timeFDeriv_runningCostValue, spatialFDeriv_runningCostValue]
    simp
    ring

/-- The value function of `runningCostProblem T` is `v(t, x) = x (T - t) - (T - t)² / 2` for
`t ≤ T`. -/
theorem valueFunction_runningCostProblem {T t : ℝ} (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    (runningCostProblem T).valueFunction t x = x 0 * (T - t) - (T - t) ^ 2 / 2 :=
  ((valueFunction_def _ t x).trans (isLeast_costs_runningCostProblem ht x).2.csInf_eq)

/-- From the state `0.7` at time `0`, with horizon `T = 1.5`, the least cost is `-0.075`. -/
theorem valueFunction_runningCostProblem_example :
    (runningCostProblem (3 / 2)).valueFunction 0 ((7 / 10 : ℝ) • EuclideanSpace.single 0 1) =
      -3 / 40 := by
  rw [valueFunction_runningCostProblem (by norm_num)]
  norm_num

/-- The costate `p s = T - s` of `runningCostProblem T` along the optimal control `-1`. -/
def runningCostCostate (T s : ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (T - s) • coord

@[simp]
theorem runningCostCostate_apply (T s : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    runningCostCostate T s v = (T - s) * v 0 := by
  simp [runningCostCostate]

/-- **The costate is the spatial derivative of the value function.** For `runningCostProblem T`,
`∂ₓv(s, x) = p s` at every state `x`, in particular along the optimal trajectory. -/
theorem spatialFDeriv_runningCostValue_eq_runningCostCostate (T s : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialFDeriv (𝕜 := ℝ) (runningCostValue T) x s = runningCostCostate T s :=
  spatialFDeriv_runningCostValue T s x

/-- The derivative of the coordinate map `x ↦ x 0` of `ℝ¹` is `coord`. -/
private theorem fderiv_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0) x = coord :=
  coord.fderiv

/-- **The adjoint equation for the running cost `x`.** Along the pair of the control `-1` from
`(t, x)`, the costate `p s = T - s` solves
`p s = Dg(y T) + ∫ r in s..T, (p r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))`, that is, `p' = -1` with
`p T = 0`. -/
theorem runningCostCostate_eq_fderiv_add_integral (T t s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    runningCostCostate T s =
      fderiv ℝ (runningCostProblem T).g (x - (T - t) • EuclideanSpace.single 0 1) +
        ∫ r in s..T, ((runningCostCostate T r).comp
          (fderiv ℝ (fun x' ↦ (runningCostProblem T).f x' (-EuclideanSpace.single 0 1))
            (x - (r - t) • EuclideanSpace.single 0 1)) +
          fderiv ℝ (fun x' ↦ (runningCostProblem T).L x' (-EuclideanSpace.single 0 1))
            (x - (r - t) • EuclideanSpace.single 0 1)) := by
  simp [fderiv_apply_zero, runningCostCostate]

/-- **The minimum condition for the running cost `x`.** Before the horizon, the optimal control
`-1` minimizes `u ↦ p s (f(y s, u)) + L(y s, u) = (T - s) u + y s` over `U = [-1, 1]`. -/
theorem runningCostProblem_minimum_condition {T s : ℝ} (hs : s ≤ T) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ (runningCostProblem T).U) :
    runningCostCostate T s ((runningCostProblem T).f (x - (s - t) • EuclideanSpace.single 0 1)
        (-EuclideanSpace.single 0 1)) +
        (runningCostProblem T).L (x - (s - t) • EuclideanSpace.single 0 1)
          (-EuclideanSpace.single 0 1) ≤
      runningCostCostate T s ((runningCostProblem T).f
          (x - (s - t) • EuclideanSpace.single 0 1) u) +
        (runningCostProblem T).L (x - (s - t) • EuclideanSpace.single 0 1) u := by
  have hu1 := abs_apply_le_one hu
  simp only [runningCostProblem_f, runningCostProblem_L, runningCostCostate_apply,
    add_le_add_iff_right]
  simp only [PiLp.neg_apply, PiLp.single_apply, ite_true]
  nlinarith [neg_abs_le (u 0), sub_nonneg.2 hs]

/-- The solution `q s = s - T` of the adjoint equation of `runningCostProblem T` with the sign
of the integral reversed, `p' = +1` with `p T = 0`. -/
def wrongCostate (T s : ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (s - T) • coord

@[simp]
theorem wrongCostate_apply (T s : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    wrongCostate T s v = (s - T) * v 0 := by
  simp [wrongCostate]

/-- With the sign of the integral reversed, `q s = s - T` solves
`q s = Dg(y T) - ∫ r in s..T, (q r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))`. -/
theorem wrongCostate_eq_fderiv_sub_integral (T t s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    wrongCostate T s =
      fderiv ℝ (runningCostProblem T).g (x - (T - t) • EuclideanSpace.single 0 1) -
        ∫ r in s..T, ((wrongCostate T r).comp
          (fderiv ℝ (fun x' ↦ (runningCostProblem T).f x' (-EuclideanSpace.single 0 1))
            (x - (r - t) • EuclideanSpace.single 0 1)) +
          fderiv ℝ (fun x' ↦ (runningCostProblem T).L x' (-EuclideanSpace.single 0 1))
            (x - (r - t) • EuclideanSpace.single 0 1)) := by
  simp [fderiv_apply_zero, wrongCostate, ← neg_smul]

/-- **The wrong sign selects the wrong control.** Strictly before the horizon, the reversed
costate `q s = s - T` makes the control `1` strictly better than the optimal control `-1` in
`u ↦ q s (f(y s, u)) + L(y s, u)`, so the optimal control would violate the minimum condition. -/
theorem lt_wrongCostate_apply_neg {T s : ℝ} (hs : s < T) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    wrongCostate T s ((runningCostProblem T).f (x - (s - t) • EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1)) +
        (runningCostProblem T).L (x - (s - t) • EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1) <
      wrongCostate T s ((runningCostProblem T).f (x - (s - t) • EuclideanSpace.single 0 1)
          (-EuclideanSpace.single 0 1)) +
        (runningCostProblem T).L (x - (s - t) • EuclideanSpace.single 0 1)
          (-EuclideanSpace.single 0 1) := by
  simp only [runningCostProblem_f, runningCostProblem_L, wrongCostate_apply,
    add_lt_add_iff_right]
  simp only [PiLp.neg_apply, PiLp.single_apply, ite_true]
  linarith

/-- The Hamiltonian of `runningCostProblem T` is `H(x, p) = |p| - x`, with the covector `p` read
as the number `p e`. -/
theorem hamiltonian_runningCostProblem (T : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    (runningCostProblem T).hamiltonian x p = |p (EuclideanSpace.single 0 1)| - x 0 := by
  rw [hamiltonian_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rcases le_total 0 (p (EuclideanSpace.single 0 1)) with h | h
    · exact ⟨-EuclideanSpace.single 0 1, neg_single_mem_closedBall, by simp [abs_of_nonneg h]⟩
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [abs_of_nonpos h]⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hu1 := abs_apply_le_one hu
    have hpu : p u = u 0 * p (EuclideanSpace.single 0 1) := by
      conv_lhs => rw [eq_smul_single u]
      simp
    simp only [runningCostProblem_f, runningCostProblem_L, hpu, sub_le_sub_iff_right]
    calc -(u 0 * p (EuclideanSpace.single 0 1))
        ≤ |u 0 * p (EuclideanSpace.single 0 1)| := neg_le_abs _
      _ = |u 0| * |p (EuclideanSpace.single 0 1)| := abs_mul _ _
      _ ≤ |p (EuclideanSpace.single 0 1)| := mul_le_of_le_one_left (abs_nonneg _) hu1

/-- **The Hamilton–Jacobi–Bellman equation.** Before the horizon, the value function
`v(t, x) = x (T - t) - (T - t)² / 2` of `runningCostProblem T` solves
`-∂ₜv + H(x, ∂ₓv) = -∂ₜv + |∂ₓv| - x = 0`. -/
theorem neg_timeFDeriv_add_hamiltonian_runningCostValue {T t : ℝ} (ht : t ≤ T)
    (x : EuclideanSpace ℝ (Fin 1)) :
    -timeFDeriv (runningCostValue T) t x +
      (runningCostProblem T).hamiltonian x (spatialFDeriv (runningCostValue T) x t) = 0 := by
  rw [timeFDeriv_runningCostValue, hamiltonian_runningCostProblem,
    spatialFDeriv_runningCostValue]
  simp [abs_of_nonneg (sub_nonneg.2 ht)]

/-! ### Damped dynamics -/

/-- The problem `y' = -y + u` in `ℝ¹` with `|u| ≤ 1`, no running cost, terminal cost `g(x) = x`
and horizon `T`. -/
@[expose, simps -fullyApplied]
def dampedProblem (T : ℝ) : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f x u := -x + u
  L _ _ := 0
  g x := x 0
  T := T

/-- The constant control `-1` and its trajectory `s ↦ e^(-(s - t)) (x + 1) - 1` form an admissible
pair of `dampedProblem T` from `(t, x)`. -/
theorem isAdmissiblePair_dampedProblem (T t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (dampedProblem T).IsAdmissiblePair t x (fun _ ↦ -EuclideanSpace.single 0 1)
      (fun s ↦ Real.exp (-(s - t)) • (x + EuclideanSpace.single 0 1) -
        EuclideanSpace.single 0 1) := by
  have hF (r : ℝ) : HasDerivAt (fun r ↦ Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1))
      (-Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1)) r := by
    have := ((((hasDerivAt_id' r).sub_const t).neg).exp).smul_const
      (x + EuclideanSpace.single 0 1)
    simpa using this
  have hcont : Continuous fun r ↦ -Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1) := by
    fun_prop
  have hf : (fun r ↦ (dampedProblem T).f (Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1) -
      EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1)) =
      fun r ↦ -Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1) := by
    funext r
    simp only [dampedProblem_f, neg_smul]
    abel
  refine ⟨measurable_const, fun _ ↦ neg_single_mem_closedBall, by fun_prop, ?_, ?_,
    fun s _ ↦ ?_⟩
  · rw [hf]
    exact hcont.integrableOn_Icc
  · simp
  · rw [hf, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF r)
      (hcont.intervalIntegrable _ _)]
    simp only [sub_self, neg_zero, Real.exp_zero, one_smul]
    abel

/-- The value function `v(t, x) = e^(t - T) (x + 1) - 1` of `dampedProblem T`. -/
def dampedValue (T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (z.1 - T) * (z.2 0 + 1) - 1

theorem contDiff_dampedValue (T : ℝ) : ContDiff ℝ 1 (dampedValue T) := by
  unfold dampedValue
  have := contDiff_apply_snd
  fun_prop

/-- `∂ₜv(s, x) = e^(s - T) (x + 1)`. -/
theorem timeFDeriv_dampedValue (T s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    timeFDeriv (dampedValue T) s x = Real.exp (s - T) * (x 0 + 1) := by
  refine (hasDerivAt_parameterCurve ((contDiff_dampedValue T).differentiable
    one_ne_zero _)).unique ?_
  have := ((((hasDerivAt_id' s).sub_const T).exp).mul_const (x 0 + 1)).sub_const 1
  simpa [dampedValue] using this

/-- `∂ₓv(s, x) = e^(s - T)`. -/
theorem spatialFDeriv_dampedValue (T s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialFDeriv (𝕜 := ℝ) (dampedValue T) x s = Real.exp (s - T) • coord := by
  rw [← fderiv_timeSlice ((contDiff_dampedValue T).differentiable one_ne_zero _)]
  refine HasFDerivAt.fderiv ?_
  have := (((coord.hasFDerivAt (x := x)).add_const 1).const_mul (Real.exp (s - T))).sub_const 1
  convert this using 1
  · ext v
    simp [dampedValue]

/-- **Optimality for the damped dynamics.** From `(t, x)` with `t ≤ T`, the constant control `-1`
costs `e^(t - T) (x + 1) - 1`, and this is the least cost. -/
theorem isLeast_costs_dampedProblem {T t : ℝ} (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    (dampedProblem T).cost t (fun _ ↦ -EuclideanSpace.single 0 1)
        (fun s ↦ Real.exp (-(s - t)) • (x + EuclideanSpace.single 0 1) -
          EuclideanSpace.single 0 1) =
      Real.exp (t - T) * (x 0 + 1) - 1 ∧
    IsLeast ((dampedProblem T).costs t x) (Real.exp (t - T) * (x 0 + 1) - 1) := by
  refine isLeast_costs_of_hjb (contDiff_dampedValue T) (fun x ↦ by simp [dampedValue])
    ht (fun s _ x' u hu ↦ ?_) (isAdmissiblePair_dampedProblem T t x)
    (ae_of_all _ fun s _ ↦ ?_)
  · have hu1 := abs_apply_le_one hu
    rw [timeFDeriv_dampedValue, spatialFDeriv_dampedValue]
    simp only [dampedProblem_f, dampedProblem_L]
    simp
    nlinarith [neg_abs_le (u 0), Real.exp_pos (s - T)]
  · rw [timeFDeriv_dampedValue, spatialFDeriv_dampedValue]
    simp
    ring

/-- The costate `p s = e^(s - T)` of `dampedProblem T` along the optimal control `-1`. -/
def dampedCostate (T s : ℝ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  Real.exp (s - T) • coord

@[simp]
theorem dampedCostate_apply (T s : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    dampedCostate T s v = Real.exp (s - T) * v 0 := by
  simp [dampedCostate]

/-- **The adjoint equation for the damped dynamics.** Along the pair of the control `-1` from
`(t, x)`, the costate `p s = e^(s - T)` solves
`p s = Dg(y T) + ∫ r in s..T, (p r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))`, that is, `p' = p` with
`p T = 1`. -/
theorem dampedCostate_eq_fderiv_add_integral (T t s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    dampedCostate T s =
      fderiv ℝ (dampedProblem T).g (Real.exp (-(T - t)) • (x + EuclideanSpace.single 0 1) -
          EuclideanSpace.single 0 1) +
        ∫ r in s..T, ((dampedCostate T r).comp
          (fderiv ℝ (fun x' ↦ (dampedProblem T).f x' (-EuclideanSpace.single 0 1))
            (Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1) -
              EuclideanSpace.single 0 1)) +
          fderiv ℝ (fun x' ↦ (dampedProblem T).L x' (-EuclideanSpace.single 0 1))
            (Real.exp (-(r - t)) • (x + EuclideanSpace.single 0 1) -
              EuclideanSpace.single 0 1)) := by
  have hexp : ∫ r in s..T, Real.exp (r - T) = 1 - Real.exp (s - T) := by
    rw [intervalIntegral.integral_comp_sub_right (fun r ↦ Real.exp r), integral_exp, sub_self,
      Real.exp_zero]
  have hf (y : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (fun x' ↦ -x' + -EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) y =
        -ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id y).neg.add_const _).fderiv
  simp only [dampedProblem_g, dampedProblem_f, dampedProblem_L, fderiv_apply_zero, hf,
    fderiv_const_apply, add_zero, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
    intervalIntegral.integral_neg, dampedCostate, intervalIntegral.integral_smul_const, hexp]
  ext v
  simp
  ring

/-- **The minimum condition for the damped dynamics.** The costate `p s = e^(s - T)` is positive,
and the optimal control `-1` minimizes `u ↦ p s (f(y s, u)) + L(y s, u) = e^(s - T) (u - y s)`
over `U = [-1, 1]`. -/
theorem dampedProblem_minimum_condition (T t s : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ (dampedProblem T).U) :
    0 < dampedCostate T s (EuclideanSpace.single 0 1) ∧
    dampedCostate T s ((dampedProblem T).f (Real.exp (-(s - t)) • (x + EuclideanSpace.single 0 1) -
        EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1)) +
        (dampedProblem T).L (Real.exp (-(s - t)) • (x + EuclideanSpace.single 0 1) -
          EuclideanSpace.single 0 1) (-EuclideanSpace.single 0 1) ≤
      dampedCostate T s ((dampedProblem T).f (Real.exp (-(s - t)) •
          (x + EuclideanSpace.single 0 1) - EuclideanSpace.single 0 1) u) +
        (dampedProblem T).L (Real.exp (-(s - t)) • (x + EuclideanSpace.single 0 1) -
          EuclideanSpace.single 0 1) u := by
  have hu1 := abs_apply_le_one hu
  refine ⟨by simp [Real.exp_pos], ?_⟩
  simp only [dampedProblem_f, dampedProblem_L, dampedCostate_apply, add_zero]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.single_apply, ite_true]
  nlinarith [neg_abs_le (u 0), Real.exp_pos (s - T)]

/-! ### A quadratic terminal cost -/

/-- The problem `y' = u` in `ℝ¹` with `|u| ≤ 1`, no running cost, terminal cost `g(x) = x² / 2`
and horizon `T = 1`. -/
@[expose, simps -fullyApplied]
def quadraticProblem : ControlProblem 1 1 where
  U := Metric.closedBall 0 1
  f _ u := u
  L _ _ := 0
  g x := x 0 ^ 2 / 2
  T := 1

/-- The constant control `-1` and its trajectory `s ↦ 2 - s` form an admissible pair of
`quadraticProblem` from the state `2` at time `0`. -/
theorem isAdmissiblePair_quadraticProblem :
    quadraticProblem.IsAdmissiblePair 0 ((2 : ℝ) • EuclideanSpace.single 0 1)
      (fun _ ↦ -EuclideanSpace.single 0 1)
      (fun s ↦ (2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1) :=
  isAdmissiblePair_neg_single neg_single_mem_closedBall (fun _ _ ↦ rfl) continuous_const

/-- **Optimality for the quadratic terminal cost.** From the state `2` at time `0`, the constant
control `-1` reaches `y 1 = 1` with cost `1 / 2`, and this is the least cost. -/
theorem isLeast_costs_quadraticProblem :
    quadraticProblem.cost 0 (fun _ ↦ -EuclideanSpace.single 0 1)
        (fun s ↦ (2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1) =
      1 / 2 ∧
    IsLeast (quadraticProblem.costs 0 ((2 : ℝ) • EuclideanSpace.single 0 1)) (1 / 2) := by
  have hc : quadraticProblem.cost 0 (fun _ ↦ -EuclideanSpace.single 0 1)
      (fun s ↦ (2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1) =
      1 / 2 := by
    rw [cost_def]
    norm_num [quadraticProblem]
  refine ⟨hc, hc ▸ isAdmissiblePair_quadraticProblem.cost_mem_costs, ?_⟩
  intro c hcmem
  obtain ⟨β, z, h, rfl⟩ := mem_costs.1 hcmem
  -- Every trajectory moves at unit speed at most, so it ends at a state at least `1`.
  have hz := h.norm_sub_le_mul (M := 1) (fun _ u hu ↦ mem_closedBall_zero_iff.1 hu)
    (s := 1) ⟨zero_le_one, le_rfl⟩
  have h0 := (PiLp.norm_apply_le (z 1 - (2 : ℝ) • EuclideanSpace.single 0 1) 0).trans hz
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
    mul_one, Real.norm_eq_abs, sub_zero] at h0
  rw [cost_def]
  simp only [quadraticProblem_L, quadraticProblem_T, quadraticProblem_g,
    intervalIntegral.integral_zero, zero_add]
  nlinarith [(abs_le.1 h0).1]

/-- **The adjoint equation for the quadratic terminal cost.** Along the optimal pair, the constant
costate `p ≡ 1` solves `p s = Dg(y 1) + ∫ r in s..1, (p r ∘ ∂ₓf(y r, α r) + ∂ₓL(y r, α r))`: the
dynamics and the running cost do not depend on the state, and `Dg(y 1) = y 1 = 1`. -/
theorem coord_eq_fderiv_add_integral_quadraticProblem (s : ℝ) :
    coord =
      fderiv ℝ quadraticProblem.g
          ((2 : ℝ) • EuclideanSpace.single 0 1 - (1 - 0) • EuclideanSpace.single 0 1) +
        ∫ r in s..1, (coord.comp
          (fderiv ℝ (fun x' ↦ quadraticProblem.f x' (-EuclideanSpace.single 0 1))
            ((2 : ℝ) • EuclideanSpace.single 0 1 - (r - 0) • EuclideanSpace.single 0 1)) +
          fderiv ℝ (fun x' ↦ quadraticProblem.L x' (-EuclideanSpace.single 0 1))
            ((2 : ℝ) • EuclideanSpace.single 0 1 - (r - 0) • EuclideanSpace.single 0 1)) := by
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2 / 2) coord
      ((2 : ℝ) • EuclideanSpace.single 0 1 - (1 - 0) • EuclideanSpace.single 0 1) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2 / 2) =
        fun x ↦ coord x ^ 2 * (1 / 2) := by
      funext v
      simp only [coord_apply]
      ring
    rw [hfun]
    refine (((coord.hasFDerivAt).pow 2).mul_const (1 / 2 : ℝ)).congr_fderiv ?_
    ext
    norm_num
    ring
  simp only [quadraticProblem_g, hg.fderiv, quadraticProblem_f, quadraticProblem_L,
    fderiv_const_apply, ContinuousLinearMap.comp_zero, add_zero, intervalIntegral.integral_zero]

/-- **The minimum condition for the quadratic terminal cost.** The costate `p ≡ 1` makes the
optimal control `-1` minimize `u ↦ p s (f(y s, u)) + L(y s, u) = u` over `U = [-1, 1]`. -/
theorem quadraticProblem_minimum_condition (s : ℝ) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ quadraticProblem.U) :
    coord (quadraticProblem.f
        ((2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1)
        (-EuclideanSpace.single 0 1)) +
        quadraticProblem.L
          ((2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1)
          (-EuclideanSpace.single 0 1) ≤
      coord (quadraticProblem.f
          ((2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1) u) +
        quadraticProblem.L
          ((2 : ℝ) • EuclideanSpace.single 0 1 - (s - 0) • EuclideanSpace.single 0 1) u := by
  have hu1 := abs_apply_le_one hu
  simp only [quadraticProblem_f, quadraticProblem_L, coord_apply, add_zero, PiLp.neg_apply,
    PiLp.single_apply, ite_true]
  linarith [neg_abs_le (u 0)]

end TauCeti.PontryaginExample
