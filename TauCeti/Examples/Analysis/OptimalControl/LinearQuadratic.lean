/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.OptimalControl.ValueFunction
public import TauCeti.Analysis.OptimalControl.Verification
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The scalar linear-quadratic problem

A worked example of the verification theorem `TauCeti.ControlProblem.isLeast_costs_of_hjb`. Take
`n = m = 1`, the control set `U = ℝ`, the dynamics `y' = u`, the running cost `L(x, u) = u² / 2`,
the terminal cost `g(x) = x² / 2` and a terminal time `T`. From `(t, x)` with `t ≤ T`:

* the function `w(t, x) = x² / (2 (1 + T - t))` satisfies
  `∂ₜw + ∂ₓw u + u² / 2 = (u + ∂ₓw)² / 2 ≥ 0`, with equality exactly at `u = -x / (1 + T - t)`;
* the constant control `-x / (1 + T - t)`, whose trajectory is
  `y(s) = x (1 + T - s) / (1 + T - t)`, attains equality along its trajectory;
* so that control is optimal, and the value of the problem is `x² / (2 (1 + T - t))`
  (`TauCeti.LinearQuadraticExample.isLeast_costs`,
  `TauCeti.LinearQuadraticExample.valueFunction_eq`).

The control set is unbounded and the costs are unbounded above, so the standing assumptions
`TauCeti.ControlProblem.Assumptions` fail; the verification theorem uses none of them.

The function `x² / (2 (1 + T - t))` blows up at `t = 1 + T`, while the verification theorem asks
for a `C¹` function on the whole of space-time. We therefore replace the denominator `1 + (T - s)`
by the smooth positive function `TauCeti.LinearQuadraticExample.denom T`, which agrees with it for
`s ≤ T`; the resulting function `TauCeti.LinearQuadraticExample.value T` is `C¹` on `ℝ × ℝ` and
has the same values and derivatives on `(-∞, T) × ℝ`.

The costs of constant controls are computed directly as well
(`TauCeti.LinearQuadraticExample.cost_const`), and with `T = 3 / 2` the values from `(0, 1)`,
`(1 / 2, -2)` and `(1, 3)` are `1 / 5`, `1` and `3`.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.1.4 (the verification theorem) and §6.1 (the
  linear-quadratic regulator, of which this is the scalar case with unit weights).
-/

public section

noncomputable section

namespace TauCeti.LinearQuadraticExample

open Set MeasureTheory

/-- The scalar linear-quadratic problem with terminal time `T`: control values in `U = ℝ`,
dynamics `y' = u`, running cost `L(x, u) = u² / 2` and terminal cost `g(x) = x² / 2`. -/
def problem (T : ℝ) : ControlProblem 1 1 where
  U := univ
  f _ u := u
  L _ u := u 0 ^ 2 / 2
  g x := x 0 ^ 2 / 2
  T := T

@[simp] theorem problem_U (T : ℝ) : (problem T).U = univ := (rfl)

@[simp] theorem problem_f (T : ℝ) (x u : EuclideanSpace ℝ (Fin 1)) : (problem T).f x u = u :=
  (rfl)

@[simp] theorem problem_L (T : ℝ) (x u : EuclideanSpace ℝ (Fin 1)) :
    (problem T).L x u = u 0 ^ 2 / 2 := (rfl)

@[simp] theorem problem_g (T : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (problem T).g x = x 0 ^ 2 / 2 := (rfl)

@[simp] theorem problem_T (T : ℝ) : (problem T).T = T := (rfl)

variable {T t s : ℝ}

/-! ### A smooth denominator -/

/-- A smooth function of time, positive everywhere (`TauCeti.LinearQuadraticExample.denom_pos`),
equal to `1 + (T - s)` for `s ≤ T` (`TauCeti.LinearQuadraticExample.denom_of_le`). Unlike
`1 + (T - s)`, it does not vanish at `s = 1 + T`. -/
def denom (T s : ℝ) : ℝ :=
  1 + (T - s) + 2 * (s - T) * Real.smoothTransition (s - T)

/-- Before the horizon, the denominator is `1 + (T - s)`. -/
theorem denom_of_le (h : s ≤ T) : denom T s = 1 + (T - s) := by
  simp [denom, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The denominator is positive everywhere. -/
theorem denom_pos (T s : ℝ) : 0 < denom T s := by
  unfold denom
  rcases le_or_gt (s - T) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    linarith
  rcases le_or_gt 1 (s - T) with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le h1]
    linarith
  · nlinarith [mul_nonneg h.le (Real.smoothTransition.nonneg (s - T))]

/-- The denominator is smooth. -/
theorem contDiff_denom {n : ℕ∞} : ContDiff ℝ n (denom T) :=
  (contDiff_const.add (contDiff_const.sub contDiff_id)).add
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The reciprocal of the denominator has derivative `1 / (1 + (T - s))²` before the horizon. -/
private theorem hasDerivAt_inv_denom (hs : s < T) :
    HasDerivAt (fun s ↦ (denom T s)⁻¹) (1 / (1 + (T - s)) ^ 2) s := by
  have hd : HasDerivAt (denom T) (-1) s := by
    have h : HasDerivAt (fun s ↦ 1 + (T - s)) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub T).const_add 1
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iic_mem_nhds hs] with r hr
    exact denom_of_le hr
  convert hd.inv (denom_pos T s).ne' using 1
  rw [denom_of_le hs.le]
  ring

/-! ### The value function, extended to space-time -/

/-- The value `x² / (2 (1 + T - t))` of the problem from `(t, x)`, with the denominator
`1 + (T - t)` replaced by `TauCeti.LinearQuadraticExample.denom T t` so that the function is `C¹`
on all of space-time. -/
def value (T : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  z.2 0 ^ 2 / (2 * denom T z.1)

/-- Up to the horizon, the value is `x² / (2 (1 + T - t))`. -/
theorem value_of_le (x : EuclideanSpace ℝ (Fin 1)) (ht : t ≤ T) :
    value T (t, x) = x 0 ^ 2 / (2 * (1 + (T - t))) := by
  rw [value, denom_of_le ht]

/-- At the horizon, the value is the terminal cost `x² / 2`. -/
theorem value_terminal (x : EuclideanSpace ℝ (Fin 1)) : value T (T, x) = x 0 ^ 2 / 2 := by
  rw [value_of_le x le_rfl]
  ring

/-- The value is smooth on all of space-time. -/
theorem contDiff_value {n : ℕ∞} : ContDiff ℝ n (value T) := by
  have hπ : ContDiff ℝ n fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 :=
    (contDiff_piLp_apply 2).comp contDiff_snd
  exact (hπ.pow 2).div (contDiff_const.mul (contDiff_denom.comp contDiff_fst))
    fun z ↦ by positivity [denom_pos T z.1]

/-- The projection `(t, x) ↦ x` of space-time onto the state, read as a number. -/
private abbrev stateCoord : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ _)

/-- The derivative of the value before the horizon, as the product of `x² / 2` and
`1 / denom T s`. -/
private theorem hasFDerivAt_value (hs : s < T) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (value T)
      ((x 0 ^ 2 / 2) • ((1 / (1 + (T - s)) ^ 2) • ContinuousLinearMap.fst ℝ ℝ _) +
        (denom T s)⁻¹ • (x 0 • stateCoord)) (s, x) := by
  have h1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 ^ 2 / 2)
      (x 0 • stateCoord) (s, x) := by
    convert ((stateCoord.hasFDerivAt (x := (s, x))).pow 2).mul_const (1 / 2 : ℝ) using 1
    · ext z
      simp [div_eq_mul_inv]
    · ext <;> simp
      ring
  have h2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (denom T z.1)⁻¹)
      ((1 / (1 + (T - s)) ^ 2) • ContinuousLinearMap.fst ℝ ℝ _) (s, x) :=
    (hasDerivAt_inv_denom hs).comp_hasFDerivAt (f := Prod.fst) (s, x) hasFDerivAt_fst
  convert h1.mul h2 using 1
  ext z
  simp only [value, Pi.mul_apply]
  ring

/-- Before the horizon, the time derivative of the value is `x² / (2 (1 + T - s)²)`. -/
theorem timeFDeriv_value (hs : s < T) (x : EuclideanSpace ℝ (Fin 1)) :
    timeFDeriv (value T) s x = x 0 ^ 2 / (2 * (1 + (T - s)) ^ 2) := by
  have hD : 1 + (T - s) ≠ 0 := by linarith
  rw [timeFDeriv_apply, (hasFDerivAt_value hs x).fderiv]
  simp
  field_simp

/-- Before the horizon, the spatial derivative of the value is `v ↦ x v / (1 + T - s)`. -/
theorem spatialFDeriv_value_apply (hs : s < T) (x v : EuclideanSpace ℝ (Fin 1)) :
    spatialFDeriv (𝕜 := ℝ) (value T) x s v = x 0 * v 0 / (1 + (T - s)) := by
  rw [spatialFDeriv_apply, (hasFDerivAt_value hs x).fderiv, denom_of_le hs.le]
  simp
  ring

/-! ### The Hamilton–Jacobi–Bellman equation -/

/-- Before the horizon, the Hamilton–Jacobi–Bellman expression of the value is a square:
`∂ₜw + ∂ₓw u + u² / 2 = (u + x / (1 + T - s))² / 2`. -/
theorem timeFDeriv_add_spatialFDeriv_add_L (hs : s < T) (x u : EuclideanSpace ℝ (Fin 1)) :
    timeFDeriv (value T) s x + spatialFDeriv (𝕜 := ℝ) (value T) x s ((problem T).f x u) +
      (problem T).L x u = (u 0 + x 0 / (1 + (T - s))) ^ 2 / 2 := by
  have hD : 1 + (T - s) ≠ 0 := by linarith
  rw [timeFDeriv_value hs, problem_f, spatialFDeriv_value_apply hs, problem_L]
  field_simp
  ring

/-! ### Constant controls -/

/-- The constant control `c` and its trajectory `s ↦ x + (s - t) c` form an admissible pair from
`(t, x)`. -/
theorem isAdmissiblePair_const (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    (problem T).IsAdmissiblePair t x (fun _ ↦ EuclideanSpace.single 0 c)
      (fun s ↦ x + (s - t) • EuclideanSpace.single 0 c) := by
  refine ⟨measurable_const, fun _ ↦ trivial, by fun_prop,
    integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne,
    fun s _ ↦ ?_⟩
  simp

/-- The cost of the constant control `c` from `(t, x)` is
`(T - t) c² / 2 + (x + (T - t) c)² / 2`. -/
theorem cost_const (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    (problem T).cost t (fun _ ↦ EuclideanSpace.single 0 c)
      (fun s ↦ x + (s - t) • EuclideanSpace.single 0 c) =
      (T - t) * c ^ 2 / 2 + (x 0 + (T - t) * c) ^ 2 / 2 := by
  simp [ControlProblem.cost_def]

/-! ### The optimal control and the value -/

/-- **The scalar linear-quadratic problem.** From `(t, x)` with `t ≤ T`, the least cost of the
admissible pairs is `x² / (2 (1 + T - t))`. -/
theorem isLeast_costs (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    IsLeast ((problem T).costs t x) (x 0 ^ 2 / (2 * (1 + (T - t)))) := by
  have hD : 1 + (T - t) ≠ 0 := by linarith
  rw [← value_of_le x ht]
  refine (ControlProblem.isLeast_costs_of_hjb (contDiff_value (n := 1))
    (fun x ↦ by simp [value_terminal]) ht (fun s hs x' u _ ↦ ?_)
    (isAdmissiblePair_const t x (-x 0 / (1 + (T - t)))) (ae_of_all _ fun s hs ↦ ?_)).2
  · rw [problem_T] at hs
    rw [timeFDeriv_add_spatialFDeriv_add_L hs.2]
    positivity
  · rw [problem_T] at hs
    have hDs : 1 + (T - s) ≠ 0 := by linarith [hs.2]
    rw [timeFDeriv_add_spatialFDeriv_add_L hs.2]
    simp
    field_simp
    ring

/-- From `(t, x)` with `t ≤ T`, the constant control `-x / (1 + T - t)`, whose trajectory is
`s ↦ x (1 + T - s) / (1 + T - t)`, costs `x² / (2 (1 + T - t))`, so it is optimal by
`TauCeti.LinearQuadraticExample.isLeast_costs`. -/
theorem cost_optimal (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    (problem T).cost t (fun _ ↦ EuclideanSpace.single 0 (-x 0 / (1 + (T - t))))
      (fun s ↦ x + (s - t) • EuclideanSpace.single 0 (-x 0 / (1 + (T - t)))) =
      x 0 ^ 2 / (2 * (1 + (T - t))) := by
  have hD : 1 + (T - t) ≠ 0 := by linarith
  rw [cost_const]
  field_simp
  ring

/-- The value function of the scalar linear-quadratic problem is `x² / (2 (1 + T - t))` for
`t ≤ T`. -/
theorem valueFunction_eq (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    (problem T).valueFunction t x = x 0 ^ 2 / (2 * (1 + (T - t))) := by
  rw [ControlProblem.valueFunction_def]
  exact (isLeast_costs ht x).csInf_eq

/-! ### Values with `T = 3 / 2`

The values from `(0, 1)`, `(1 / 2, -2)` and `(1, 3)`, confirmed by the costs of the optimal
constant controls `-2 / 5`, `1` and `-2` computed directly from `cost_const`. -/

example : (problem (3 / 2)).valueFunction 0 (EuclideanSpace.single 0 1) = 1 / 5 := by
  rw [valueFunction_eq (by norm_num)]
  norm_num

example : (problem (3 / 2)).valueFunction (1 / 2) (EuclideanSpace.single 0 (-2)) = 1 := by
  rw [valueFunction_eq (by norm_num)]
  norm_num

example : (problem (3 / 2)).valueFunction 1 (EuclideanSpace.single 0 3) = 3 := by
  rw [valueFunction_eq (by norm_num)]
  norm_num

example : (problem (3 / 2)).cost 0 (fun _ ↦ EuclideanSpace.single 0 (-2 / 5))
    (fun s ↦ EuclideanSpace.single 0 1 + (s - 0) • EuclideanSpace.single 0 (-2 / 5)) = 1 / 5 := by
  rw [cost_const]
  norm_num

example : (problem (3 / 2)).cost (1 / 2) (fun _ ↦ EuclideanSpace.single 0 1)
    (fun s ↦ EuclideanSpace.single 0 (-2) + (s - 1 / 2) • EuclideanSpace.single 0 1) = 1 := by
  rw [cost_const]
  norm_num

example : (problem (3 / 2)).cost 1 (fun _ ↦ EuclideanSpace.single 0 (-2))
    (fun s ↦ EuclideanSpace.single 0 3 + (s - 1) • EuclideanSpace.single 0 (-2)) = 3 := by
  rw [cost_const]
  norm_num

end TauCeti.LinearQuadraticExample
