/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
public import TauCeti.Analysis.Calculus.Morse.OneDimensional
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The interval base of a continuation: its flow and the regularity of its scalar operators

A continuation between two Morse functions `f₀` and `f₁` on `X` can be realized as a Morse
function on the product `X × ℝ`, of the form `F(x, t) = C h(t) + f_t(x)` with the double-well
`h(t) = (t² - 1)² / 4` and a large constant `C > 0`. This file studies its base factor, the
function `C h` of the parameter `t` alone (`TauCeti.intervalBasePotential`).

Its negative gradient is the field `a(t) = C t (1 - t²)`. The critical point `0` is a local
maximum, of Morse index `1`, and `1` is a local minimum, of Morse index `0`; the Hessians there
are `-C` and `2 C`. So `0 → 1` is the source-to-sink flow of the parameter, and the endpoint index
shifts of a continuation are `1` at `t = 0` and `0` at `t = 1`. One trajectory from `0` to `1` is

`q(s) = 1 / √(1 + e^{-2 C s})` (`TauCeti.intervalBaseOrbit`),

and along every solution in `(0, 1)` the coordinate `U(t) = log t - (1 / 2) log (1 - t²)`
(`TauCeti.intervalBaseTimeCoordinate`) advances at the constant rate `C`; along `q` it is `C s`.
The time coordinate identifies `(0, 1)` with `ℝ`, with inverse `q` at unit rate.

The flow of the field on the invariant interval `[-1, 1]` is explicit:

`Φ_s(t) = t / √(t² + (1 - t²) e^{-2 C s})` (`TauCeti.intervalBaseFlow`).

It fixes the critical points, preserves `[-1, 1]`, `[0, 1]` and `(0, 1)` and the order of points,
and moves the time coordinate by `C s`. For `C > 0` every flow line in `(0, 1)` runs from `0` to
`1`. Conversely, every trajectory from `0` to `1` is a time translate of `q`: a trajectory with
backward limit in `[-1, 1]` cannot leave `[-1, 1]`, since outside it the field points back
inward, and inside it the trajectories are the flow lines. The flow of the base acts
coordinatewise on the ordered-triangle base `TauCeti.Analysis.Calculus.Morse.TriangleBase` of a
composition of two continuations.

The main results verify that this base is regular, in the sense needed to glue continuation
moduli spaces over it. Along every trajectory `γ` from `0` to `1`, the linearized operator
`ξ ↦ ξ' - a'(γ) ξ` from `W^{1,2}(ℝ, ℝ)` to `L²(ℝ, ℝ)` is Fredholm of index `1`; its kernel is the
line spanned by the velocity `γ'`; it is surjective; and its formal adjoint `-d/ds - a'(γ)` is
injective. At the constant trajectories the linearized operators `d/ds - C` and `d/ds + 2 C` are
bijective.

## Main declarations

* `TauCeti.intervalBasePotential`: the function `C (t² - 1)² / 4`.
* `TauCeti.isNondegenerateCriticalPoint_intervalBasePotential_zero`,
  `TauCeti.morseIndex_intervalBasePotential_zero` and their analogues at `1`: the two critical
  points and their Morse indices.
* `TauCeti.isNondegenerateCriticalPoint_intervalBasePotential_iff` and
  `TauCeti.morseIndex_intervalBasePotential_neg_one`: the critical points are `-1`, `0` and `1`.
* `TauCeti.intervalBaseOrbit` and `TauCeti.isIntegralCurve_intervalBaseOrbit`: a trajectory from
  `0` to `1`, the flow line through `1 / √2` (`TauCeti.intervalBaseOrbit_eq_intervalBaseFlow`).
* `TauCeti.intervalBaseTimeCoordinate` and
  `TauCeti.intervalBaseTimeCoordinate_intervalBaseOrbit`: the coordinate `U` with `U(q(s)) = C s`,
  also along the signed copies `±q`
  (`TauCeti.intervalBaseTimeCoordinate_abs_mul_intervalBaseOrbit`).
* `TauCeti.mul_one_sub_sq_inv_mul_eq_of_hasDerivAt`: the linearized flow along a solution in
  `(0, 1)` preserves `U'(x) w = w / (x (1 - x²))`.
* `TauCeti.bijOn_intervalBaseTimeCoordinate` and
  `TauCeti.intervalBaseOrbit_one_intervalBaseTimeCoordinate`: `U` identifies `(0, 1)` with `ℝ`.
* `TauCeti.exists_intervalBaseOrbit_eq`: for `C ≠ 0`, the trajectory `q` passes through every
  point of `(0, 1)`.
* `TauCeti.intervalBaseOrbitEReal` and `TauCeti.continuous_intervalBaseOrbitEReal`: the unit-rate
  trajectory `q` at extended times, by its limits `0` at `⊥` and `1` at `⊤`, continuous on `EReal`.
* `TauCeti.intervalBaseSourceGluing`, `TauCeti.intervalBaseTargetGluing`,
  `TauCeti.intervalBaseOrbit_one_add_log`, `TauCeti.intervalBaseOrbit_one_sub_log`,
  `TauCeti.hasDerivAt_intervalBaseSourceGluing_zero`,
  `TauCeti.hasDerivAt_intervalBaseTargetGluing_zero` and
  `TauCeti.hasDerivAt_deriv_intervalBaseTargetGluing_zero`: the unit-rate trajectory `q` in the
  gluing parameter `ρ = e^{-T}` at its two ends, smooth up to `ρ = 0` with rate `1` at `0` (nonzero
  first derivative) and rate `2` at `1` (vanishing first and nonzero second derivative).
* `TauCeti.intervalBaseFlow`, `TauCeti.isIntegralCurve_intervalBaseFlow` and
  `TauCeti.intervalBaseFlow_add`: the flow.
* `TauCeti.intervalBaseTimeCoordinate_intervalBaseFlow`, `TauCeti.strictMonoOn_intervalBaseFlow`,
  `TauCeti.tendsto_intervalBaseFlow_atTop` and `TauCeti.tendsto_intervalBaseFlow_atBot`: its
  action on the time coordinate, its monotonicity and its limits.
* `TauCeti.contDiff_intervalBaseFlow_of_mul_nonneg`,
  `TauCeti.hasDerivAt_intervalBaseFlow_of_mul_nonneg`,
  `TauCeti.mul_one_sub_sq_mul_deriv_intervalBaseFlow`, `TauCeti.le_intervalBaseFlow` and
  `TauCeti.intervalBaseFlow_le_intervalBaseFlow`: for `C s ≥ 0` the time-`s` map is smooth on the
  line with an explicit derivative, carries the field to itself, and moves the points of `[0, 1]`
  up, increasingly with `s`.
* `TauCeti.intervalBaseFlow_mem_Ioo`, `TauCeti.tendsto_intervalBaseFlow_atTop_sign` and
  `TauCeti.tendsto_intervalBaseFlow_atBot_ite`: invariance of `(-1, 1)` and the limits of the flow
  from every point of `[-1, 1]`.
* `TauCeti.eq_intervalBaseFlow_of_isIntegralCurve`: the negative gradient trajectories staying in
  `[-1, 1]` are the flow lines, since the field is Lipschitz there.
* `TauCeti.intervalBaseOrbit_sq_eq_sigmoid`, `TauCeti.one_sub_intervalBaseOrbit_sq` and
  `TauCeti.intervalBaseFlow_eq_intervalBaseOrbit`: the trajectory `q` through the sigmoid, and
  every flow line through `(0, 1)` as a reparametrization of `q`.
* `TauCeti.intervalBaseOrbit_eq_exp_mul_inv_sqrt` and
  `TauCeti.intervalBaseOrbit_eq_inv_sqrt_one_add_exp_sq`: `q` is `ε / √(1 + ε²)` in the gluing
  parameter `ε = e^{C s}` of its source and `1 / √(1 + ε²)` in the gluing parameter
  `ε = e^{-C s}` of its sink, a function of `ε²`.
* `TauCeti.intervalBaseOrbit_add_log_div` and `TauCeti.intervalBaseOrbit_sub_log_div`: shifting
  the time of `q` by `log x / C` scales its gluing parameters at the two ends by `x`.
* `TauCeti.intervalBaseFlow_mul_inv_sqrt_one_add_sq` and
  `TauCeti.intervalBaseFlow_inv_sqrt_one_add_sq`: the flow acts on the end forms
  `x / √(1 + x²)` and `1 / √(1 + y²)` of the trajectory by scaling `x` with `e^{C s}` and `y` with
  `e^{-C s}`.
* `TauCeti.mem_Icc_of_isIntegralCurve_intervalBasePotential`: for `C > 0`, a trajectory whose
  backward limit lies in `[-1, 1]` stays in `[-1, 1]`.
* `TauCeti.exists_eq_intervalBaseOrbit_of_isIntegralCurve` and
  `TauCeti.eq_const_of_isIntegralCurve_intervalBasePotential`: for `C > 0`, the trajectories from
  `0` to `1` are the translates of `q`, and a trajectory with equal limits at both ends is
  constant.
* `TauCeti.exists_eq_intervalBaseOrbit_of_hasDerivAt`: for `C ≠ 0`, every solution meeting
  `(0, 1)` is a translate of `q`, using the equation only inside `(0, 1)`.
* `TauCeti.index_trajectoryOperator_intervalBasePotential`,
  `TauCeti.exists_ker_trajectoryOperator_intervalBasePotential_eq_span`,
  `TauCeti.surjective_trajectoryOperator_intervalBasePotential` and
  `TauCeti.ker_trajectoryOperator_neg_intervalBasePotential_eq_bot`: the operator along a
  trajectory from `0` to `1`.
* `TauCeti.bijective_trajectoryOperator_intervalBasePotential_zero` and
  `TauCeti.bijective_trajectoryOperator_intervalBasePotential_one`: the operators at the constant
  trajectories.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps).
* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the linearized trajectory operator).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient Topology

namespace TauCeti

variable {C : ℝ}

/-! ### The potential -/

/-- The base potential `C h(t)` of a continuation, with `h(t) = (t² - 1)² / 4`. Its negative
gradient is `C t (1 - t²)`. -/
noncomputable def intervalBasePotential (C : ℝ) (t : ℝ) : ℝ :=
  C * ((t ^ 2 - 1) ^ 2 / 4)

theorem intervalBasePotential_apply (C t : ℝ) :
    intervalBasePotential C t = C * ((t ^ 2 - 1) ^ 2 / 4) := (rfl)

/-- The base potential is a polynomial, hence smooth. -/
theorem contDiff_intervalBasePotential (C : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intervalBasePotential C) := by
  unfold intervalBasePotential
  fun_prop

/-- The derivative of the base potential is `C t (t² - 1)`. -/
theorem hasDerivAt_intervalBasePotential (C t : ℝ) :
    HasDerivAt (intervalBasePotential C) (C * t * (t ^ 2 - 1)) t := by
  refine (((((hasDerivAt_pow 2 t).sub_const 1).pow 2).div_const 4).const_mul C).congr_deriv ?_
  norm_num
  ring

@[simp]
theorem deriv_intervalBasePotential (C : ℝ) :
    deriv (intervalBasePotential C) = fun t ↦ C * t * (t ^ 2 - 1) :=
  funext fun t ↦ (hasDerivAt_intervalBasePotential C t).deriv

/-- The gradient of the base potential is `C t (t² - 1)`, so its negative gradient is the field
`C t (1 - t²)`. -/
@[simp]
theorem gradient_intervalBasePotential (C t : ℝ) :
    ∇ (intervalBasePotential C) t = C * t * (t ^ 2 - 1) := by
  rw [gradient_eq_deriv', deriv_intervalBasePotential]

/-- The second derivative of the base potential is `C (3 t² - 1)`: it is `-C` at `0` and `2 C` at
`1`. -/
@[simp]
theorem iteratedDeriv_two_intervalBasePotential (C t : ℝ) :
    iteratedDeriv 2 (intervalBasePotential C) t = C * (3 * t ^ 2 - 1) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_intervalBasePotential]
  refine (((hasDerivAt_id t).const_mul C).mul ((hasDerivAt_pow 2 t).sub_const 1)).congr_deriv
    ?_ |>.deriv
  simp only [id, Nat.cast_ofNat]
  ring

/-- The Hessian operator of the base potential at `t` is multiplication by `C (3 t² - 1)`. -/
@[simp]
theorem hessianOperator_intervalBasePotential (C t : ℝ) :
    hessianOperator (intervalBasePotential C) t =
      (C * (3 * t ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ := by
  rw [hessianOperator_real, iteratedDeriv_two_intervalBasePotential]

/-! ### The critical points -/

/-- For `C ≠ 0`, `0` is a nondegenerate critical point of the base potential, with Hessian `-C`. -/
theorem isNondegenerateCriticalPoint_intervalBasePotential_zero (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (intervalBasePotential C) 0 := by
  rw [isNondegenerateCriticalPoint_real_iff (contDiff_intervalBasePotential C).contDiffAt,
    iteratedDeriv_two_intervalBasePotential, deriv_intervalBasePotential]
  simpa using hC

/-- For `C ≠ 0`, `1` is a nondegenerate critical point of the base potential, with Hessian `2 C`.
-/
theorem isNondegenerateCriticalPoint_intervalBasePotential_one (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (intervalBasePotential C) 1 := by
  rw [isNondegenerateCriticalPoint_real_iff (contDiff_intervalBasePotential C).contDiffAt,
    iteratedDeriv_two_intervalBasePotential, deriv_intervalBasePotential]
  norm_num [hC]

/-- For `C > 0` the critical point `0` of the base potential is a local maximum: its Morse index
is `1`. -/
@[simp]
theorem morseIndex_intervalBasePotential_zero (hC : 0 < C) :
    morseIndex (intervalBasePotential C) 0 = 1 :=
  morseIndex_real_of_neg
    (by rw [iteratedDeriv_two_intervalBasePotential]; linarith)

/-- For `C > 0` the critical point `1` of the base potential is a local minimum: its Morse index
is `0`. -/
@[simp]
theorem morseIndex_intervalBasePotential_one (hC : 0 < C) :
    morseIndex (intervalBasePotential C) 1 = 0 :=
  morseIndex_real_of_pos
    (by rw [iteratedDeriv_two_intervalBasePotential]; linarith)

/-- **The base potential is a Morse function**: for `C ≠ 0` its critical points are `-1`, `0` and
`1`, all nondegenerate. -/
@[simp]
theorem isNondegenerateCriticalPoint_intervalBasePotential_iff (hC : C ≠ 0) {t : ℝ} :
    IsNondegenerateCriticalPoint (intervalBasePotential C) t ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  rw [isNondegenerateCriticalPoint_real_iff (contDiff_intervalBasePotential C).contDiffAt,
    iteratedDeriv_two_intervalBasePotential, deriv_intervalBasePotential]
  beta_reduce
  have hfac : C * t * (t ^ 2 - 1) = C * (t * (t + 1) * (t - 1)) := by ring
  rw [hfac]
  simp only [mul_eq_zero, hC, false_or, add_eq_zero_iff_eq_neg, sub_eq_zero]
  refine ⟨fun h ↦ by tauto, fun h ↦ ⟨by tauto, ?_⟩⟩
  rcases h with rfl | rfl | rfl <;> norm_num [hC]

/-- For `C > 0` the critical point `-1` of the base potential is a local minimum: its Morse index
is `0`. -/
@[simp]
theorem morseIndex_intervalBasePotential_neg_one (hC : 0 < C) :
    morseIndex (intervalBasePotential C) (-1) = 0 :=
  morseIndex_real_of_pos (by rw [iteratedDeriv_two_intervalBasePotential]; norm_num; linarith)

/-! ### The flow of the base -/

/-- The flow `Φ_s(t) = t / √(t² + (1 - t²) e^{-2 C s})` of the negative gradient field
`C t (1 - t²)` of the base potential, on the invariant interval `[-1, 1]`
(`TauCeti.isIntegralCurve_intervalBaseFlow`). Only its values on `[-1, 1]` are meaningful: outside
that interval the solutions of the field are not defined for all times. -/
noncomputable def intervalBaseFlow (C s t : ℝ) : ℝ :=
  t / √(t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)))

theorem intervalBaseFlow_apply (C s t : ℝ) :
    intervalBaseFlow C s t = t / √(t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))) := (rfl)

/-- The flow depends on the rate `C` and the time `s` only through `C * s`. -/
theorem intervalBaseFlow_eq_intervalBaseFlow_one_mul (C s : ℝ) :
    intervalBaseFlow C s = intervalBaseFlow 1 (C * s) := by
  ext; simp only [intervalBaseFlow_apply, mul_one, mul_assoc]

/-- At time `0` the flow is the identity. -/
@[simp]
theorem intervalBaseFlow_zero (C t : ℝ) : intervalBaseFlow C 0 t = t := by
  simp [intervalBaseFlow]

/-- The critical point `0` is fixed by the flow. -/
@[simp]
theorem intervalBaseFlow_apply_zero (C s : ℝ) : intervalBaseFlow C s 0 = 0 := by
  simp [intervalBaseFlow]

/-- The critical point `1` is fixed by the flow. -/
@[simp]
theorem intervalBaseFlow_apply_one (C s : ℝ) : intervalBaseFlow C s 1 = 1 := by
  simp [intervalBaseFlow]

private theorem intervalBaseFlow_denom_pos (C s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    0 < t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)) := by
  have he := Real.exp_pos (-(2 * C * s))
  have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  rcases (sq_nonneg t).eq_or_lt with h | h
  · rw [← h]
    simpa using he
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) he.le]

/-- The square of the flow is `t² / (t² + (1 - t²) e^{-2 C s})`. -/
theorem intervalBaseFlow_sq (C s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    intervalBaseFlow C s t ^ 2 = t ^ 2 / (t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))) := by
  rw [intervalBaseFlow, div_pow, Real.sq_sqrt (intervalBaseFlow_denom_pos C s ht).le]

/-- The flow preserves `[-1, 1]`. -/
theorem intervalBaseFlow_mem_Icc (C s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    intervalBaseFlow C s t ∈ Icc (-1) 1 := by
  have hD := intervalBaseFlow_denom_pos C s ht
  have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hsq : intervalBaseFlow C s t ^ 2 ≤ 1 := by
    rw [intervalBaseFlow_sq C s ht, div_le_one hD]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.exp_pos (-(2 * C * s))).le]
  exact abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 hsq)

/-- The flow preserves `[0, 1]`. -/
theorem intervalBaseFlow_mem_Icc_zero_one (C s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    intervalBaseFlow C s t ∈ Icc 0 1 :=
  ⟨div_nonneg ht.1 (Real.sqrt_nonneg _),
    (intervalBaseFlow_mem_Icc C s ⟨by linarith [ht.1], ht.2⟩).2⟩

/-- The flow preserves `(0, 1)`. -/
theorem intervalBaseFlow_mem_Ioo_zero_one (C s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    intervalBaseFlow C s t ∈ Ioo 0 1 := by
  have ht' : t ∈ Icc (-1) 1 := ⟨by linarith [ht.1], ht.2.le⟩
  have hD := intervalBaseFlow_denom_pos C s ht'
  have hpos : 0 < intervalBaseFlow C s t := div_pos ht.1 (Real.sqrt_pos.2 hD)
  have hsq : intervalBaseFlow C s t ^ 2 < 1 := by
    rw [intervalBaseFlow_sq C s ht', div_lt_one hD]
    nlinarith [mul_pos (by nlinarith [ht.1, ht.2] : 0 < 1 - t ^ 2) (Real.exp_pos (-(2 * C * s)))]
  exact ⟨hpos, by nlinarith⟩

/-- **The flow property.** -/
theorem intervalBaseFlow_add (C s r : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    intervalBaseFlow C (s + r) t = intervalBaseFlow C s (intervalBaseFlow C r t) := by
  have hr := intervalBaseFlow_denom_pos C r ht
  have key : intervalBaseFlow C r t ^ 2 + (1 - intervalBaseFlow C r t ^ 2) *
      Real.exp (-(2 * C * s)) = (t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * (s + r)))) /
        (t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * r))) := by
    rw [intervalBaseFlow_sq C r ht, show -(2 * C * (s + r)) = -(2 * C * s) + -(2 * C * r) by ring,
      Real.exp_add]
    field_simp
    ring
  have hr' : √(t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * r))) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [intervalBaseFlow_apply C s, key, Real.sqrt_div' _ hr.le, intervalBaseFlow_apply C r,
    intervalBaseFlow_apply]
  field_simp

/-- The flow solves `Φ' = C Φ (1 - Φ²)`. -/
theorem hasDerivAt_intervalBaseFlow (C s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    HasDerivAt (fun s ↦ intervalBaseFlow C s t)
      (C * intervalBaseFlow C s t * (1 - intervalBaseFlow C s t ^ 2)) s := by
  have hD := intervalBaseFlow_denom_pos C s ht
  have hsq : 0 < √(t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))) := Real.sqrt_pos.2 hD
  have hexp : HasDerivAt (fun s ↦ t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)))
      ((1 - t ^ 2) * (Real.exp (-(2 * C * s)) * -(2 * C))) s := by
    have := (((hasDerivAt_id s).const_mul (2 * C)).neg.exp.const_mul (1 - t ^ 2)).const_add (t ^ 2)
    simpa using this
  refine ((hasDerivAt_const s t).div (hexp.sqrt hD.ne') hsq.ne').congr_deriv ?_
  rw [intervalBaseFlow_sq C s ht, intervalBaseFlow]
  field_simp
  rw [Real.sq_sqrt hD.le]
  ring

/-- The flow lines are negative gradient trajectories of the base potential. -/
theorem isIntegralCurve_intervalBaseFlow (C : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    IsIntegralCurve (fun s ↦ intervalBaseFlow C s t)
      (fun _ t ↦ -∇ (intervalBasePotential C) t) := by
  intro s
  refine (hasDerivAt_intervalBaseFlow C s ht).congr_deriv ?_
  dsimp only
  rw [gradient_intervalBasePotential]
  ring

/-- The flow is odd. -/
theorem intervalBaseFlow_neg (C s t : ℝ) : intervalBaseFlow C s (-t) = -intervalBaseFlow C s t := by
  rw [intervalBaseFlow, intervalBaseFlow, neg_sq, neg_div]

/-- The critical point `-1` is fixed by the flow. -/
@[simp]
theorem intervalBaseFlow_apply_neg_one (C s : ℝ) : intervalBaseFlow C s (-1) = -1 := by
  rw [intervalBaseFlow_neg, intervalBaseFlow_apply_one]

/-- The flow commutes with multiplication by a sign `a` in `{-1, 0, 1}`. -/
theorem intervalBaseFlow_mul (C s : ℝ) {a : ℝ} (ha : a = -1 ∨ a = 0 ∨ a = 1) (t : ℝ) :
    intervalBaseFlow C s (a * t) = a * intervalBaseFlow C s t := by
  rcases ha with rfl | rfl | rfl <;> simp [intervalBaseFlow_neg]

/-- The negative gradient field of the base potential is `2 |C|`-Lipschitz on `[-1, 1]`: the
difference quotient of `C t (1 - t²)` is `C (1 - (a² + a b + b²))`. -/
theorem lipschitzOnWith_neg_gradient_intervalBasePotential (C : ℝ) :
    LipschitzOnWith (2 * ‖C‖₊) (fun t ↦ -∇ (intervalBasePotential C) t) (Icc (-1) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [mem_Icc] at ha hb
  have h : |1 - (a ^ 2 + a * b + b ^ 2)| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  simp only [gradient_intervalBasePotential, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mul,
    NNReal.coe_ofNat, coe_nnNorm]
  have hdiff : -(C * a * (a ^ 2 - 1)) - -(C * b * (b ^ 2 - 1)) =
      C * (a - b) * (1 - (a ^ 2 + a * b + b ^ 2)) := by ring
  rw [hdiff, abs_mul, abs_mul]
  nlinarith [mul_nonneg (abs_nonneg C) (abs_nonneg (a - b))]

/-- **Uniqueness of captured trajectories**: a negative gradient trajectory of the base potential
which stays in `[-1, 1]` is the flow line through its initial point. -/
theorem eq_intervalBaseFlow_of_isIntegralCurve {γ : ℝ → ℝ}
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hmem : ∀ s, γ s ∈ Icc (-1) 1) : γ = fun s ↦ intervalBaseFlow C s (γ 0) :=
  ODE_solution_unique_univ (v := fun _ t ↦ -∇ (intervalBasePotential C) t)
    (s := fun _ ↦ Icc (-1) 1) (fun _ ↦ lipschitzOnWith_neg_gradient_intervalBasePotential C)
    (fun s ↦ ⟨hγ s, hmem s⟩)
    (fun s ↦ ⟨isIntegralCurve_intervalBaseFlow C (hmem 0) s, intervalBaseFlow_mem_Icc C s (hmem 0)⟩)
    (t₀ := 0) (by simp)

/-- For `C > 0`, the flow line through a point of `(0, 1]` tends to the minimum `1` at `+∞`. -/
theorem tendsto_intervalBaseFlow_atTop (hC : 0 < C) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    Tendsto (fun s ↦ intervalBaseFlow C s t) atTop (𝓝 1) := by
  have hexp : Tendsto (fun s ↦ Real.exp (-(2 * C * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity)))
  have hD : Tendsto (fun s ↦ √(t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)))) atTop
      (𝓝 √(t ^ 2 + (1 - t ^ 2) * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)).sqrt
  rw [mul_zero, add_zero, Real.sqrt_sq ht.1.le] at hD
  have h := (tendsto_const_nhds (x := t)).div hD ht.1.ne'
  rw [div_self ht.1.ne'] at h
  exact h.congr fun s ↦ by simp [intervalBaseFlow_apply]

/-- For `C > 0`, the flow line through a point of `(-1, 1)` tends to the maximum `0` at `-∞`. -/
theorem tendsto_intervalBaseFlow_atBot (hC : 0 < C) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    Tendsto (fun s ↦ intervalBaseFlow C s t) atBot (𝓝 0) := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hexp : Tendsto (fun s ↦ Real.exp (-(2 * C * s))) atBot atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot (by positivity)))
  have hD : Tendsto (fun s ↦ t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (hexp.const_mul_atTop h1)
  simp only [intervalBaseFlow_apply]
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hD)

/-- **Forward limit**: for `C > 0`, as `s → ∞` the flow from `t` tends to the sign of `t`, the
minimum `±1` on its side of `0`, or `0` if `t = 0`. The closed formula has this limit for every
`t`, although it is a trajectory only for `t ∈ [-1, 1]`. -/
theorem tendsto_intervalBaseFlow_atTop_sign (hC : 0 < C) (t : ℝ) :
    Tendsto (fun s ↦ intervalBaseFlow C s t) atTop (𝓝 (SignType.sign t)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  simp only [intervalBaseFlow_apply]
  have hexp : Tendsto (fun s ↦ Real.exp (-(2 * C * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity)))
  have hD := ((tendsto_const_nhds (x := t ^ 2)).add (hexp.const_mul (1 - t ^ 2))).sqrt
  rw [mul_zero, add_zero, Real.sqrt_sq_eq_abs] at hD
  have h := (tendsto_const_nhds (x := t)).div hD (abs_pos.2 ht0).ne'
  have hsign : (SignType.sign t : ℝ) = t / |t| := by
    rw [eq_div_iff (abs_pos.2 ht0).ne', sign_mul_abs]
  rwa [hsign]

/-- **Backward limit**: for `C > 0`, the backward limit of the flow from `t ∈ [-1, 1]` is `0` if
`t ∈ (-1, 1)`, and `t` itself if `t = ±1`, where the flow is stationary. -/
theorem tendsto_intervalBaseFlow_atBot_ite (hC : 0 < C) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    Tendsto (fun s ↦ intervalBaseFlow C s t) atBot (𝓝 (if t ∈ Ioo (-1) 1 then 0 else t)) := by
  split_ifs with ht'
  · exact tendsto_intervalBaseFlow_atBot hC ht'
  · have h : t ∈ Icc (-1) 1 \ Ioo (-1) 1 := ⟨ht, ht'⟩
    rw [Icc_sdiff_Ioo_same (by norm_num)] at h
    rcases h with rfl | rfl <;> simp

/-! ### A trajectory from `0` to `1` and the time coordinate -/

/-- The trajectory `q(s) = 1 / √(1 + e^{-2 C s})` of the negative gradient field `C t (1 - t²)` of
the base potential. For `C > 0` it runs from `0` at `-∞` to `1` at `+∞`. -/
noncomputable def intervalBaseOrbit (C s : ℝ) : ℝ :=
  (√(1 + Real.exp (-(2 * C * s))))⁻¹

theorem intervalBaseOrbit_apply (C s : ℝ) :
    intervalBaseOrbit C s = (√(1 + Real.exp (-(2 * C * s))))⁻¹ := (rfl)

/-- The square of the trajectory `q` is `1 / (1 + e^{-2 C s})`. -/
theorem intervalBaseOrbit_sq (C s : ℝ) :
    intervalBaseOrbit C s ^ 2 = (1 + Real.exp (-(2 * C * s)))⁻¹ := by
  rw [intervalBaseOrbit, inv_pow, Real.sq_sqrt (by positivity)]

/-- The square of the trajectory `q` is the sigmoid `σ (2 C s)`: at `C = 1` it leaves `0` at
rate `1`, and the time coordinate is half the logit of `q²`. -/
theorem intervalBaseOrbit_sq_eq_sigmoid (C s : ℝ) :
    intervalBaseOrbit C s ^ 2 = Real.sigmoid (2 * C * s) := by
  rw [intervalBaseOrbit_sq, Real.sigmoid_def]

/-- One minus the square of the trajectory `q` is the sigmoid `σ (-2 C s)`: at `C = 1` it
approaches `1` at rate `2`. -/
theorem one_sub_intervalBaseOrbit_sq (C s : ℝ) :
    1 - intervalBaseOrbit C s ^ 2 = Real.sigmoid (-(2 * C * s)) := by
  rw [intervalBaseOrbit_sq_eq_sigmoid, Real.sigmoid_neg]

/-- **The end chart of `q` at its source.** In the gluing parameter `ε = e^{C s}`, which tends to
`0` as `s → -∞` for `C > 0`, the trajectory is `q(s) = ε / √(1 + ε²)`. This theorem is only that
identity; it shows (without formalizing it) that `q` is a smooth function of `ε` vanishing to first
order at `ε = 0`, so that `q` leaves `0` at rate `C`. -/
theorem intervalBaseOrbit_eq_exp_mul_inv_sqrt (C s : ℝ) :
    intervalBaseOrbit C s = Real.exp (C * s) * (√(1 + Real.exp (C * s) ^ 2))⁻¹ := by
  have he := Real.exp_pos (C * s)
  have h : 1 + Real.exp (-(2 * C * s)) = (1 + Real.exp (C * s) ^ 2) / Real.exp (C * s) ^ 2 := by
    rw [show -(2 * C * s) = -(C * s) + -(C * s) by ring, Real.exp_add, Real.exp_neg]
    field_simp
    ring
  rw [intervalBaseOrbit_apply, h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq he.le]
  field_simp

/-- **Arrival at its sink through `ε²`.** In the gluing parameter `ε = e^{-C s}` of the sink, the
trajectory is `q(s) = 1 / √(1 + ε²)`: it depends on `ε` only through `ε²`, so that `q` approaches
`1` at rate `2 C`. -/
theorem intervalBaseOrbit_eq_inv_sqrt_one_add_exp_sq (C s : ℝ) :
    intervalBaseOrbit C s = (√(1 + Real.exp (-(C * s)) ^ 2))⁻¹ := by
  rw [intervalBaseOrbit_apply, ← Real.exp_natCast_mul]
  congr 4
  push_cast
  ring

/-- **The departing chart under a time shift.** Shifting the time of `q` by `+log x / C`
multiplies its departing gluing parameter `ε = e^{C t}`
(`TauCeti.intervalBaseOrbit_eq_exp_mul_inv_sqrt`) by `x > 0`. -/
theorem intervalBaseOrbit_add_log_div {C x : ℝ} (hC : C ≠ 0) (hx : 0 < x) (t : ℝ) :
    intervalBaseOrbit C (t + Real.log x / C) =
      Real.exp (C * t) * x * (√(1 + (Real.exp (C * t) * x) ^ 2))⁻¹ := by
  rw [intervalBaseOrbit_eq_exp_mul_inv_sqrt, mul_add, mul_div_cancel₀ _ hC, Real.exp_add,
    Real.exp_log hx]

/-- **The arriving chart under a time shift.** Shifting the time of `q` by `-log y / C`
multiplies its arriving gluing parameter `ε = e^{-C t}`
(`TauCeti.intervalBaseOrbit_eq_inv_sqrt_one_add_exp_sq`) by `y > 0`. -/
theorem intervalBaseOrbit_sub_log_div {C y : ℝ} (hC : C ≠ 0) (hy : 0 < y) (t : ℝ) :
    intervalBaseOrbit C (t - Real.log y / C) = (√(1 + (Real.exp (-(C * t)) * y) ^ 2))⁻¹ := by
  rw [intervalBaseOrbit_eq_inv_sqrt_one_add_exp_sq, mul_sub, mul_div_cancel₀ _ hC, neg_sub',
    sub_neg_eq_add, Real.exp_add, Real.exp_log hy]

private theorem inv_sqrt_two_mem_Ioo : (√2)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two⟩

private theorem inv_sqrt_two_mem_Icc : (√2)⁻¹ ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [inv_sqrt_two_mem_Ioo.1], inv_sqrt_two_mem_Ioo.2.le⟩

/-- The trajectory `q` is the flow line through `q(0) = 1 / √2`. -/
theorem intervalBaseOrbit_eq_intervalBaseFlow (C s : ℝ) :
    intervalBaseOrbit C s = intervalBaseFlow C s (√2)⁻¹ := by
  have h2 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  rw [intervalBaseOrbit_apply, intervalBaseFlow_apply, h2,
    show 1 / 2 + (1 - 1 / 2) * Real.exp (-(2 * C * s)) = (1 + Real.exp (-(2 * C * s))) / 2 by ring,
    Real.sqrt_div' _ zero_le_two]
  field_simp

/-- The flow moves the trajectory `q` along itself: `Φ_s(q(r)) = q(s + r)`. -/
@[simp]
theorem intervalBaseFlow_intervalBaseOrbit (C s r : ℝ) :
    intervalBaseFlow C s (intervalBaseOrbit C r) = intervalBaseOrbit C (s + r) := by
  rw [intervalBaseOrbit_eq_intervalBaseFlow, intervalBaseOrbit_eq_intervalBaseFlow,
    intervalBaseFlow_add C s r inv_sqrt_two_mem_Icc]

/-- The flow of the base for time `s` acts on the departing form `x / √(1 + x²)` of the
trajectory (`TauCeti.intervalBaseOrbit_eq_exp_mul_inv_sqrt`) by `x ↦ e^{C s} x`, for every real
`x`. -/
theorem intervalBaseFlow_mul_inv_sqrt_one_add_sq (C s x : ℝ) :
    intervalBaseFlow C s (x * (√(1 + x ^ 2))⁻¹) =
      Real.exp (C * s) * x * (√(1 + (Real.exp (C * s) * x) ^ 2))⁻¹ := by
  rw [intervalBaseFlow_eq_intervalBaseFlow_one_mul]
  generalize C * s = s
  have key : ∀ x : ℝ, 0 < x → intervalBaseFlow 1 s (x * (√(1 + x ^ 2))⁻¹) =
      Real.exp s * x * (√(1 + (Real.exp s * x) ^ 2))⁻¹ := fun x hx ↦ by
    have h := intervalBaseOrbit_add_log_div one_ne_zero hx
    simp only [div_one, one_mul] at h
    have h0 := h 0
    rw [Real.exp_zero, one_mul, zero_add] at h0
    rw [← h0, intervalBaseFlow_intervalBaseOrbit, h]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simpa only [neg_sq, mul_neg, neg_mul, intervalBaseFlow_neg, neg_inj] using
      key (-x) (by linarith)
  · simp
  · exact key x hx

/-- The flow of the base for time `s` acts on the arriving form `1 / √(1 + y²)` of the trajectory
(`TauCeti.intervalBaseOrbit_eq_inv_sqrt_one_add_exp_sq`) by `y ↦ e^{-C s} y`, for every real `y`. -/
theorem intervalBaseFlow_inv_sqrt_one_add_sq (C s y : ℝ) :
    intervalBaseFlow C s (√(1 + y ^ 2))⁻¹ = (√(1 + (Real.exp (-(C * s)) * y) ^ 2))⁻¹ := by
  rw [intervalBaseFlow_eq_intervalBaseFlow_one_mul]
  generalize C * s = s
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have key (t : ℝ) :
      intervalBaseOrbit 1 (t - Real.log |y|) = (√(1 + (Real.exp (-t) * y) ^ 2))⁻¹ := by
    rw [← div_one (Real.log |y|), intervalBaseOrbit_sub_log_div one_ne_zero (abs_pos.2 hy),
      one_mul, mul_pow, sq_abs, ← mul_pow]
  have h0 := key 0
  rw [neg_zero, Real.exp_zero, one_mul, zero_sub] at h0
  rw [← h0, intervalBaseFlow_intervalBaseOrbit, ← sub_eq_add_neg, key]

/-- The trajectory `q` takes values in `(0, 1)`. -/
theorem intervalBaseOrbit_mem_Ioo (C s : ℝ) : intervalBaseOrbit C s ∈ Ioo 0 1 := by
  rw [intervalBaseOrbit_eq_intervalBaseFlow]
  exact intervalBaseFlow_mem_Ioo_zero_one C s inv_sqrt_two_mem_Ioo

/-- The trajectory `q` solves `q' = C q (1 - q²)`. -/
theorem hasDerivAt_intervalBaseOrbit (C s : ℝ) :
    HasDerivAt (intervalBaseOrbit C)
      (C * intervalBaseOrbit C s * (1 - intervalBaseOrbit C s ^ 2)) s := by
  rw [funext (intervalBaseOrbit_eq_intervalBaseFlow C)]
  exact hasDerivAt_intervalBaseFlow C s inv_sqrt_two_mem_Icc

/-- For `C > 0`, the trajectory `q` is strictly increasing. -/
theorem strictMono_intervalBaseOrbit (hC : 0 < C) : StrictMono (intervalBaseOrbit C) :=
  strictMono_of_deriv_pos fun s ↦ by
    have ho := intervalBaseOrbit_mem_Ioo C s
    rw [(hasDerivAt_intervalBaseOrbit C s).deriv]
    exact mul_pos (mul_pos hC ho.1) (by nlinarith [ho.1, ho.2])

theorem tendsto_intervalBaseOrbit_atBot (hC : 0 < C) :
    Tendsto (intervalBaseOrbit C) atBot (𝓝 0) := by
  rw [funext (intervalBaseOrbit_eq_intervalBaseFlow C)]
  exact tendsto_intervalBaseFlow_atBot hC (Ioo_subset_Ioo_left (by norm_num) inv_sqrt_two_mem_Ioo)

theorem tendsto_intervalBaseOrbit_atTop (hC : 0 < C) :
    Tendsto (intervalBaseOrbit C) atTop (𝓝 1) := by
  rw [funext (intervalBaseOrbit_eq_intervalBaseFlow C)]
  exact tendsto_intervalBaseFlow_atTop hC (Ioo_subset_Ioc_self inv_sqrt_two_mem_Ioo)

/-- For `C > 0`, the trajectory `q` tends to `0` from above at `-∞`. -/
theorem tendsto_intervalBaseOrbit_atBot_nhdsGT (hC : 0 < C) :
    Tendsto (intervalBaseOrbit C) atBot (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨tendsto_intervalBaseOrbit_atBot hC, .of_forall fun s ↦ (intervalBaseOrbit_mem_Ioo C s).1⟩

/-- For `C > 0`, the trajectory `q` tends to `1` from below at `+∞`. -/
theorem tendsto_intervalBaseOrbit_atTop_nhdsLT (hC : 0 < C) :
    Tendsto (intervalBaseOrbit C) atTop (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.2
    ⟨tendsto_intervalBaseOrbit_atTop hC, .of_forall fun s ↦ (intervalBaseOrbit_mem_Ioo C s).2⟩

/-- The trajectory `q` is a negative gradient trajectory of the base potential. -/
theorem isIntegralCurve_intervalBaseOrbit (C : ℝ) :
    IsIntegralCurve (intervalBaseOrbit C) (fun _ t ↦ -∇ (intervalBasePotential C) t) := by
  rw [funext (intervalBaseOrbit_eq_intervalBaseFlow C)]
  exact isIntegralCurve_intervalBaseFlow C inv_sqrt_two_mem_Icc

/-- The time coordinate `U(t) = log t - (1 / 2) log (1 - t²)` of the base flow on `(0, 1)`. Along
every solution of `t' = C t (1 - t²)` in `(0, 1)` it advances at rate `C`
(`HasDerivAt.intervalBaseTimeCoordinate_comp`). -/
noncomputable def intervalBaseTimeCoordinate (t : ℝ) : ℝ :=
  Real.log t - Real.log (1 - t ^ 2) / 2

theorem intervalBaseTimeCoordinate_apply (t : ℝ) :
    intervalBaseTimeCoordinate t = Real.log t - Real.log (1 - t ^ 2) / 2 := (rfl)

/-- The time coordinate is even: `U(-t) = U(t)`. -/
@[simp]
theorem intervalBaseTimeCoordinate_neg (t : ℝ) :
    intervalBaseTimeCoordinate (-t) = intervalBaseTimeCoordinate t := by
  rw [intervalBaseTimeCoordinate, intervalBaseTimeCoordinate, Real.log_neg_eq_log, neg_sq]

/-- The factor `t (1 - t²)` of the vector field `C t (1 - t²)` is positive on `(0, 1)`. -/
theorem mul_one_sub_sq_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < t * (1 - t ^ 2) :=
  mul_pos ht.1 (by nlinarith [ht.1, ht.2])

/-- On `(0, 1)` the exponential of the time coordinate is `t / √(1 - t²)`. -/
theorem exp_intervalBaseTimeCoordinate {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Real.exp (intervalBaseTimeCoordinate t) = t / √(1 - t ^ 2) := by
  have h1 : 0 < 1 - t ^ 2 := sub_pos.2 (pow_lt_one₀ ht.1.le ht.2 two_ne_zero)
  rw [intervalBaseTimeCoordinate, Real.exp_sub, Real.exp_log ht.1, Real.exp_half, Real.exp_log h1]

/-- On `(0, 1)` the derivative of the time coordinate is `1 / (t (1 - t²))`. -/
theorem hasDerivAt_intervalBaseTimeCoordinate {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt intervalBaseTimeCoordinate (t * (1 - t ^ 2))⁻¹ t := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ((Real.hasDerivAt_log ht.1.ne').sub
    ((((hasDerivAt_pow 2 t).const_sub 1).log h1.ne').div_const 2)).congr_deriv ?_
  field_simp [ht.1.ne', h1.ne']
  ring

/-- The time coordinate is continuous on `(0, 1)`. -/
theorem continuousOn_intervalBaseTimeCoordinate :
    ContinuousOn intervalBaseTimeCoordinate (Ioo 0 1) := fun _ ht ↦
  (hasDerivAt_intervalBaseTimeCoordinate ht).continuousAt.continuousWithinAt

/-- **The time coordinate advances at rate `C`.** Along a solution of `x' = C x (1 - x²)` taking
values in `(0, 1)`, the derivative of `U ∘ x` is `C`. -/
theorem _root_.HasDerivAt.intervalBaseTimeCoordinate_comp {x : ℝ → ℝ} {s : ℝ}
    (hx : HasDerivAt x (C * x s * (1 - x s ^ 2)) s) (hxs : x s ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ intervalBaseTimeCoordinate (x s)) C s := by
  have h1 : 0 < 1 - x s ^ 2 := by nlinarith [hxs.1, hxs.2]
  refine ((hasDerivAt_intervalBaseTimeCoordinate hxs).comp s hx).congr_deriv ?_
  field_simp [hxs.1.ne', h1.ne']

/-- On `(0, 1)` the derivative of the time coordinate is `1 / (t (1 - t²))`. -/
theorem deriv_intervalBaseTimeCoordinate {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv intervalBaseTimeCoordinate t = (t * (1 - t ^ 2))⁻¹ :=
  (hasDerivAt_intervalBaseTimeCoordinate ht).deriv

/-- **The linearized flow carries the derivative of the time coordinate along.** Let `x` be a
solution of `x' = C x (1 - x²)` with values in `(0, 1)`, and `w` a solution of the linearized
equation `w' + C (3 x² - 1) w = 0` along it. Then `U'(x) w = w / (x (1 - x²))`
(`TauCeti.deriv_intervalBaseTimeCoordinate`) does not depend on the time. Since the time
coordinate `U` advances at the same rate `C` along every solution, this is the linearization of
`U ∘ Φ_s = U + C s`. -/
theorem mul_one_sub_sq_inv_mul_eq_of_hasDerivAt {x w : ℝ → ℝ}
    (hx : ∀ s, HasDerivAt x (C * x s * (1 - x s ^ 2)) s) (hxI : ∀ s, x s ∈ Ioo 0 1)
    (hw : ∀ s, HasDerivAt w (-(C * (3 * x s ^ 2 - 1) * w s)) s) (s r : ℝ) :
    (x s * (1 - x s ^ 2))⁻¹ * w s = (x r * (1 - x r ^ 2))⁻¹ * w r := by
  -- The product `w / (x (1 - x²))` has derivative zero: `x (1 - x²)` solves the same linearized
  -- equation as `w`, since it is `x' / C`.
  have hg (s : ℝ) : HasDerivAt (fun s ↦ (x s * (1 - x s ^ 2))⁻¹ * w s) 0 s := by
    have hp : x s * (1 - x s ^ 2) ≠ 0 := (mul_one_sub_sq_pos_of_mem_Ioo (hxI s)).ne'
    have hdp : HasDerivAt (fun s ↦ x s * (1 - x s ^ 2))
        (C * x s * (1 - x s ^ 2) * (1 - 3 * x s ^ 2)) s :=
      ((hx s).mul (((hx s).pow 2).const_sub 1)).congr_deriv (by norm_num; ring)
    refine ((hdp.inv hp).mul (hw s)).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) s r

/-- **The time coordinate advances at rate `C` along the flow.** -/
@[simp]
theorem intervalBaseTimeCoordinate_intervalBaseFlow (C s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    intervalBaseTimeCoordinate (intervalBaseFlow C s t) = intervalBaseTimeCoordinate t + C * s := by
  have ht' : t ∈ Icc (-1) 1 := ⟨by linarith [ht.1], ht.2.le⟩
  have hD := intervalBaseFlow_denom_pos C s ht'
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsub : 1 - intervalBaseFlow C s t ^ 2 =
      (1 - t ^ 2) * Real.exp (-(2 * C * s)) / (t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))) := by
    rw [intervalBaseFlow_sq C s ht']
    field_simp
    ring
  rw [intervalBaseTimeCoordinate, hsub, intervalBaseFlow, intervalBaseTimeCoordinate,
    Real.log_div ht.1.ne' (Real.sqrt_pos.2 hD).ne', Real.log_sqrt hD.le,
    Real.log_div (mul_pos h1 (Real.exp_pos _)).ne' hD.ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

private theorem intervalBaseTimeCoordinate_inv_sqrt_two :
    intervalBaseTimeCoordinate (√2)⁻¹ = 0 := by
  rw [intervalBaseTimeCoordinate, inv_pow, Real.sq_sqrt zero_le_two,
    show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv, Real.log_inv, Real.log_sqrt zero_le_two]
  ring

/-- Along the trajectory `q` the time coordinate is exactly `C s`. -/
@[simp]
theorem intervalBaseTimeCoordinate_intervalBaseOrbit (C s : ℝ) :
    intervalBaseTimeCoordinate (intervalBaseOrbit C s) = C * s := by
  rw [intervalBaseOrbit_eq_intervalBaseFlow,
    intervalBaseTimeCoordinate_intervalBaseFlow C s inv_sqrt_two_mem_Ioo,
    intervalBaseTimeCoordinate_inv_sqrt_two, zero_add]

/-- Along a signed copy `c q` of the trajectory, `c = ±1`, the time coordinate of the absolute value
is `C s`. -/
theorem intervalBaseTimeCoordinate_abs_mul_intervalBaseOrbit {c : ℝ} (hc : c = -1 ∨ c = 1)
    (C s : ℝ) : intervalBaseTimeCoordinate |c * intervalBaseOrbit C s| = C * s := by
  rw [abs_mul, (abs_eq zero_le_one).2 hc.symm, one_mul,
    abs_of_pos (intervalBaseOrbit_mem_Ioo C s).1, intervalBaseTimeCoordinate_intervalBaseOrbit]

/-- For `C ≠ 0` the trajectory `q` is injective: its time coordinate `C s` recovers the time. -/
theorem intervalBaseOrbit_injective (hC : C ≠ 0) : Function.Injective (intervalBaseOrbit C) :=
  fun s t h ↦ mul_left_cancel₀ hC (by
    rw [← intervalBaseTimeCoordinate_intervalBaseOrbit, h,
      intervalBaseTimeCoordinate_intervalBaseOrbit])

/-- The trajectory `q(s) = 1 / √(1 + e^{-2 C s})` is smooth. -/
theorem contDiff_intervalBaseOrbit (C : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intervalBaseOrbit C) := by
  have h : ContDiff ℝ n fun s : ℝ ↦ 1 + Real.exp (-(2 * C * s)) := by fun_prop
  exact (h.sqrt fun s ↦ by positivity).inv fun s ↦ by positivity

/-- The trajectory `q` is continuous. -/
theorem continuous_intervalBaseOrbit (C : ℝ) : Continuous (intervalBaseOrbit C) :=
  (contDiff_intervalBaseOrbit C (n := 0)).continuous

/-- The time coordinate is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_intervalBaseTimeCoordinate :
    StrictMonoOn intervalBaseTimeCoordinate (Ioo 0 1) := by
  intro x hx y hy hxy
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hlog := Real.log_lt_log hx.1 hxy
  have hlog' := Real.log_lt_log h1 (by nlinarith [hx.1] : 1 - y ^ 2 < 1 - x ^ 2)
  rw [intervalBaseTimeCoordinate, intervalBaseTimeCoordinate]
  linarith

/-- The trajectory `q` at unit rate inverts the time coordinate on `(0, 1)`. -/
@[simp]
theorem intervalBaseOrbit_one_intervalBaseTimeCoordinate {t : ℝ} (ht : t ∈ Ioo 0 1) :
    intervalBaseOrbit 1 (intervalBaseTimeCoordinate t) = t :=
  strictMonoOn_intervalBaseTimeCoordinate.injOn (intervalBaseOrbit_mem_Ioo _ _) ht
    (by rw [intervalBaseTimeCoordinate_intervalBaseOrbit, one_mul])

/-- **The time coordinate identifies `(0, 1)` with `ℝ`.** -/
theorem bijOn_intervalBaseTimeCoordinate : BijOn intervalBaseTimeCoordinate (Ioo 0 1) univ :=
  ⟨mapsTo_univ _ _, strictMonoOn_intervalBaseTimeCoordinate.injOn, fun y _ ↦
    ⟨intervalBaseOrbit 1 y, intervalBaseOrbit_mem_Ioo 1 y, by
      rw [intervalBaseTimeCoordinate_intervalBaseOrbit, one_mul]⟩⟩

/-- Points of `(0, 1)` whose time coordinate tends to `-∞` tend to `0`. -/
theorem tendsto_nhds_zero_of_tendsto_intervalBaseTimeCoordinate_atBot {α : Type*} {l : Filter α}
    {x : α → ℝ} (hx : ∀ᶠ i in l, x i ∈ Ioo 0 1)
    (h : Tendsto (fun i ↦ intervalBaseTimeCoordinate (x i)) l atBot) : Tendsto x l (𝓝 0) :=
  ((tendsto_intervalBaseOrbit_atBot one_pos).comp h).congr' <| hx.mono fun _ hi ↦
    intervalBaseOrbit_one_intervalBaseTimeCoordinate hi

/-- Points of `(0, 1)` whose time coordinate tends to `+∞` tend to `1`. -/
theorem tendsto_nhds_one_of_tendsto_intervalBaseTimeCoordinate_atTop {α : Type*} {l : Filter α}
    {x : α → ℝ} (hx : ∀ᶠ i in l, x i ∈ Ioo 0 1)
    (h : Tendsto (fun i ↦ intervalBaseTimeCoordinate (x i)) l atTop) : Tendsto x l (𝓝 1) :=
  ((tendsto_intervalBaseOrbit_atTop one_pos).comp h).congr' <| hx.mono fun _ hi ↦
    intervalBaseOrbit_one_intervalBaseTimeCoordinate hi

/-- The time coordinate tends to `-∞` at `0`. -/
theorem tendsto_intervalBaseTimeCoordinate_nhdsGT_zero :
    Tendsto intervalBaseTimeCoordinate (𝓝[>] 0) atBot := by
  have h : Tendsto (fun t : ℝ ↦ Real.log (1 - t ^ 2) / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by fun_prop
    simpa using (((Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ^ 2 ≠ 0)).tendsto.comp
      (hc.tendsto 0)).div_const 2).mono_left nhdsWithin_le_nhds
  refine (Real.tendsto_log_nhdsGT_zero.atBot_add h.neg).congr fun t ↦ ?_
  rw [intervalBaseTimeCoordinate_apply]; ring

/-- The time coordinate tends to `+∞` at `1`. -/
theorem tendsto_intervalBaseTimeCoordinate_nhdsLT_one :
    Tendsto intervalBaseTimeCoordinate (𝓝[<] 1) atTop := by
  have h₁ : Tendsto (fun t : ℝ ↦ 1 - t ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ 1 - t ^ 2) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact sub_pos.2 (by nlinarith [ht.1, ht.2])
  have h₂ : Tendsto (fun t : ℝ ↦ -(Real.log (1 - t ^ 2) / 2)) (𝓝[<] 1) atTop :=
    tendsto_neg_atBot_atTop.comp ((Real.tendsto_log_nhdsGT_zero.comp h₁).atBot_div_const two_pos)
  have h₃ : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  refine (h₃.add_atTop h₂).congr fun t ↦ ?_
  rw [intervalBaseTimeCoordinate_apply]; ring

/-! ### The unit-rate trajectory in the gluing parameter -/

section Gluing

open Real

/-- The unit-rate trajectory `q = TauCeti.intervalBaseOrbit 1` near its source `0`, read in the
gluing parameter `ρ = e^{s - a}`: `q (a + log ρ) = ρ / √(ρ² + e^{-2a})` for `ρ > 0`
(`TauCeti.intervalBaseOrbit_one_add_log`). The right side is defined and smooth for every real
`ρ`, and vanishes at `ρ = 0`, the critical point `0`, to first order. -/
noncomputable def intervalBaseSourceGluing (a ρ : ℝ) : ℝ := ρ / √(ρ ^ 2 + exp (-(2 * a)))

theorem intervalBaseSourceGluing_apply (a ρ : ℝ) :
    intervalBaseSourceGluing a ρ = ρ / √(ρ ^ 2 + exp (-(2 * a))) := (rfl)

/-- The unit-rate trajectory `q = TauCeti.intervalBaseOrbit 1` near its target `1`, read in the
gluing parameter `ρ = e^{a - s}`: `q (a - log ρ) = 1 / √(1 + e^{-2a} ρ²)` for `ρ > 0`
(`TauCeti.intervalBaseOrbit_one_sub_log`). The right side is defined and smooth for every real
`ρ`, and equals the critical point `1` at `ρ = 0`, which it approaches to second order. -/
noncomputable def intervalBaseTargetGluing (a ρ : ℝ) : ℝ := (√(1 + exp (-(2 * a)) * ρ ^ 2))⁻¹

theorem intervalBaseTargetGluing_apply (a ρ : ℝ) :
    intervalBaseTargetGluing a ρ = (√(1 + exp (-(2 * a)) * ρ ^ 2))⁻¹ := (rfl)

/-- **The source end in the gluing parameter**: `q (a + log ρ) = ρ / √(ρ² + e^{-2a})`. -/
theorem intervalBaseOrbit_one_add_log (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    intervalBaseOrbit 1 (a + log ρ) = intervalBaseSourceGluing a ρ := by
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  -- The `log ρ` part of the exponent `-(2 * 1 * s)` of `intervalBaseOrbit 1` becomes the factor
  -- `ρ⁻²`, as `exp (2 * log ρ) = ρ ^ 2`.
  have he : exp (-(2 * 1 * (a + log ρ))) = exp (-(2 * a)) / ρ ^ 2 := by
    rw [← exp_log hρ2, log_pow, ← exp_sub]
    congr 1
    push_cast
    ring
  -- Put the radicand over the common denominator `ρ²`, whose square root is `ρ`.
  have hsum : 1 + exp (-(2 * a)) / ρ ^ 2 = (ρ ^ 2 + exp (-(2 * a))) / ρ ^ 2 := by field_simp
  rw [intervalBaseOrbit_apply, he, intervalBaseSourceGluing_apply, hsum,
    sqrt_div' _ hρ2.le, sqrt_sq hρ.le, inv_div]

/-- **The target end in the gluing parameter**: `q (a - log ρ) = 1 / √(1 + e^{-2a} ρ²)`. -/
theorem intervalBaseOrbit_one_sub_log (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    intervalBaseOrbit 1 (a - log ρ) = intervalBaseTargetGluing a ρ := by
  -- The `log ρ` part of the exponent `-(2 * 1 * s)` of `intervalBaseOrbit 1` becomes the factor
  -- `ρ²`, as `exp (2 * log ρ) = ρ ^ 2`.
  have he : exp (-(2 * 1 * (a - log ρ))) = exp (-(2 * a)) * ρ ^ 2 := by
    rw [← exp_log (pow_pos hρ 2), log_pow, ← exp_add]
    congr 1
    push_cast
    ring
  rw [intervalBaseOrbit_apply, intervalBaseTargetGluing_apply, he]

@[simp]
theorem intervalBaseSourceGluing_zero (a : ℝ) : intervalBaseSourceGluing a 0 = 0 := by
  simp [intervalBaseSourceGluing_apply]

@[simp]
theorem intervalBaseTargetGluing_zero (a : ℝ) : intervalBaseTargetGluing a 0 = 1 := by
  simp [intervalBaseTargetGluing_apply]

/-- The target end is an even function of the gluing parameter. -/
@[simp]
theorem intervalBaseTargetGluing_neg (a ρ : ℝ) :
    intervalBaseTargetGluing a (-ρ) = intervalBaseTargetGluing a ρ := by
  simp [intervalBaseTargetGluing_apply]

/-- For fixed `a`, the source end is smooth in the gluing parameter on all of `ℝ`, including the
broken-trajectory value `ρ = 0`. -/
theorem contDiff_intervalBaseSourceGluing (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intervalBaseSourceGluing a) := by
  rw [funext (intervalBaseSourceGluing_apply a)]
  exact contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity)
    fun _ ↦ by positivity

/-- For fixed `a`, the target end is smooth in the gluing parameter on all of `ℝ`, including the
broken-trajectory value `ρ = 0`. -/
theorem contDiff_intervalBaseTargetGluing (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intervalBaseTargetGluing a) := by
  rw [funext (intervalBaseTargetGluing_apply a)]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt
    (fun _ ↦ by positivity) |>.inv fun _ ↦ by positivity

/-- **Rate `1` at the source**: the source end leaves `0` with derivative `e^a` in the gluing
parameter. -/
theorem hasDerivAt_intervalBaseSourceGluing_zero (a : ℝ) :
    HasDerivAt (intervalBaseSourceGluing a) (exp a) 0 := by
  have hD : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2 + exp (-(2 * a))) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (exp (-(2 * a)))
  have hs : √(exp (-(2 * a))) = (exp a)⁻¹ := by
    rw [← exp_neg, ← exp_half]
    congr 1
    ring
  rw [funext (intervalBaseSourceGluing_apply a)]
  -- The quotient rule at `ρ = 0`, where the numerator vanishes, leaves `√(e^{-2a}) / √(e^{-2a})²`.
  refine ((hasDerivAt_id (0 : ℝ)).div (hD.sqrt (by positivity)) (by positivity)).congr_deriv ?_
  simp [hs]
  field_simp

/-- The derivative of the target end in the gluing parameter: `-e^{-2a} ρ T(ρ)³` for the target end
`T = TauCeti.intervalBaseTargetGluing a`. -/
theorem hasDerivAt_intervalBaseTargetGluing (a ρ : ℝ) :
    HasDerivAt (intervalBaseTargetGluing a)
      (-(exp (-(2 * a)) * ρ * intervalBaseTargetGluing a ρ ^ 3)) ρ := by
  have hg : 0 < 1 + exp (-(2 * a)) * ρ ^ 2 := by positivity
  have hD : HasDerivAt (fun ρ : ℝ ↦ 1 + exp (-(2 * a)) * ρ ^ 2) (exp (-(2 * a)) * (2 * ρ)) ρ := by
    simpa using ((hasDerivAt_pow 2 ρ).const_mul (exp (-(2 * a)))).const_add 1
  rw [funext (intervalBaseTargetGluing_apply a)]
  refine ((hD.sqrt hg.ne').inv (by positivity)).congr_deriv ?_
  -- The chain rule gives `-(2 e^{-2a} ρ / (2 √g)) / √g²` for the radicand `g`.
  beta_reduce
  field_simp

/-- The target end reaches `1` with vanishing derivative in the gluing parameter. -/
theorem hasDerivAt_intervalBaseTargetGluing_zero (a : ℝ) :
    HasDerivAt (intervalBaseTargetGluing a) 0 0 := by
  simpa using hasDerivAt_intervalBaseTargetGluing a 0

/-- **Rate `2` at the target**: the second derivative of the target end at `ρ = 0` is
`-e^{-2a} ≠ 0`, so with the vanishing first derivative
(`TauCeti.hasDerivAt_intervalBaseTargetGluing_zero`) the target end approaches `1` to exactly
second order in the gluing parameter. -/
theorem hasDerivAt_deriv_intervalBaseTargetGluing_zero (a : ℝ) :
    HasDerivAt (deriv (intervalBaseTargetGluing a)) (-exp (-(2 * a))) 0 := by
  rw [funext fun ρ ↦ (hasDerivAt_intervalBaseTargetGluing a ρ).deriv]
  refine (((hasDerivAt_id' (0 : ℝ)).const_mul (exp (-(2 * a)))).mul
    ((hasDerivAt_intervalBaseTargetGluing_zero a).pow 3)).neg.congr_deriv ?_
  simp

end Gluing

/-! ### The flow and the time coordinate -/

private theorem strictMonoOn_intervalBaseFlow_Icc_zero_one (C s : ℝ) :
    StrictMonoOn (intervalBaseFlow C s) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [intervalBaseFlow_apply_zero]
    have hy' : y ∈ Icc (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
    exact div_pos hxy (Real.sqrt_pos.2 (intervalBaseFlow_denom_pos C s hy'))
  rcases hy.2.eq_or_lt with rfl | hy1
  · rw [intervalBaseFlow_apply_one]
    exact (intervalBaseFlow_mem_Ioo_zero_one C s ⟨hx0, hxy⟩).2
  have hx' : x ∈ Ioo 0 1 := ⟨hx0, hxy.trans hy1⟩
  have hy' : y ∈ Ioo 0 1 := ⟨hx0.trans hxy, hy1⟩
  refine (strictMonoOn_intervalBaseTimeCoordinate.lt_iff_lt
    (intervalBaseFlow_mem_Ioo_zero_one C s hx') (intervalBaseFlow_mem_Ioo_zero_one C s hy')).1 ?_
  rw [intervalBaseTimeCoordinate_intervalBaseFlow C s hx',
    intervalBaseTimeCoordinate_intervalBaseFlow C s hy', add_lt_add_iff_right]
  exact strictMonoOn_intervalBaseTimeCoordinate hx' hy' hxy

/-- The flow is strictly increasing on `[-1, 1]`: it preserves the order of points. -/
theorem strictMonoOn_intervalBaseFlow (C s : ℝ) :
    StrictMonoOn (intervalBaseFlow C s) (Icc (-1) 1) := by
  have h₀ := strictMonoOn_intervalBaseFlow_Icc_zero_one C s
  intro x hx y hy hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · exact h₀ ⟨hx0, hx.2⟩ ⟨hx0.trans hxy.le, hy.2⟩ hxy
  rcases le_or_gt 0 y with hy0 | hy0
  -- Opposite signs: the flow keeps the sign of a point.
  · have hx' : intervalBaseFlow C s x < 0 :=
      div_neg_of_neg_of_pos hx0 (Real.sqrt_pos.2 (intervalBaseFlow_denom_pos C s hx))
    have hy' : 0 ≤ intervalBaseFlow C s y := div_nonneg hy0 (Real.sqrt_nonneg _)
    linarith
  -- Both negative: reflect to `[0, 1]`, where the flow is odd.
  · have h := h₀ ⟨neg_nonneg.2 hy0.le, by linarith [hy.1]⟩ ⟨neg_nonneg.2 hx0.le, by linarith [hx.1]⟩
      (neg_lt_neg hxy)
    rw [intervalBaseFlow_neg, intervalBaseFlow_neg] at h
    linarith

/-- On `[-1, 1]` the flow vanishes only at the critical point `0`. -/
@[simp]
theorem intervalBaseFlow_eq_zero_iff (C s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    intervalBaseFlow C s t = 0 ↔ t = 0 := by
  rw [intervalBaseFlow, div_eq_zero_iff,
    or_iff_left (Real.sqrt_pos.2 (intervalBaseFlow_denom_pos C s ht)).ne']

/-- On `[-1, 1]` the flow takes the value `1` only at the critical point `1`. -/
@[simp]
theorem intervalBaseFlow_eq_one_iff (C s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    intervalBaseFlow C s t = 1 ↔ t = 1 := by
  conv_lhs => rw [← intervalBaseFlow_apply_one C s]
  exact (strictMonoOn_intervalBaseFlow C s).injOn.eq_iff ht ⟨by norm_num, le_rfl⟩

/-- The flow preserves `(-1, 1)`. -/
theorem intervalBaseFlow_mem_Ioo (C s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    intervalBaseFlow C s t ∈ Ioo (-1) 1 := by
  have h := strictMonoOn_intervalBaseFlow C s
  have ht' : t ∈ Icc (-1) 1 := Ioo_subset_Icc_self ht
  constructor
  · simpa using h ⟨le_rfl, by norm_num⟩ ht' ht.1
  · simpa using h ht' ⟨by norm_num, le_rfl⟩ ht.2

/-! ### The time maps of the flow forwards in time -/

section Forward

variable {s : ℝ}

/-- For `C s ≥ 0` the denominator of the flow is at least `e^{-2 C s}`, at every point. -/
private theorem exp_le_intervalBaseFlow_denom (hCs : 0 ≤ C * s) (t : ℝ) :
    Real.exp (-(2 * C * s)) ≤ t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)) := by
  have he : Real.exp (-(2 * C * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 he)]

private theorem intervalBaseFlow_denom_pos_of_mul_nonneg (hCs : 0 ≤ C * s) (t : ℝ) :
    0 < t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)) :=
  (Real.exp_pos _).trans_le (exp_le_intervalBaseFlow_denom hCs t)

/-- **The forward time maps are smooth on the line.** For `C s ≥ 0` the time-`s` map of the flow is
given by its formula at every point, and is smooth. -/
theorem contDiff_intervalBaseFlow_of_mul_nonneg (hCs : 0 ≤ C * s) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intervalBaseFlow C s) := by
  have hpos := intervalBaseFlow_denom_pos_of_mul_nonneg hCs
  rw [funext (intervalBaseFlow_apply C s)]
  have hd : ContDiff ℝ n fun t : ℝ ↦ t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)) := by fun_prop
  exact contDiff_id.div (hd.sqrt fun t ↦ (hpos t).ne') fun t ↦ (Real.sqrt_pos.2 (hpos t)).ne'

/-- **The derivative of a forward time map.** For `C s ≥ 0` the time-`s` map of the flow has, at
every point `t`, the derivative `e^{-2 C s} / D^{3/2}`, where `D = t² + (1 - t²) e^{-2 C s}` is the
square of the denominator of the flow. -/
theorem hasDerivAt_intervalBaseFlow_of_mul_nonneg (hCs : 0 ≤ C * s) (t : ℝ) :
    HasDerivAt (intervalBaseFlow C s)
      (Real.exp (-(2 * C * s)) / ((t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))) *
        √(t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s))))) t := by
  have hD := intervalBaseFlow_denom_pos_of_mul_nonneg hCs t
  rw [funext (intervalBaseFlow_apply C s)]
  generalize Real.exp (-(2 * C * s)) = e at hD ⊢
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (1 - t ^ 2) * e) (2 * t * (1 - e)) t := by
    convert (hasDerivAt_pow 2 t).add (((hasDerivAt_pow 2 t).const_sub 1).mul_const e) using 1
    push_cast
    ring
  have hs : √(t ^ 2 + (1 - t ^ 2) * e) ^ 2 = t ^ 2 + (1 - t ^ 2) * e := Real.sq_sqrt hD.le
  refine ((hasDerivAt_id t).div (hd.sqrt hD.ne') (Real.sqrt_pos.2 hD).ne').congr_deriv ?_
  simp only [id_eq, hs]
  field_simp
  linear_combination hs

/-- **The forward time maps carry the field to itself.** For `C s ≥ 0`, the derivative of the
time-`s` map `Φ_s` of the flow transports the field `t (1 - t²)` of the interval base to itself:
`t (1 - t²) Φ_s'(t) = Φ_s(t) (1 - Φ_s(t)²)` at every point `t`. -/
theorem mul_one_sub_sq_mul_deriv_intervalBaseFlow (hCs : 0 ≤ C * s) (t : ℝ) :
    t * (1 - t ^ 2) * deriv (intervalBaseFlow C s) t =
      intervalBaseFlow C s t * (1 - intervalBaseFlow C s t ^ 2) := by
  have hD := intervalBaseFlow_denom_pos_of_mul_nonneg hCs t
  rw [(hasDerivAt_intervalBaseFlow_of_mul_nonneg hCs t).deriv, intervalBaseFlow_apply]
  generalize Real.exp (-(2 * C * s)) = e at hD ⊢
  have hs : √(t ^ 2 + (1 - t ^ 2) * e) ^ 2 = t ^ 2 + (1 - t ^ 2) * e := Real.sq_sqrt hD.le
  field_simp
  linear_combination -t ^ 3 * hs

/-- **The forward time maps move `[0, 1]` up.** For `C s ≥ 0`, the flow for the time `s` does not
decrease a point of `[0, 1]`. -/
theorem le_intervalBaseFlow (hCs : 0 ≤ C * s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    t ≤ intervalBaseFlow C s t := by
  have hD := intervalBaseFlow_denom_pos_of_mul_nonneg hCs t
  have he : Real.exp (-(2 * C * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hle : t ^ 2 + (1 - t ^ 2) * Real.exp (-(2 * C * s)) ≤ 1 := by
    nlinarith [mul_nonneg ht2 (sub_nonneg.2 he)]
  rw [intervalBaseFlow_apply, le_div_iff₀ (Real.sqrt_pos.2 hD)]
  nlinarith [ht.1, Real.sqrt_le_one.2 hle]

/-- **The flow is monotone in time on `[0, 1]`.** For `C ≥ 0` and `s ≤ s'`, the flow for the time
`s'` moves a point of `[0, 1]` at least as far up as the flow for the time `s`. -/
theorem intervalBaseFlow_le_intervalBaseFlow (hC : 0 ≤ C) {s' : ℝ} (hss' : s ≤ s') {t : ℝ}
    (ht : t ∈ Icc 0 1) : intervalBaseFlow C s t ≤ intervalBaseFlow C s' t := by
  rw [show s' = s' - s + s by ring, intervalBaseFlow_add C _ _ ⟨by linarith [ht.1], ht.2⟩]
  exact le_intervalBaseFlow (mul_nonneg hC (sub_nonneg.2 hss'))
    (intervalBaseFlow_mem_Icc_zero_one C s ht)

end Forward

/-- **The flow lines through `(0, 1)` lie on one orbit**: the flow line through `t ∈ (0, 1)` is the
unit-rate reference trajectory `intervalBaseOrbit 1` evaluated at time
`intervalBaseTimeCoordinate t + C * s`. So for `C > 0` it runs forward from `0` to `1`, for
`C < 0` it runs backward from `1` to `0`, and for `C = 0` it is stationary. -/
theorem intervalBaseFlow_eq_intervalBaseOrbit (C s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    intervalBaseFlow C s t = intervalBaseOrbit 1 (intervalBaseTimeCoordinate t + C * s) := by
  rw [← intervalBaseTimeCoordinate_intervalBaseFlow C s ht,
    intervalBaseOrbit_one_intervalBaseTimeCoordinate (intervalBaseFlow_mem_Ioo_zero_one C s ht)]

/-! ### Trajectories with prescribed limits -/

/-- A negative gradient trajectory of the base potential solves `γ' = C γ (1 - γ²)`. -/
theorem hasDerivAt_of_isIntegralCurve_intervalBasePotential {γ : ℝ → ℝ}
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t)) (s : ℝ) :
    HasDerivAt γ (C * γ s * (1 - γ s ^ 2)) s :=
  (hγ s).congr_deriv (by simp only [gradient_intervalBasePotential]; ring)

/-- For `C > 0`, a solution of `γ' = C γ (1 - γ²)` which is at most `1` at some time stays at most
`1` afterwards: above `1` it decreases. -/
private theorem le_one_of_hasDerivAt (hC : 0 < C) {γ : ℝ → ℝ}
    (hγ : ∀ s, HasDerivAt γ (C * γ s * (1 - γ s ^ 2)) s) {s₀ s₁ : ℝ} (h₀ : γ s₀ ≤ 1)
    (h : s₀ ≤ s₁) : γ s₁ ≤ 1 := by
  by_contra! h₁
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt
  -- The last time `σ ≤ s₁` at which `γ ≤ 1`; after it, `γ > 1`.
  set S := Icc s₀ s₁ ∩ {s | γ s ≤ 1}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  have hσ : sSup S ∈ S := hS.sSup_mem ⟨s₀, ⟨le_rfl, h⟩, h₀⟩
  set σ := sSup S
  have hσ₁ : σ < s₁ := hσ.1.2.lt_of_ne fun he ↦ h₁.not_ge (he ▸ hσ.2)
  have habove : ∀ s ∈ Ioc σ s₁, 1 < γ s := fun s hs ↦ by
    by_contra! hs'
    exact hs.1.not_ge (le_csSup hS.bddAbove ⟨⟨hσ.1.1.trans hs.1.le, hs.2⟩, hs'⟩)
  -- By the mean value theorem, `γ` decreases from `σ` to `s₁`, a contradiction.
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope γ (fun s ↦ C * γ s * (1 - γ s ^ 2)) hσ₁
    hcont.continuousOn fun s _ ↦ hγ s
  have hγξ := habove ξ ⟨hξ.1, hξ.2.le⟩
  have hneg : C * γ ξ * (1 - γ ξ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hC (by linarith)) (by nlinarith)
  have hσle : γ σ ≤ 1 := hσ.2
  rw [hslope, div_neg_iff] at hneg
  rcases hneg with ⟨-, h'⟩ | ⟨h', -⟩
  · linarith
  · linarith

/-- For `C > 0`, a solution of `γ' = C γ (1 - γ²)` whose backward limit is at most `1` stays at
most `1`. -/
private theorem le_one_of_hasDerivAt_of_tendsto (hC : 0 < C) {γ : ℝ → ℝ}
    (hγ : ∀ s, HasDerivAt γ (C * γ s * (1 - γ s ^ 2)) s) {a : ℝ}
    (hlim : Tendsto γ atBot (𝓝 a)) (ha : a ≤ 1) (s : ℝ) : γ s ≤ 1 := by
  by_contra! hs
  by_cases h : ∃ s₀ ≤ s, γ s₀ ≤ 1
  · obtain ⟨s₀, hs₀, h₀⟩ := h
    exact hs.not_ge (le_one_of_hasDerivAt hC hγ h₀ hs₀)
  -- Otherwise `γ > 1`, hence decreases, before `s`, so its backward limit exceeds `γ s > 1`.
  push Not at h
  have hanti : AntitoneOn γ (Iic s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic s)
      (continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt).continuousOn
      (fun x _ ↦ (hγ x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    have hx1 := h x (le_of_lt hx)
    rw [(hγ x).deriv]
    exact (mul_neg_of_pos_of_neg (mul_pos hC (by linarith)) (by nlinarith)).le
  have hle : γ s ≤ a := ge_of_tendsto hlim
    (eventually_atBot.2 ⟨s, fun x hx ↦ hanti hx (le_refl s) hx⟩)
  linarith

/-- **Trapping of `[-1, 1]`.** For `C > 0`, a negative gradient trajectory of the base potential
whose backward limit lies in `[-1, 1]` stays in `[-1, 1]`. -/
theorem mem_Icc_of_isIntegralCurve_intervalBasePotential (hC : 0 < C) {γ : ℝ → ℝ}
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t)) {a : ℝ}
    (hlim : Tendsto γ atBot (𝓝 a)) (ha : a ∈ Icc (-1) 1) (s : ℝ) : γ s ∈ Icc (-1) 1 := by
  have hd := hasDerivAt_of_isIntegralCurve_intervalBasePotential hγ
  -- The field is odd, so `-γ` is again a solution.
  have hd' : ∀ s, HasDerivAt (fun s ↦ -γ s) (C * -γ s * (1 - (-γ s) ^ 2)) s := fun s ↦
    (hd s).neg.congr_deriv (by ring)
  have h₁ := le_one_of_hasDerivAt_of_tendsto hC hd hlim ha.2 s
  have h₂ := le_one_of_hasDerivAt_of_tendsto hC hd' hlim.neg (by linarith [ha.1]) s
  exact ⟨by linarith, h₁⟩

/-- The trajectory `q` at rate `C` is the unit-rate trajectory at time `C s`. -/
theorem intervalBaseOrbit_eq_intervalBaseOrbit_one (C s : ℝ) :
    intervalBaseOrbit C s = intervalBaseOrbit 1 (C * s) := by
  simp only [intervalBaseOrbit_apply]
  ring_nf

/-- **The trajectory `q` passes through every point of `(0, 1)`**: for `C ≠ 0` and `t ∈ (0, 1)`,
`q(τ) = t` at the time `τ = U(t) / C`. -/
theorem exists_intervalBaseOrbit_eq (hC : C ≠ 0) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ τ, intervalBaseOrbit C τ = t :=
  ⟨intervalBaseTimeCoordinate t / C, by
    rw [intervalBaseOrbit_eq_intervalBaseOrbit_one, mul_div_cancel₀ _ hC,
      intervalBaseOrbit_one_intervalBaseTimeCoordinate ht]⟩

/-! ### The trajectory at extended times -/

/-- The unit-rate trajectory `q = intervalBaseOrbit 1` at an extended time, extended by its limits
`0` at `⊥` and `1` at `⊤`. -/
noncomputable def intervalBaseOrbitEReal (a : EReal) : ℝ :=
  EReal.rec 0 (intervalBaseOrbit 1) 1 a

@[simp]
theorem intervalBaseOrbitEReal_bot : intervalBaseOrbitEReal ⊥ = 0 := (rfl)

@[simp]
theorem intervalBaseOrbitEReal_top : intervalBaseOrbitEReal ⊤ = 1 := (rfl)

@[simp]
theorem intervalBaseOrbitEReal_coe (s : ℝ) : intervalBaseOrbitEReal s = intervalBaseOrbit 1 s :=
  (rfl)

theorem intervalBaseOrbitEReal_mem_Icc (a : EReal) : intervalBaseOrbitEReal a ∈ Icc 0 1 := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => exact Ioo_subset_Icc_self (by simpa using intervalBaseOrbit_mem_Ioo 1 s)

/-- The extended trajectory is strictly increasing. -/
theorem strictMono_intervalBaseOrbitEReal : StrictMono intervalBaseOrbitEReal := by
  intro a b hab
  induction a with
  | top => exact absurd hab not_top_lt
  | bot =>
    induction b with
    | bot => exact absurd hab (lt_irrefl _)
    | top => simp
    | coe s => simpa using (intervalBaseOrbit_mem_Ioo 1 s).1
  | coe s =>
    induction b with
    | bot => exact absurd hab not_lt_bot
    | top => simpa using (intervalBaseOrbit_mem_Ioo 1 s).2
    | coe s' => simpa using strictMono_intervalBaseOrbit one_pos (EReal.coe_lt_coe_iff.1 hab)

/-- The extended trajectory is continuous: a strictly increasing map of `EReal` onto `[0, 1]`. -/
theorem continuous_intervalBaseOrbitEReal : Continuous intervalBaseOrbitEReal := by
  let g : EReal → Icc (0 : ℝ) 1 := fun a ↦ ⟨_, intervalBaseOrbitEReal_mem_Icc a⟩
  have hg : Continuous g := by
    refine Monotone.continuous_of_surjective
      (fun a b hab ↦ strictMono_intervalBaseOrbitEReal.monotone hab) ?_
    rintro ⟨y, hy⟩
    rcases hy.1.eq_or_lt with rfl | h₀
    · exact ⟨⊥, rfl⟩
    rcases hy.2.eq_or_lt with rfl | h₁
    · exact ⟨⊤, rfl⟩
    obtain ⟨s, hs⟩ := exists_intervalBaseOrbit_eq one_ne_zero ⟨h₀, h₁⟩
    exact ⟨s, Subtype.ext hs⟩
  exact continuous_subtypeVal.comp hg

/-- **The trajectories from `0` to `1` are the translates of `q`.** For `C > 0`, every negative
gradient trajectory of the base potential tending to `0` at `-∞` and to `1` at `+∞` is
`s ↦ q(s + τ)` for some `τ`. -/
theorem exists_eq_intervalBaseOrbit_of_isIntegralCurve (hC : 0 < C) {γ : ℝ → ℝ}
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (h₀ : Tendsto γ atBot (𝓝 0)) (h₁ : Tendsto γ atTop (𝓝 1)) :
    ∃ τ, γ = fun s ↦ intervalBaseOrbit C (s + τ) := by
  have hmem := mem_Icc_of_isIntegralCurve_intervalBasePotential hC hγ h₀ ⟨by norm_num, by norm_num⟩
  have hflow := eq_intervalBaseFlow_of_isIntegralCurve hγ hmem
  rw [hflow] at h₀ h₁
  -- The forward limit `sign (γ 0) = 1` and the backward limit `0` place `γ 0` in `(0, 1)`.
  have hsign := tendsto_nhds_unique (tendsto_intervalBaseFlow_atTop_sign hC (γ 0)) h₁
  have hpos : 0 < γ 0 := by
    rcases lt_trichotomy (γ 0) 0 with h | h | h
    · norm_num [sign_neg h] at hsign
    · simp [h] at hsign
    · exact h
  have hbot := tendsto_nhds_unique (tendsto_intervalBaseFlow_atBot_ite hC (hmem 0)) h₀
  have hlt : γ 0 < 1 := by
    by_contra! h
    have h1 : γ 0 = 1 := le_antisymm (hmem 0).2 h
    rw [h1, ite_eq_right_iff.2 (by norm_num)] at hbot
    norm_num at hbot
  obtain ⟨τ, hq⟩ := exists_intervalBaseOrbit_eq hC.ne' ⟨hpos, hlt⟩
  refine ⟨τ, funext fun s ↦ ?_⟩
  rw [congrFun hflow s, ← hq, intervalBaseFlow_intervalBaseOrbit]

/-- **The solutions through `(0, 1)` are the translates of `q`.** For `C ≠ 0`, a continuous curve
`γ` solving `γ' = C γ (1 - γ²)` at the times where it lies in `(0, 1)`, and lying in `(0, 1)` at
some time, is `s ↦ q(s + τ)` for some `τ`. In particular it stays in `(0, 1)` forever. Unlike
`TauCeti.exists_eq_intervalBaseOrbit_of_isIntegralCurve`, no limits at `±∞` are assumed, and the
equation is only used inside `(0, 1)`. -/
theorem exists_eq_intervalBaseOrbit_of_hasDerivAt (hC : C ≠ 0) {γ : ℝ → ℝ} (hγc : Continuous γ)
    (hγ : ∀ s, γ s ∈ Ioo 0 1 → HasDerivAt γ (C * γ s * (1 - γ s ^ 2)) s) {s₀ : ℝ}
    (h₀ : γ s₀ ∈ Ioo 0 1) : ∃ τ, γ = fun s ↦ intervalBaseOrbit C (s + τ) := by
  obtain ⟨τ₀, hτ₀⟩ := exists_intervalBaseOrbit_eq hC h₀
  set σ : ℝ → ℝ := fun s ↦ intervalBaseOrbit C (s + (τ₀ - s₀))
  have hσ : ∀ s, HasDerivAt σ (C * σ s * (1 - σ s ^ 2)) s := fun s ↦
    (hasDerivAt_intervalBaseOrbit C (s + (τ₀ - s₀))).comp_add_const s (τ₀ - s₀)
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun s ↦ (hσ s).continuousAt
  have hLip : LipschitzOnWith (2 * ‖C‖₊) (fun t : ℝ ↦ C * t * (1 - t ^ 2)) (Ioo 0 1) := by
    have hv : (fun t : ℝ ↦ C * t * (1 - t ^ 2)) = fun t ↦ -∇ (intervalBasePotential C) t := by
      funext t
      rw [gradient_intervalBasePotential]
      ring
    exact hv ▸ (lipschitzOnWith_neg_gradient_intervalBasePotential C).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl))
  -- The set of times where `γ` and `σ` agree is open, by local uniqueness inside `(0, 1)`, and
  -- closed, so it is everything.
  have hclopen : IsClopen {s | γ s = σ s} := by
    refine ⟨isClosed_eq hγc hσc, isOpen_iff_mem_nhds.2 fun s (hs : γ s = σ s) ↦ ?_⟩
    have hmem : ∀ᶠ r in 𝓝 s, γ r ∈ Ioo 0 1 :=
      hγc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hs ▸ intervalBaseOrbit_mem_Ioo _ _))
    exact ODE_solution_unique_of_eventually (v := fun _ t ↦ C * t * (1 - t ^ 2))
      (s := fun _ ↦ Ioo 0 1) (.of_forall fun _ ↦ hLip) (hmem.mono fun r hr ↦ ⟨hγ r hr, hr⟩)
      (.of_forall fun r ↦ ⟨hσ r, intervalBaseOrbit_mem_Ioo _ _⟩) hs
  have hall := hclopen.eq_univ ⟨s₀, show γ s₀ = σ s₀ by simp [σ, hτ₀]⟩
  exact ⟨τ₀ - s₀, funext fun s ↦ Set.eq_univ_iff_forall.1 hall s⟩

/-- **Trajectories with equal limits are constant.** For `C > 0`, a negative gradient trajectory
of the base potential tending to the same point `a ∈ [-1, 1]` at `-∞` and at `+∞` is constant. -/
theorem eq_const_of_isIntegralCurve_intervalBasePotential (hC : 0 < C) {γ : ℝ → ℝ}
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t)) {a : ℝ}
    (ha : a ∈ Icc (-1) 1) (h₀ : Tendsto γ atBot (𝓝 a)) (h₁ : Tendsto γ atTop (𝓝 a)) :
    γ = fun _ ↦ a := by
  have hmem := mem_Icc_of_isIntegralCurve_intervalBasePotential hC hγ h₀ ha
  have hflow := eq_intervalBaseFlow_of_isIntegralCurve hγ hmem
  rw [hflow] at h₀ h₁ ⊢
  have hbot := tendsto_nhds_unique (tendsto_intervalBaseFlow_atBot_ite hC (hmem 0)) h₀
  have htop := tendsto_nhds_unique (tendsto_intervalBaseFlow_atTop_sign hC (γ 0)) h₁
  split_ifs at hbot with hI
  · -- In `(-1, 1)` the backward limit is `0`, and the forward limit `sign (γ 0) = 0` forces
    -- `γ 0 = 0`.
    subst hbot
    have h0 : γ 0 = 0 := by
      rcases lt_trichotomy (γ 0) 0 with h | h | h
      · norm_num [sign_neg h] at htop
      · exact h
      · norm_num [sign_pos h] at htop
    simp [h0]
  · -- At `±1` the flow is stationary.
    subst hbot
    have h : γ 0 ∈ Icc (-1) 1 \ Ioo (-1) 1 := ⟨hmem 0, hI⟩
    rw [Icc_sdiff_Ioo_same (by norm_num), mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]

/-! ### Regularity of the linearized operators -/

section Operator

open TauCeti.WeakDerivStep

variable {γ : ℝ → ℝ}
  {AL : Lp (ℝ →L[ℝ] ℝ) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

/-- Along a trajectory of the base flow from `0` to `1`, the linearized operator
`ξ ↦ ξ' - a'(γ) ξ`, with `a(t) = C t (1 - t²)`, is Fredholm. -/
theorem isFredholm_trajectoryOperator_intervalBasePotential (hC : C ≠ 0)
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) AL).IsFredholm :=
  hγ.isFredholm_trajectoryOperator_hessianOperator (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC)
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC) hbot htop hAL

/-- **The base operator has index one.** For `C > 0`, along a trajectory of the base flow from
`0` to `1`, the linearized operator `ξ ↦ ξ' - a'(γ) ξ` has index `1`, the drop of the Morse index
from the maximum `0` to the minimum `1`. -/
theorem index_trajectoryOperator_intervalBasePotential (hC : 0 < C)
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) AL).index = 1 := by
  rw [hγ.index_trajectoryOperator_hessianOperator (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne') hbot htop hAL,
    morseIndex_intervalBasePotential_zero hC, morseIndex_intervalBasePotential_one hC]
  simp

/-- **The kernel of the base operator is spanned by the velocity.** Along a trajectory `γ` of
the base flow from `0` to `1`, the kernel of `ξ ↦ ξ' - a'(γ) ξ` on `W^{1,2}(ℝ, ℝ)` is the line
through the element whose value is `γ'`. -/
theorem exists_ker_trajectoryOperator_intervalBasePotential_eq_span
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      ⇑(prev (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) u)
          =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] deriv γ ∧
        (trajectoryOperator (p := 2) AL).ker = ℝ ∙ u :=
  hγ.exists_ker_trajectoryOperator_hessianOperator_eq_span (Module.finrank_self ℝ)
    (contDiff_intervalBasePotential C) hbot htop zero_ne_one hAL

/-- **The base operator is onto.** For `C > 0`, along a trajectory of the base flow from `0` to
`1`, the linearized operator `ξ ↦ ξ' - a'(γ) ξ` from `W^{1,2}(ℝ, ℝ)` to `L²(ℝ, ℝ)` is
surjective. -/
theorem surjective_trajectoryOperator_intervalBasePotential (hC : 0 < C)
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    Function.Surjective (trajectoryOperator (p := 2) AL) :=
  (hγ.surjective_trajectoryOperator_hessianOperator_iff (Module.finrank_self ℝ)
    (contDiff_intervalBasePotential C)
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne') hbot htop zero_ne_one hAL).2
    (by rw [morseIndex_intervalBasePotential_zero hC, morseIndex_intervalBasePotential_one hC])

/-- **The adjoint of the base operator is injective.** For `C > 0`, along a trajectory of the
base flow from `0` to `1`, the formal adjoint `-d/ds - a'(γ)` of the linearized operator has
trivial kernel on `W^{1,2}(ℝ, ℝ)`: the kernel of `ξ ↦ ξ' + a'(γ) ξ` vanishes. -/
theorem ker_trajectoryOperator_neg_intervalBasePotential_eq_bot (hC : 0 < C)
    (hγ : IsIntegralCurve γ (fun _ t ↦ -∇ (intervalBasePotential C) t))
    (hbot : Tendsto γ atBot (𝓝 0)) (htop : Tendsto γ atTop (𝓝 1))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (intervalBasePotential C) (γ s)) :
    (trajectoryOperator (p := 2) (-AL)).ker = ⊥ := by
  have hadj : ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      AL s = ContinuousLinearMap.adjoint (AL s) := by
    filter_upwards [hAL] with s hs
    rw [hs]
    exact (contDiff_intervalBasePotential C).contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric
      |>.clm_adjoint_eq.symm
  exact (surjective_trajectoryOperator_iff_ker_neg_eq_bot hadj
    (isFredholm_trajectoryOperator_intervalBasePotential hC.ne' hγ hbot htop hAL).isClosed_range).1
    (surjective_trajectoryOperator_intervalBasePotential hC hγ hbot htop hAL)

/-- **The base operator at `0` is invertible.** For `C ≠ 0`, the linearized operator at
the constant trajectory at `0`, which is `ξ ↦ ξ' - C ξ`, is a bijection from `W^{1,2}(ℝ, ℝ)` onto
`L²(ℝ, ℝ)`. -/
theorem bijective_trajectoryOperator_intervalBasePotential_zero (hC : C ≠ 0)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun _ ↦ hessianOperator (intervalBasePotential C) 0) :
    Function.Bijective (trajectoryOperator (p := 2) AL) :=
  IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC) hAL

/-- **The base operator at `1` is invertible.** For `C ≠ 0`, the linearized operator at
the constant trajectory at `1`, which is `ξ ↦ ξ' + 2 C ξ`, is a bijection from `W^{1,2}(ℝ, ℝ)`
onto `L²(ℝ, ℝ)`. -/
theorem bijective_trajectoryOperator_intervalBasePotential_one (hC : C ≠ 0)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun _ ↦ hessianOperator (intervalBasePotential C) 1) :
    Function.Bijective (trajectoryOperator (p := 2) AL) :=
  IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC) hAL

end Operator

end TauCeti

end
