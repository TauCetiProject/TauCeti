/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import TauCeti.Analysis.Polynomial.Integral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Polynomial.InverseInequality
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The scalar discontinuous Galerkin time step

One step of the discontinuous Galerkin (dG) method of degree less than `q` for the scalar test
equation `u' + λ u = 0`, from the value `1` on an interval of length `k` and rescaled to `[0, 1]`
with `z = kλ`, is a polynomial `U` of degree less than `q` with

`∫₀¹ (U' + z U) p + (U(0) - 1) p(0) = 0` for every polynomial `p` of degree less than `q`

(Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., (12.4), p. 204). The
value `U(1)` is the amplification factor of the scheme. The upwind form also gives an
adjoint problem on the same polynomial space.

## Main definitions

* `TauCeti.IsDGHeatStep q z U`: `U` is the dG step of degree less than `q` with parameter `z`.
* `TauCeti.dgHeatForm z`: the upwind bilinear form `∫₀¹ (U' + z U) p + U(0) p(0)` of the step.

## Main results

* `TauCeti.dgHeatForm_eq_eval_one_mul_eval_one_sub_integral`: the upwind form with the
  derivative on the test polynomial and the endpoint term at the right.
* `TauCeti.dgHeatForm_self`: the energy identity
  `B(W, W) = (W(1)² + W(0)²) / 2 + z ∫₀¹ W²` (Thomée (12.5), p. 205).
* `TauCeti.existsUnique_forall_dgHeatForm_eq`: solvability with arbitrary linear right-hand side
  on the degree-bounded polynomial space for `z ≥ 0`. In particular,
  `TauCeti.existsUnique_isDGHeatStep` treats the homogeneous step for `q ≥ 1`.
* `TauCeti.existsUnique_forall_dgHeatForm_flip_eq`: adjoint solvability for any linear
  right-hand side on the degree-bounded polynomial space when `z ≥ 0`.
* `TauCeti.sq_eval_one_le_of_dgHeatForm_self_eq`: squared outgoing value bound for a
  square-integrable reaction load and `z ≥ 0`.
* `TauCeti.integral_sq_eval_le_of_forall_dgHeatForm_eq`: integral stability by comparison
  with the solution at a smaller nonnegative parameter.
* `TauCeti.integral_sq_eval_le_of_forall_dgHeatForm_eq_load` and
  `TauCeti.exists_sq_eval_le_of_forall_dgHeatForm_eq_load`: integral and pointwise bounds,
  uniform in `z ≥ 0`, for a step whose right-hand side is an incoming value and a
  square-integrable reaction load.
* `TauCeti.isDGHeatStep_one`: for `q = 1` the step is backward Euler, `U = (1 + z)⁻¹`
  (Thomée (12.6), p. 205).
* `TauCeti.eval_one_of_isDGHeatStep_two`: for `q = 2`,
  `U(1) = (1 - z/3) / (1 + 2z/3 + z²/6)`, the subdiagonal Padé approximant of `e^{-z}`
  (Thomée, p. 206).
* `TauCeti.abs_eval_one_le_of_isDGHeatStep`: stability, `|U(1)| ≤ 1` for `z ≥ 0`.

The definition of the step, the bilinear form, the energy identity and the solvability argument
are adapted from the file `NASC/TimeDependentGalerkin/DiscontinuousTime.lean` of
`https://github.com/bjbraams/lean-NASC`, with the monomial matrix replaced by a dimension count.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial MeasureTheory Set

/-- One discontinuous-Galerkin step of degree less than `q` for `u' + z u = 0` on the unit
interval, from the value `1`: `U` has degree less than `q` and
`∫₀¹ (U' + z U) p + (U(0) - 1) p(0) = 0` for every polynomial `p` of degree less than `q`. -/
def IsDGHeatStep (q : ℕ) (z : ℝ) (U : ℝ[X]) : Prop :=
  U.natDegree < q ∧
    ∀ p : ℝ[X], p.natDegree < q →
      (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
        (U.eval 0 - 1) * p.eval 0 = 0

/-- The defining conditions of `TauCeti.IsDGHeatStep`. -/
theorem isDGHeatStep_iff {q : ℕ} {z : ℝ} {U : ℝ[X]} :
    IsDGHeatStep q z U ↔ U.natDegree < q ∧
      ∀ p : ℝ[X], p.natDegree < q →
        (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
          (U.eval 0 - 1) * p.eval 0 = 0 :=
  (Iff.rfl)

/-- The polynomial integrand `(U' + z U) p` of the dG step is interval integrable. -/
private theorem intervalIntegrable_dgHeat (z : ℝ) (U p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (U.derivative.eval t + z * U.eval t) * p.eval t)
      MeasureTheory.volume a b :=
  (by fun_prop : Continuous fun t ↦ (U.derivative.eval t + z * U.eval t) * p.eval t)
    |>.intervalIntegrable a b

/-- The upwind bilinear form `B(U, p) = ∫₀¹ (U' + z U) p + U(0) p(0)` of the scalar
discontinuous-Galerkin step on `[0, 1]`. -/
def dgHeatForm (z : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun U p ↦ (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
      U.eval 0 * p.eval 0)
    (fun U V p ↦ by
      have h : ∀ t, ((U + V).derivative.eval t + z * (U + V).eval t) * p.eval t =
          (U.derivative.eval t + z * U.eval t) * p.eval t +
            (V.derivative.eval t + z * V.eval t) * p.eval t := fun t ↦ by
        simp only [derivative_add, eval_add]
        ring
      rw [intervalIntegral.integral_congr fun t _ ↦ h t,
        intervalIntegral.integral_add (intervalIntegrable_dgHeat z U p 0 1)
          (intervalIntegrable_dgHeat z V p 0 1), eval_add]
      ring)
    (fun c U p ↦ by
      have h : ∀ t, ((c • U).derivative.eval t + z * (c • U).eval t) * p.eval t =
          c * ((U.derivative.eval t + z * U.eval t) * p.eval t) := fun t ↦ by
        simp only [derivative_smul, eval_smul, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_congr fun t _ ↦ h t, intervalIntegral.integral_const_mul,
        eval_smul, smul_eq_mul, smul_eq_mul]
      ring)
    (fun U p r ↦ by
      simp only [eval_add, mul_add]
      rw [intervalIntegral.integral_add (intervalIntegrable_dgHeat z U p 0 1)
        (intervalIntegrable_dgHeat z U r 0 1)]
      ring)
    (fun c U p ↦ by
      have h : ∀ t, (U.derivative.eval t + z * U.eval t) * (c • p).eval t =
          c * ((U.derivative.eval t + z * U.eval t) * p.eval t) := fun t ↦ by
        simp only [eval_smul, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_congr fun t _ ↦ h t, intervalIntegral.integral_const_mul,
        eval_smul, smul_eq_mul, smul_eq_mul]
      ring)

/-- Evaluation of `TauCeti.dgHeatForm`. -/
@[simp]
theorem dgHeatForm_apply (z : ℝ) (U p : ℝ[X]) :
    dgHeatForm z U p =
      (∫ t in (0 : ℝ)..1, (U.derivative.eval t + z * U.eval t) * p.eval t) +
        U.eval 0 * p.eval 0 :=
  (rfl)

/-- `U` is a dG step exactly when it has degree less than `q` and `B(U, p) = p(0)` for every
`p` of degree less than `q`. -/
theorem isDGHeatStep_iff_dgHeatForm {q : ℕ} {z : ℝ} {U : ℝ[X]} :
    IsDGHeatStep q z U ↔
      U.natDegree < q ∧ ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z U p = p.eval 0 := by
  rw [isDGHeatStep_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [dgHeatForm_apply]
  constructor <;> intro h <;> linarith

/-- The forms at parameters `z` and `s` differ by `z - s` times the mass pairing. -/
theorem dgHeatForm_eq_add_sub_mul_integral (z s : ℝ) (U p : ℝ[X]) :
    dgHeatForm z U p = dgHeatForm s U p + (z - s) * ∫ t in (0 : ℝ)..1, U.eval t * p.eval t := by
  rw [dgHeatForm_apply, dgHeatForm_apply]
  rw [intervalIntegral.integral_congr
      (g := fun t ↦ (U.derivative.eval t + s * U.eval t) * p.eval t +
        (z - s) * (U.eval t * p.eval t)) (fun t _ ↦ by ring),
    intervalIntegral.integral_add (intervalIntegrable_dgHeat s U p 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul]
  ring

/-- Integrating the derivative in the upwind dG form by parts moves it onto the test
polynomial and replaces the left endpoint term by the right endpoint term. -/
theorem dgHeatForm_eq_eval_one_mul_eval_one_sub_integral (z : ℝ) (U p : ℝ[X]) :
    dgHeatForm z U p = U.eval 1 * p.eval 1 -
      ∫ t in (0 : ℝ)..1, U.eval t * (p.derivative.eval t - z * p.eval t) := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) p.continuous.continuousOn U.continuous.continuousOn
    (fun t _ ↦ p.hasDerivAt t) (fun t _ ↦ U.hasDerivAt t)
    (p.derivative.continuous.intervalIntegrable _ _)
    (U.derivative.continuous.intervalIntegrable _ _)
  rw [dgHeatForm_eq_add_sub_mul_integral z 0, dgHeatForm_apply]
  simp only [zero_mul, add_zero, sub_zero, mul_sub, mul_left_comm (U.eval _) z]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  simp only [mul_comm (p.eval _), mul_comm (p.derivative.eval _)] at hparts
  linarith only [hparts]

/-- **Energy identity** of the dG form: `B(W, W) = (W(1)² + W(0)²) / 2 + z ∫₀¹ W²`
(Thomée (12.5), p. 205). -/
theorem dgHeatForm_self (z : ℝ) (W : ℝ[X]) :
    dgHeatForm z W W =
      (W.eval 1 ^ 2 + W.eval 0 ^ 2) / 2 + z * ∫ t in (0 : ℝ)..1, W.eval t ^ 2 := by
  have hpt : ∀ t : ℝ, (W.derivative.eval t + z * W.eval t) * W.eval t =
      W.eval t * W.derivative.eval t + z * W.eval t ^ 2 := fun t ↦ by ring
  rw [dgHeatForm_apply, intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t ↦ W.eval t * W.derivative.eval t).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t ↦ z * W.eval t ^ 2).intervalIntegrable 0 1),
    integral_eval_mul_eval_derivative, intervalIntegral.integral_const_mul]
  ring

/-- For `z ≥ 0` and an `L²(0,1)` load `d`, the dG self-pairing equation with right-hand
side `x W(0) + z ∫ d W` bounds the squared outgoing value by `x² + z ∫ d²`. -/
theorem sq_eval_one_le_of_dgHeatForm_self_eq {z x : ℝ} (hz : 0 ≤ z) (W : ℝ[X])
    {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hW : dgHeatForm z W W = x * W.eval 0 + z * ∫ t in (0 : ℝ)..1, d t * W.eval t) :
    W.eval 1 ^ 2 ≤ x ^ 2 + z * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  have hWlp := W.continuous.memLp_restrict_Ioc (μ := volume) (a := 0) (b := 1) (p := 2)
  have hYoung := integral_mul_inner_le (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (w := fun _ ↦ (1 : ℝ)) (G := W.eval) (η := d) (fun _ ↦ zero_le_one)
    (by simpa only [one_mul] using MemLp.integrable_norm_pow' (p := 2) hd)
    (by simpa only [one_mul] using MemLp.integrable_norm_pow' (p := 2) hWlp) one_pos
  simp only [one_mul, Real.norm_eq_abs, sq_abs, Real.inner_apply, mul_comm (W.eval _),
    ← intervalIntegral.integral_of_le zero_le_one] at hYoung
  rw [dgHeatForm_self] at hW
  have hmass := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (f := fun t ↦ W.eval t ^ 2) (fun _ _ ↦ sq_nonneg _)
  nlinarith only [hW, sq_nonneg (W.eval 0 - x), mul_nonneg hz hmass,
    mul_le_mul_of_nonneg_left hYoung hz]

/-- For `z ≥ 0` the dG form is nondegenerate on polynomials of degree less than `q`: a `W` of
degree less than `q` with `B(W, p) = 0` for every `p` of degree less than `q` is zero. -/
theorem eq_zero_of_forall_dgHeatForm_eq_zero {q : ℕ} {z : ℝ} (hz : 0 ≤ z) {W : ℝ[X]}
    (hW : W.natDegree < q) (h : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z W p = 0) :
    W = 0 := by
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, W.eval t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hself := h W hW
  rw [dgHeatForm_self] at hself
  have hzI := mul_nonneg hz hI
  have h0 : W.eval 0 = 0 := by nlinarith [sq_nonneg (W.eval 1), sq_nonneg (W.eval 0)]
  have h1 : W.eval 1 = 0 := by nlinarith [sq_nonneg (W.eval 1), sq_nonneg (W.eval 0)]
  have hD := h W.derivative (((natDegree_derivative_le W).trans (Nat.sub_le _ _)).trans_lt hW)
  have hpt : ∀ t : ℝ, (W.derivative.eval t + z * W.eval t) * W.derivative.eval t =
      W.derivative.eval t ^ 2 + z * (W.eval t * W.derivative.eval t) := fun t ↦ by ring
  rw [dgHeatForm_apply, intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t ↦ W.derivative.eval t ^ 2).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t ↦
        z * (W.eval t * W.derivative.eval t)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_eval_mul_eval_derivative, h0, h1] at hD
  have hD' : W.derivative = 0 := by
    by_contra hne
    obtain ⟨c, hc, hWc⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, W.derivative.eval c ≠ 0 := by
      by_contra! hall
      exact hne (W.derivative.eq_zero_of_infinite_isRoot
        ((Set.Icc_infinite zero_lt_one).mono fun t ht ↦ hall t ht))
    have hpos : 0 < ∫ t in (0 : ℝ)..1, W.derivative.eval t ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun _ _ ↦ sq_nonneg _)
        ⟨c, hc, by positivity⟩
    linarith
  rw [eq_C_of_derivative_eq_zero hD', coeff_zero_eq_eval_zero, h0, C_0]

/-- For `0 ≤ s ≤ z`, solutions of the dG variational equation with the same right-hand side
have no larger squared integral norm at parameter `z` than at parameter `s`. -/
theorem integral_sq_eval_le_of_forall_dgHeatForm_eq {q : ℕ} {s z : ℝ}
    (hs : 0 ≤ s) (hsz : s ≤ z)
    {W D : ℝ[X]} (hW : W.natDegree < q) (hD : D.natDegree < q)
    (h : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z W p = dgHeatForm s D p) :
    (∫ t in (0 : ℝ)..1, W.eval t ^ 2) ≤ ∫ t in (0 : ℝ)..1, D.eval t ^ 2 := by
  rcases eq_or_lt_of_le hsz with hz | hz
  · subst z
    have heq : W = D := sub_eq_zero.1 (eq_zero_of_forall_dgHeatForm_eq_zero hs
      ((natDegree_sub_le W D).trans_lt (max_lt hW hD)) fun p hp ↦ by
        rw [map_sub, LinearMap.sub_apply, h p hp, sub_self])
    rw [heq]
  let E := W - D
  have hE : E.natDegree < q := (natDegree_sub_le W D).trans_lt (max_lt hW hD)
  have hB : dgHeatForm z E E = -((z - s) * ∫ t in (0 : ℝ)..1, D.eval t * E.eval t) := by
    calc
      dgHeatForm z E E = dgHeatForm z W E - dgHeatForm z D E := by
        simp only [E, map_sub, LinearMap.sub_apply]
        ring
      _ = _ := by
        rw [h E hE, dgHeatForm_eq_add_sub_mul_integral z s D E]
        ring
  rw [dgHeatForm_self] at hB
  have hnon := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) zero_le_one
    (f := fun t ↦ E.eval t ^ 2) (fun _ _ ↦ sq_nonneg _)
  have hmass : (∫ t in (0 : ℝ)..1, E.eval t ^ 2) +
      (∫ t in (0 : ℝ)..1, D.eval t * E.eval t) ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (sub_pos.2 hz)
    nlinarith only [hB, sq_nonneg (E.eval 1), sq_nonneg (E.eval 0), mul_nonneg hs hnon]
  have hsq : (∫ t in (0 : ℝ)..1, W.eval t ^ 2) =
      (∫ t in (0 : ℝ)..1, E.eval t ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, D.eval t * E.eval t) +
        (∫ t in (0 : ℝ)..1, D.eval t ^ 2) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (E.eval t ^ 2 + 2 * (D.eval t * E.eval t)) + D.eval t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [E, eval_sub]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul]
  linarith

/-- Young's inequality `∫₀¹ d W ≤ ∫₀¹ d² + (1/4) ∫₀¹ W²` for an `L²(0,1)` function `d` and a
polynomial `W`. -/
private theorem integral_mul_eval_le_integral_sq_add {d : ℝ → ℝ}
    (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1))) (W : ℝ[X]) :
    ∫ t in (0 : ℝ)..1, d t * W.eval t ≤
      (∫ t in (0 : ℝ)..1, d t ^ 2) + 1 / 4 * ∫ t in (0 : ℝ)..1, W.eval t ^ 2 := by
  have hWlp := W.continuous.memLp_restrict_Ioc (μ := volume) (a := 0) (b := 1) (p := 2)
  have hYoung := integral_mul_inner_le (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (w := fun _ ↦ (1 : ℝ)) (G := W.eval) (η := d) (fun _ ↦ zero_le_one)
    (by simpa only [one_mul] using MemLp.integrable_norm_pow' (p := 2) hd)
    (by simpa only [one_mul] using MemLp.integrable_norm_pow' (p := 2) hWlp) two_pos
  simp only [one_mul, Real.norm_eq_abs, sq_abs, Real.inner_apply, mul_comm (W.eval _),
    ← intervalIntegral.integral_of_le zero_le_one] at hYoung
  convert hYoung using 2 <;> norm_num

/-- **`L²` stability of the dG step with a load.** For `z ≥ 0`, an `L²(0,1)` function `d` and
`W` of degree at most `m` with `B(W, p) = x p(0) + z ∫₀¹ d p` for every `p` of degree at most
`m`, the squared integral norm of `W` is at most `6 x² + 4 ∫₀¹ d²`, uniformly in `z`. -/
theorem integral_sq_eval_le_of_forall_dgHeatForm_eq_load {m : ℕ} {z x : ℝ} (hz : 0 ≤ z)
    {W : ℝ[X]} (hW : W ∈ degreeLT ℝ (m + 1)) {d : ℝ → ℝ}
    (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (h : ∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z W p = x * p.eval 0 + z * ∫ t in (0 : ℝ)..1, d t * p.eval t) :
    ∫ t in (0 : ℝ)..1, W.eval t ^ 2 ≤ 6 * x ^ 2 + 4 * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  -- Subtracting the constant `x` leaves the load `z (d - x)` and no incoming value.
  set V := W - C x
  have hC : C x ∈ degreeLT ℝ (m + 1) :=
    mem_degreeLT.2 ((degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos m))
  have hV : V ∈ degreeLT ℝ (m + 1) := Submodule.sub_mem _ hW hC
  have hVform (p : ℝ[X]) (hp : p ∈ degreeLT ℝ (m + 1)) : dgHeatForm z V p =
      z * ((∫ t in (0 : ℝ)..1, d t * p.eval t) - x * ∫ t in (0 : ℝ)..1, p.eval t) := by
    rw [map_sub, LinearMap.sub_apply, h p hp, dgHeatForm_apply]
    simp only [derivative_C, eval_C, eval_zero, zero_add]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hd2 : 0 ≤ ∫ t in (0 : ℝ)..1, d t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hVbound : ∫ t in (0 : ℝ)..1, V.eval t ^ 2 ≤ 2 * x ^ 2 + 2 * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
    rcases hz.eq_or_lt with rfl | hzpos
    · -- For `z = 0` the shifted polynomial vanishes.
      have hV0 : V = 0 := eq_zero_of_forall_dgHeatForm_eq_zero le_rfl
        (mem_degreeLT_iff_natDegree_lt (Nat.succ_ne_zero m) |>.1 hV) fun p hp ↦ by
          rw [hVform p (mem_degreeLT_iff_natDegree_lt (Nat.succ_ne_zero m) |>.2 hp), zero_mul]
      simp only [hV0, eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        intervalIntegral.integral_zero]
      positivity
    · -- For `z > 0` the energy identity and Young's inequality bound `∫₀¹ V²`.
      have hself := hVform V hV
      rw [dgHeatForm_self] at hself
      have hdV := integral_mul_eval_le_integral_sq_add hd V
      have hxV := integral_mul_eval_le_integral_sq_add (memLp_const (μ := volume.restrict
        (Ioc (0 : ℝ) 1)) (p := 2) (-x)) V
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, one_mul, neg_sq] at hxV
      have hmass : z * (∫ t in (0 : ℝ)..1, V.eval t ^ 2) ≤
          z * ((∫ t in (0 : ℝ)..1, d t ^ 2) + x ^ 2 +
            1 / 2 * ∫ t in (0 : ℝ)..1, V.eval t ^ 2) := by
        nlinarith only [hself, sq_nonneg (V.eval 1), sq_nonneg (V.eval 0), hdV, hxV, hzpos]
      nlinarith only [le_of_mul_le_mul_left hmass hzpos]
  -- Adding back the constant: `W² ≤ 2 V² + 2 x²` pointwise.
  calc
    ∫ t in (0 : ℝ)..1, W.eval t ^ 2 ≤ ∫ t in (0 : ℝ)..1, 2 * V.eval t ^ 2 + 2 * x ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ by
          have hWt : W.eval t = V.eval t + x := by simp [V]
          rw [hWt]
          nlinarith only [sq_nonneg (V.eval t - x)]
    _ = 2 * (∫ t in (0 : ℝ)..1, V.eval t ^ 2) + 2 * x ^ 2 := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul]
      simp
    _ ≤ _ := by linarith only [hVbound]

/-- **Pointwise stability of the dG step with a load.** There is a constant `C`, depending only
on `m`, such that for `z ≥ 0`, an `L²(0,1)` function `d` and `W` of degree at most `m` with
`B(W, p) = x p(0) + z ∫₀¹ d p` for every `p` of degree at most `m`,
`W(t)² ≤ C (x² + ∫₀¹ d²)` at every `t ∈ [0, 1]`. -/
theorem exists_sq_eval_le_of_forall_dgHeatForm_eq_load (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z x : ℝ}, 0 ≤ z → ∀ W ∈ degreeLT ℝ (m + 1), ∀ {d : ℝ → ℝ},
      MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
      (∀ p ∈ degreeLT ℝ (m + 1),
        dgHeatForm z W p = x * p.eval 0 + z * ∫ t in (0 : ℝ)..1, d t * p.eval t) →
      ∀ t ∈ Icc (0 : ℝ) 1, W.eval t ^ 2 ≤ C * (x ^ 2 + ∫ s in (0 : ℝ)..1, d s ^ 2) := by
  obtain ⟨K, hK, hinv⟩ := exists_sq_eval_le_mul_integral_sq (m + 1) zero_lt_one
  refine ⟨6 * K, by positivity, ?_⟩
  intro z x hz W hW d hd h t ht
  have hd2 : 0 ≤ ∫ s in (0 : ℝ)..1, d s ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  calc
    W.eval t ^ 2 ≤ K * ∫ s in (0 : ℝ)..1, W.eval s ^ 2 := hinv W hW t ht
    _ ≤ K * (6 * x ^ 2 + 4 * ∫ s in (0 : ℝ)..1, d s ^ 2) :=
      mul_le_mul_of_nonneg_left (integral_sq_eval_le_of_forall_dgHeatForm_eq_load hz hW hd h) hK
    _ ≤ _ := by nlinarith only [hK, hd2, sq_nonneg x]

/-- The dG form induces a bijection to the dual of the degree-bounded polynomial space
for a nonnegative reaction parameter. -/
private theorem dgHeatForm_compl₁₂_bijective (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Function.Bijective ((dgHeatForm z).compl₁₂ (degreeLT ℝ q).subtype (degreeLT ℝ q).subtype) := by
  have hinj : Function.Injective
      ((dgHeatForm z).compl₁₂ (degreeLT ℝ q).subtype (degreeLT ℝ q).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro W hW
    by_cases hq : q = 0
    · subst q
      exact (degreeLTEquiv ℝ 0).injective (Subsingleton.elim _ _)
    · apply Subtype.ext
      simp only [Submodule.coe_zero]
      refine eq_zero_of_forall_dgHeatForm_eq_zero hz
        ((mem_degreeLT_iff_natDegree_lt hq).1 W.property) fun p hp ↦ ?_
      simpa only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, LinearMap.zero_apply]
        using LinearMap.congr_fun hW ⟨p, (mem_degreeLT_iff_natDegree_lt hq).2 hp⟩
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- For `z ≥ 0`, the dG form on polynomials of degree less than `q` is uniquely solvable
for every linear functional on that space. -/
theorem existsUnique_forall_dgHeatForm_eq {q : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (ℓ : Module.Dual ℝ (degreeLT ℝ q)) :
    ∃! U : degreeLT ℝ q, ∀ p : degreeLT ℝ q, dgHeatForm z U p = ℓ p := by
  simpa only [LinearMap.ext_iff, LinearMap.compl₁₂_apply, Submodule.subtype_apply] using
    (dgHeatForm_compl₁₂_bijective q hz).existsUnique ℓ

/-- For `z ≥ 0`, the adjoint dG form on polynomials of degree less than `q` is uniquely
solvable for every linear functional on that space. -/
theorem existsUnique_forall_dgHeatForm_flip_eq {q : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (ℓ : Module.Dual ℝ (degreeLT ℝ q)) :
    ∃! p : degreeLT ℝ q, ∀ U : degreeLT ℝ q, dgHeatForm z U p = ℓ U := by
  have h := LinearMap.flip_bijective_iff₁.mpr (dgHeatForm_compl₁₂_bijective q hz)
  simpa only [LinearMap.ext_iff, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
    Submodule.subtype_apply] using h.existsUnique ℓ

/-- **Unique solvability of the dG step**: for `q ≥ 1` and `z ≥ 0` there is exactly one
polynomial `U` of degree less than `q` with `∫₀¹ (U' + z U) p + (U(0) - 1) p(0) = 0` for every
`p` of degree less than `q` (Thomée, p. 205). -/
theorem existsUnique_isDGHeatStep {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 0 ≤ z) :
    ∃! U, IsDGHeatStep q z U := by
  have hq0 := Nat.ne_of_gt hq
  obtain ⟨U, hU, huniq⟩ := existsUnique_forall_dgHeatForm_eq hz
    ((leval 0).comp (degreeLT ℝ q).subtype)
  refine ⟨U, isDGHeatStep_iff_dgHeatForm.2 ⟨?_, ?_⟩, fun V hV ↦ ?_⟩
  · exact (mem_degreeLT_iff_natDegree_lt hq0).1 U.property
  · intro p hp
    exact hU ⟨p, (mem_degreeLT_iff_natDegree_lt hq0).2 hp⟩
  · obtain ⟨hVdeg, hVform⟩ := isDGHeatStep_iff_dgHeatForm.1 hV
    have hVmem := (mem_degreeLT_iff_natDegree_lt hq0).2 hVdeg
    exact congrArg Subtype.val (huniq ⟨V, hVmem⟩ fun p ↦ hVform p
      ((mem_degreeLT_iff_natDegree_lt hq0).1 p.property))

/-- **Backward Euler**: for `q = 1` the dG step is the constant `(1 + z)⁻¹`, provided
`1 + z ≠ 0` (Thomée (12.6), p. 205). -/
theorem isDGHeatStep_one {z : ℝ} (hz : 1 + z ≠ 0) : IsDGHeatStep 1 z (C (1 + z)⁻¹) := by
  rw [isDGHeatStep_iff]
  refine ⟨by simp, fun p hp ↦ ?_⟩
  rw [eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.1 hp)]
  simp only [derivative_C, eval_C, eval_zero, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp
  ring

/-- **Padé form of the `q = 2` step**: the dG step with linear polynomials has
`U(1) = (1 - z/3) / (1 + 2z/3 + z²/6)`, the subdiagonal `(2, 1)` Padé approximant of `e^{-z}`
(Thomée, p. 206). The denominator has no real zero. -/
theorem eval_one_of_isDGHeatStep_two {z : ℝ} {U : ℝ[X]} (hU : IsDGHeatStep 2 z U) :
    U.eval 1 = (1 - z / 3) / (1 + 2 * z / 3 + z ^ 2 / 6) := by
  obtain ⟨hdeg, h⟩ := isDGHeatStep_iff.1 hU
  have hU := eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hdeg)
  set a := U.coeff 0
  set b := U.coeff 1
  have h1 := h 1 (by simp)
  have h2 := h X (by simp)
  rw [hU] at h1 h2 ⊢
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
    zero_add, add_zero, eval_C, eval_add, eval_mul, eval_X, eval_one, mul_zero] at h1 h2 ⊢
  have e1 : ∫ t in (0 : ℝ)..1, b + z * (b * t + a) = b + z * a + z * b / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (b + z * a) + z * b * t) fun t _ ↦ by ring,
      intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ z * b * t).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  have e2 : ∫ t in (0 : ℝ)..1, (b + z * (b * t + a)) * t = (b + z * a) / 2 + z * b / 3 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (b + z * a) * t + z * b * t ^ 2)
        fun t _ ↦ by ring,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ ↦ (b + z * a) * t).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ z * b * t ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hD : 0 < 1 + 2 * z / 3 + z ^ 2 / 6 := by nlinarith [sq_nonneg (z + 2)]
  rw [eq_div_iff hD.ne']
  linear_combination (1 - z / 3) * h1 + z * h2

/-- **Energy identity of the dG step**: `U(1)² + U(0)² + 2z ∫₀¹ U² = 2 U(0)`
(Thomée (12.5), p. 205). -/
theorem sq_eval_one_add_sq_eval_zero_of_isDGHeatStep {q : ℕ} {z : ℝ} {U : ℝ[X]}
    (hU : IsDGHeatStep q z U) :
    U.eval 1 ^ 2 + U.eval 0 ^ 2 + 2 * z * ∫ t in (0 : ℝ)..1, U.eval t ^ 2 = 2 * U.eval 0 := by
  have h := (isDGHeatStep_iff_dgHeatForm.1 hU).2 U (isDGHeatStep_iff_dgHeatForm.1 hU).1
  rw [dgHeatForm_self] at h
  linarith

/-- **Stability of the dG step**: `|U(1)| ≤ 1` for `z ≥ 0`. -/
theorem abs_eval_one_le_of_isDGHeatStep {q : ℕ} {z : ℝ} (hz : 0 ≤ z) {U : ℝ[X]}
    (hU : IsDGHeatStep q z U) : |U.eval 1| ≤ 1 := by
  have h := sq_eval_one_add_sq_eval_zero_of_isDGHeatStep hU
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, U.eval t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [mul_nonneg hz hI, sq_nonneg (U.eval 0 - 1)]

end TauCeti
