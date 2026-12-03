/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# The scalar discontinuous Galerkin time step

One step of the discontinuous Galerkin (dG) method of degree less than `q` for the scalar test
equation `u' + λ u = 0`, from the value `1` on an interval of length `k` and rescaled to `[0, 1]`
with `z = kλ`, is a polynomial `U` of degree less than `q` with

`∫₀¹ (U' + z U) p + (U(0) - 1) p(0) = 0` for every polynomial `p` of degree less than `q`

(Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., (12.4), p. 204). The
value `U(1)` is the amplification factor of the scheme.

## Main definitions

* `TauCeti.IsDGHeatStep q z U`: `U` is the dG step of degree less than `q` with parameter `z`.
* `TauCeti.dgHeatForm z`: the upwind bilinear form `∫₀¹ (U' + z U) p + U(0) p(0)` of the step.

## Main results

* `TauCeti.dgHeatForm_self`: the energy identity
  `B(W, W) = (W(1)² + W(0)²) / 2 + z ∫₀¹ W²` (Thomée (12.5), p. 205).
* `TauCeti.existsUnique_isDGHeatStep`: for `q ≥ 1` and `z ≥ 0` the step exists and is unique.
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

open Polynomial

/-- One discontinuous-Galerkin step of degree less than `q` for `u' + z u = 0` on the unit
interval, from the value `1`: `U` has degree less than `q` and
`∫₀¹ (U' + z U) p + (U(0) - 1) p(0) = 0` for every polynomial `p` of degree less than `q`. -/
@[expose] def IsDGHeatStep (q : ℕ) (z : ℝ) (U : ℝ[X]) : Prop :=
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
  Iff.rfl

/-- The polynomial integrand `(U' + z U) p` of the dG step is interval integrable. -/
theorem intervalIntegrable_dgHeat (z : ℝ) (U p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (U.derivative.eval t + z * U.eval t) * p.eval t)
      MeasureTheory.volume a b :=
  (by fun_prop : Continuous fun t ↦ (U.derivative.eval t + z * U.eval t) * p.eval t)
    |>.intervalIntegrable a b

/-- The upwind bilinear form `B(U, p) = ∫₀¹ (U' + z U) p + U(0) p(0)` of the scalar
discontinuous-Galerkin step on `[0, 1]`. -/
@[expose] def dgHeatForm (z : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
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
  rfl

/-- `U` is a dG step exactly when it has degree less than `q` and `B(U, p) = p(0)` for every
`p` of degree less than `q`. -/
theorem isDGHeatStep_iff_dgHeatForm {q : ℕ} {z : ℝ} {U : ℝ[X]} :
    IsDGHeatStep q z U ↔
      U.natDegree < q ∧ ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z U p = p.eval 0 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [dgHeatForm_apply]
  constructor <;> intro h <;> linarith

/-- `∫ₐᵇ W W' = (W(b)² - W(a)²) / 2` for a real polynomial `W`. -/
theorem integral_eval_mul_eval_derivative (W : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, W.eval t * W.derivative.eval t = (W.eval b ^ 2 - W.eval a ^ 2) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ W.eval t ^ 2 / 2)
    (fun x _ ↦ by convert ((W.hasDerivAt x).pow 2).div_const 2 using 1; ring)
    ((by fun_prop : Continuous fun t ↦ W.eval t * W.derivative.eval t).intervalIntegrable a b)]
  ring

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

/-- **Unique solvability of the dG step**: for `q ≥ 1` and `z ≥ 0` there is exactly one
polynomial `U` of degree less than `q` with `∫₀¹ (U' + z U) p + (U(0) - 1) p(0) = 0` for every
`p` of degree less than `q` (Thomée, p. 205). -/
theorem existsUnique_isDGHeatStep {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 0 ≤ z) :
    ∃! U, IsDGHeatStep q z U := by
  have hmem : ∀ p : ℝ[X], p ∈ degreeLT ℝ q ↔ p.natDegree < q := fun p ↦ by
    rcases eq_or_ne p 0 with rfl | hp
    · simp only [Submodule.zero_mem, natDegree_zero, true_iff]
      omega
    · rw [mem_degreeLT, natDegree_lt_iff_degree_lt hp]
  have : FiniteDimensional ℝ (degreeLT ℝ q) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ q).symm
  let B : degreeLT ℝ q →ₗ[ℝ] Module.Dual ℝ (degreeLT ℝ q) :=
    (dgHeatForm z).compl₁₂ (degreeLT ℝ q).subtype (degreeLT ℝ q).subtype
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun W hW ↦ Subtype.ext (eq_zero_of_forall_dgHeatForm_eq_zero hz ((hmem _).1 W.property)
      fun p hp ↦ LinearMap.congr_fun hW ⟨p, (hmem p).2 hp⟩)
  obtain ⟨U, hU⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj ((leval 0).comp (degreeLT ℝ q).subtype)
  have hstep : IsDGHeatStep q z U := isDGHeatStep_iff_dgHeatForm.2
    ⟨(hmem _).1 U.property, fun p hp ↦ LinearMap.congr_fun hU ⟨p, (hmem p).2 hp⟩⟩
  refine ⟨U, hstep, fun V hV ↦ ?_⟩
  rw [isDGHeatStep_iff_dgHeatForm] at hstep hV
  refine sub_eq_zero.1 (eq_zero_of_forall_dgHeatForm_eq_zero hz
    ((natDegree_sub_le V U).trans_lt (max_lt hV.1 hstep.1)) fun p hp ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, hV.2 p hp, hstep.2 p hp, sub_self]

/-- **Backward Euler**: for `q = 1` the dG step is the constant `(1 + z)⁻¹`, provided
`1 + z ≠ 0` (Thomée (12.6), p. 205). -/
theorem isDGHeatStep_one {z : ℝ} (hz : 1 + z ≠ 0) : IsDGHeatStep 1 z (C (1 + z)⁻¹) := by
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
  obtain ⟨hdeg, h⟩ := hU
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
