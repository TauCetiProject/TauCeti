/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DGStep
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.Analysis.Polynomial.RadauProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.NumericalAnalysis.Parabolic.AdjointTimeStep
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedDeriv.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic

/-!
# Nodal error of discontinuous Galerkin time stepping

The right Radau projection preserves the exact solution at the right endpoint of each
step. Its defect is orthogonal to the derivative part of the DG form, including the
upwind jump. The energy estimate for the remaining error in each eigenmode then
accumulates the squared projection defects. The constant in the resulting bound
depends only on the temporal degree bound and is independent of the spatial
dimension, the operator, and its eigenvalues. The adjoint estimate gives a second
bound of order 2q - 1 in the nodal norm for degree bound q ≥ 2.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer,
  2006, Theorem 12.1, pp. 207–209, and Theorem 12.3, pp. 211–213.
-/

public section

noncomputable section

open Polynomial MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

/-- For a continuously differentiable scalar profile, the upwind derivative part of its
right Radau projection agrees with that of the profile against tests of degree at most `m`,
leaving only the reaction defect. -/
theorem dgHeatForm_rightRadauProjection {m : ℕ} (z : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (m + 1)) :
    dgHeatForm z (rightRadauProjection m u : ℝ[X]) p =
      (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + u 0 * p.eval 0 -
        z * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) * p.eval t := by
  let R : ℝ[X] := rightRadauProjection m u
  have horth := integral_deriv_sub_rightRadauProjection_mul_eval_add_eq_zero m hu hp
  have hsplit :
      (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) -
        (∫ t in (0 : ℝ)..1, (R.derivative.eval t + z * R.eval t) * p.eval t) =
        (∫ t in (0 : ℝ)..1, (deriv u t - R.derivative.eval t) * p.eval t) +
        z * ∫ t in (0 : ℝ)..1, (u t - R.eval t) * p.eval t := by
    rw [← intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [dgHeatForm_apply]
  dsimp only [R] at hsplit
  linarith

/-- The difference between a scalar dG step and the right Radau projection has load
given by the incoming error and the scaled projection defect, for a continuously
differentiable exact profile. -/
theorem dgHeatForm_sub_rightRadauProjection {m : ℕ} {z x : ℝ}
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (P : degreeLT ℝ (m + 1))
    (h : ∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (m + 1)) :
    dgHeatForm z ((P : ℝ[X]) - rightRadauProjection m u) p =
      (x - u 0) * p.eval 0 +
        z * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) * p.eval t := by
  simp only [map_sub, LinearMap.sub_apply, h p hp, dgHeatForm_rightRadauProjection z hu hp]
  ring

/-- For a continuously differentiable exact scalar profile, one DG step bounds the
squared right-endpoint error by the previous squared nodal error plus the scaled
squared integral norm of the right Radau projection defect. The scaled reaction
coefficient `z` is nonnegative. -/
theorem sq_eval_one_sub_le_of_dgHeatForm {m : ℕ} {z x : ℝ} (hz : 0 ≤ z)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (P : degreeLT ℝ (m + 1))
    (h : ∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) :
    ((P : ℝ[X]).eval 1 - u 1) ^ 2 ≤ (x - u 0) ^ 2 +
      z * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 := by
  let R : degreeLT ℝ (m + 1) := rightRadauProjection m u
  let W : ℝ[X] := (P : ℝ[X]) - R
  have hW : W ∈ degreeLT ℝ (m + 1) := Submodule.sub_mem _ P.property R.property
  have heq : dgHeatForm z W W =
      (x - u 0) * W.eval 0 + z * ∫ t in (0 : ℝ)..1, (u t - (R : ℝ[X]).eval t) * W.eval t := by
    simpa only [W, R] using dgHeatForm_sub_rightRadauProjection hu P h hW
  rw [dgHeatForm_self] at heq
  have hI : 2 * (∫ t in (0 : ℝ)..1, (u t - (R : ℝ[X]).eval t) * W.eval t) ≤
      (∫ t in (0 : ℝ)..1, (u t - (R : ℝ[X]).eval t) ^ 2) +
        ∫ t in (0 : ℝ)..1, W.eval t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t _
    nlinarith [sq_nonneg (u t - (R : ℝ[X]).eval t - W.eval t)]
  have hI' := mul_le_mul_of_nonneg_left hI hz
  have hbound : W.eval 1 ^ 2 ≤ (x - u 0) ^ 2 +
      z * ∫ t in (0 : ℝ)..1, (u t - (R : ℝ[X]).eval t) ^ 2 := by
    have hpos := mul_nonneg hz (intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      (f := fun t ↦ W.eval t ^ 2) fun t _ ↦ sq_nonneg _)
    nlinarith only [heq, hI', hpos, sq_nonneg (W.eval 0 - (x - u 0))]
  simpa [W, R] using hbound

/-- For a continuously differentiable exact scalar profile and nonnegative scaled reaction
coefficient, one dG step of degree at most m, where m is positive, bounds the squared outgoing
error by the squared incoming error plus 8 z^(2m+1) times the squared integral Radau defect. -/
theorem sq_eval_one_sub_le_of_dgHeatForm_superconvergence {m : ℕ} (hm : 0 < m)
    {z x : ℝ} (hz : 0 ≤ z)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (P : degreeLT ℝ (m + 1))
    (h : ∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) :
    ((P : ℝ[X]).eval 1 - u 1) ^ 2 ≤ (x - u 0) ^ 2 +
      8 * z ^ (2 * m + 1) * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2
      := by
  rcases eq_or_lt_of_le hz with rfl | hz'
  · simpa using sq_eval_one_sub_le_of_dgHeatForm hz hu P h
  by_cases hz₁ : z ≤ 1
  · have hstep := sq_eval_one_le_of_dgHeatForm_eq_orthogonal hm hz' hz₁
      (P - rightRadauProjection m u)
      ((hu.continuous.sub (rightRadauProjection m u : ℝ[X]).continuous).memLp_restrict_Ioc
        (p := 2))
      (fun p hp ↦ integral_sub_rightRadauProjection_mul_eval_eq_zero m
        (hu.continuous.intervalIntegrable 0 1) hp)
      (fun p ↦ by
        simpa only [Submodule.coe_sub, Pi.sub_apply] using
          dgHeatForm_sub_rightRadauProjection hu P h p.property)
    simpa only [Submodule.coe_sub, eval_sub, eval_one_rightRadauProjection, Pi.sub_apply]
      using hstep
  · have hweight : z ≤ 8 * z ^ (2 * m + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact le_mul_of_one_le_left hz
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (le_of_not_ge hz₁)))
    exact (sq_eval_one_sub_le_of_dgHeatForm hz hu P h).trans (by
      gcongr
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

/-- A scalar reference step increases the squared error by at most the specified
multiple of the squared integral Radau defect. -/
private def IsDGReferenceErrorBound (m r : ℕ) (B : ℝ) : Prop :=
  ∀ {z x : ℝ}, 0 ≤ z → ∀ {u : ℝ → ℝ}, ContDiff ℝ 1 u → ∀ P : degreeLT ℝ (m + 1),
    (∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) →
    ((P : ℝ[X]).eval 1 - u 1) ^ 2 ≤ (x - u 0) ^ 2 +
      B * z ^ (r + 1) * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2

private theorem isDGReferenceErrorBound_zero (m : ℕ) : IsDGReferenceErrorBound m 0 1 := by
  intro z x hz u hu P h
  simpa only [zero_add, pow_one, one_mul] using sq_eval_one_sub_le_of_dgHeatForm hz hu P h

section ModeError

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {A : S →L[ℝ] S} {k lam : ℝ} {ψ x : S} {g : ℝ → S} {m : ℕ} {c : Fin (m + 1) → S}

private theorem IsDGStep.sq_inner_sub_le_of_reference {r : ℕ} {B : ℝ}
    (hc : IsDGStep A k g x c) (hbound : IsDGReferenceErrorBound m r B)
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) (hz : 0 ≤ k * lam)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t + (k * lam) * u t = k * ⟪ψ, g t⟫_ℝ) :
    (⟪ψ, dgPoly c 1⟫_ℝ - u 1) ^ 2 ≤ (⟪ψ, x⟫_ℝ - u 0) ^ 2 +
      B * (k * lam) ^ (r + 1) *
        ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 := by
  have h := hbound hz hu
    ((degreeLTEquiv ℝ (m + 1)).symm (fun i ↦ ⟪ψ, c i⟫_ℝ))
    (fun p hp ↦ by
      rw [hc.dgHeatForm_inner hmode hp, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [heq t ht]
      ring)
  rw [eval_eq_sum_degreeLTEquiv (Subtype.prop _), LinearEquiv.apply_symm_apply] at h
  simpa only [one_pow, mul_one, dgPoly_apply_one, inner_sum] using h

/-- In a left eigenmode with nonnegative scaled eigenvalue, the scalar error at the
right endpoint of a DG step is bounded by the squared incoming error and the
scaled squared integral norm of the right Radau defect of the exact scalar profile. -/
theorem IsDGStep.sq_inner_sub_le (hc : IsDGStep A k g x c)
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) (hz : 0 ≤ k * lam)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t + (k * lam) * u t = k * ⟪ψ, g t⟫_ℝ) :
    (⟪ψ, dgPoly c 1⟫_ℝ - u 1) ^ 2 ≤ (⟪ψ, x⟫_ℝ - u 0) ^ 2 +
      (k * lam) * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 := by
  simpa only [zero_add, pow_one, one_mul] using
    hc.sq_inner_sub_le_of_reference (isDGReferenceErrorBound_zero m) hmode hz hu heq

end ModeError

private theorem exists_dgStep_sq_inner_error_le_of_reference (m r : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hbound : IsDGReferenceErrorBound m r B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S) (ψ : S) (lam : ℝ), 0 ≤ lam →
      (∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) →
      ∀ a k : ℝ, 0 < k → ∀ (f : ℝ → S) (u : ℝ → ℝ), ContDiff ℝ (m + 1 : ℕ) u →
        (∀ t ∈ Icc a (a + k), deriv u t + lam * u t = ⟪ψ, f t⟫_ℝ) →
        ∀ (x : S) (c : Fin (m + 1) → S),
          IsDGStep A k (fun t ↦ f (a + k * t)) x c →
          (⟪ψ, dgPoly c 1⟫_ℝ - u (a + k)) ^ 2 ≤ (⟪ψ, x⟫_ℝ - u a) ^ 2 +
            C * k ^ (2 * (m + 1) + r) * lam ^ (r + 1) *
              ∫ t in a..(a + k), (iteratedDeriv (m + 1) u t) ^ 2 := by
  obtain ⟨C, hC, hproj⟩ := exists_integral_sq_sub_rightRadauProjection_le m
  refine ⟨B * C, mul_nonneg hB hC, fun S _ _ A ψ lam hlam hmode a k hk f u hu heq x c hc ↦ ?_⟩
  let v := fun t : ℝ ↦ u (a + k * t)
  have hv : ContDiff ℝ (m + 1 : ℕ) v := hu.comp (by fun_prop)
  have hv' : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.succ_pos m)
  have heq' : ∀ t ∈ Icc (0 : ℝ) 1, deriv v t + (k * lam) * v t =
      k * ⟪ψ, f (a + k * t)⟫_ℝ := by
    intro t ht
    have hda : HasDerivAt (fun s : ℝ ↦ a + k * s) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add a
    have hud := ((hu.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) (a + k * t)).hasDerivAt
    have hd := (hud.comp t hda).deriv
    simp only [Function.comp_def] at hd
    have hmem : a + k * t ∈ Icc a (a + k) := by
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    dsimp only [v]
    rw [hd, ← heq _ hmem]
    ring
  have h := hc.sq_inner_sub_le_of_reference hbound hmode (mul_nonneg hk.le hlam) hv' heq'
  have hp := mul_le_mul_of_nonneg_left (hproj v hv)
    (mul_nonneg hB (pow_nonneg (mul_nonneg hk.le hlam) (r + 1)))
  have hs := mul_integral_norm_iteratedDeriv_comp_add_mul_sq (m + 1) hu a k 0 1
  simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, mul_one] at hs
  have hsc : B * (k * lam) ^ (r + 1) *
      (C * ∫ t in (0 : ℝ)..1, (iteratedDeriv (m + 1) v t) ^ 2) =
      (B * C) * k ^ (2 * (m + 1) + r) * lam ^ (r + 1) *
        ∫ t in a..(a + k), (iteratedDeriv (m + 1) u t) ^ 2 := by
    calc
      _ = B * C * k ^ r * lam ^ (r + 1) *
          (k * ∫ t in (0 : ℝ)..1, (iteratedDeriv (m + 1) v t) ^ 2) := by
        simp only [mul_pow, pow_succ k]
        ring
      _ = _ := by
        rw [hs]
        simp only [pow_add]
        ring
  have hfinal := h.trans (add_le_add le_rfl hp)
  rw [hsc] at hfinal
  simpa [v] using hfinal

/-- For DG degree bound `m + 1`, a positive step length and a nonnegative left
eigenvalue, the squared error in that eigenmode at the end of one physical-time
step is bounded by the incoming squared error plus a multiple of the integral
of the squared `(m + 1)`st derivative of the exact scalar profile of class `C^(m + 1)`.
The constant depends only on `m`. -/
theorem exists_dgStep_sq_inner_error_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S) (ψ : S) (lam : ℝ), 0 ≤ lam →
      (∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) →
      ∀ a k : ℝ, 0 < k → ∀ (f : ℝ → S) (u : ℝ → ℝ), ContDiff ℝ (m + 1 : ℕ) u →
        (∀ t ∈ Icc a (a + k), deriv u t + lam * u t = ⟪ψ, f t⟫_ℝ) →
        ∀ (x : S) (c : Fin (m + 1) → S),
          IsDGStep A k (fun t ↦ f (a + k * t)) x c →
          (⟪ψ, dgPoly c 1⟫_ℝ - u (a + k)) ^ 2 ≤ (⟪ψ, x⟫_ℝ - u a) ^ 2 +
            C * k ^ (2 * (m + 1)) * lam *
              ∫ t in a..(a + k), (iteratedDeriv (m + 1) u t) ^ 2 := by
  simpa only [add_zero, zero_add, pow_one] using
    exists_dgStep_sq_inner_error_le_of_reference m 0 zero_le_one (isDGReferenceErrorBound_zero m)

private theorem exists_dgNodal_sq_inner_error_le_of_reference (m r : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hbound : IsDGReferenceErrorBound m r B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S) (ψ : S) (lam : ℝ), 0 ≤ lam →
      (∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) →
      ∀ k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ (m + 1 : ℕ) u →
      (∀ t, 0 ≤ t → deriv u t + A (u t) = f t) →
      ∀ (x : S) (c : ℕ → Fin (m + 1) → S), IsDGSolution A k f x c → ∀ N : ℕ,
        ⟪ψ, dgNodal x c N - u (N * k)⟫_ℝ ^ 2 ≤ ⟪ψ, x - u 0⟫_ℝ ^ 2 +
          C * k ^ (2 * (m + 1) + r) * lam ^ (r + 1) * ∫ t in (0 : ℝ)..(N * k),
            ⟪ψ, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2 := by
  obtain ⟨C, hC, hstep⟩ := exists_dgStep_sq_inner_error_le_of_reference m r hB hbound
  refine ⟨C, hC, fun S _ _ A ψ lam hlam hmode k hk f u hu heq x c hc N ↦ ?_⟩
  let w := fun t : ℝ ↦ ⟪ψ, u t⟫_ℝ
  have hw : ContDiff ℝ (m + 1 : ℕ) w := by
    simpa only [w, Function.comp_def, innerSL_apply_apply] using (innerSL ℝ ψ).contDiff.comp hu
  have hder (j : ℕ) (hj : j ≤ m + 1) (t : ℝ) :
      iteratedDeriv j w t = ⟪ψ, iteratedDeriv j u t⟫_ℝ := by
    simpa only [w, Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ ψ).iteratedDeriv_comp_left hu.contDiffAt (i := j) (by exact_mod_cast hj)
  have heq' : ∀ t, 0 ≤ t → deriv w t + lam * w t = ⟪ψ, f t⟫_ℝ := by
    intro t ht
    have hd := hder 1 (Nat.succ_pos m) t
    simp only [iteratedDeriv_one] at hd
    rw [hd]
    simp only [w]
    rw [← hmode, ← inner_add_right, heq t ht]
  have hbound (n : ℕ) :
      (⟪ψ, dgNodal x c n⟫_ℝ - w (n * k)) ^ 2 ≤ (⟪ψ, x⟫_ℝ - w 0) ^ 2 +
        C * k ^ (2 * (m + 1) + r) * lam ^ (r + 1) * ∫ t in (0 : ℝ)..(n * k),
          (iteratedDeriv (m + 1) w t) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc' : IsDGStep A k (fun t ↦ f ((n : ℝ) * k + k * t)) (dgNodal x c n) (c n) := by
        simpa [add_mul, mul_comm k] using (isDGSolution_iff.1 hc) n
      have hs := hstep S A ψ lam hlam hmode (n * k) k hk f w hw
        (fun t ht ↦ heq' t (le_trans (by positivity) ht.1)) (dgNodal x c n) (c n) hc'
      have hcont := (hw.continuous_iteratedDeriv' (m + 1)).pow 2
      have hI := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 (n * k)) (hcont.intervalIntegrable (n * k) (n * k + k))
      simp only [Pi.pow_apply] at hI
      simp only [Nat.cast_succ, add_mul, one_mul, dgNodal_succ]
      calc
        _ ≤ _ := hs
        _ ≤ (⟪ψ, x⟫_ℝ - w 0) ^ 2 +
            C * k ^ (2 * (m + 1) + r) * lam ^ (r + 1) * (∫ t in (0 : ℝ)..(n * k),
              (iteratedDeriv (m + 1) w t) ^ 2) +
            C * k ^ (2 * (m + 1) + r) * lam ^ (r + 1) * (∫ t in (n * k)..(n * k + k),
              (iteratedDeriv (m + 1) w t) ^ 2) := add_le_add ih le_rfl
        _ = _ := by rw [add_assoc, ← mul_add, hI]
  simpa only [hder (m + 1) le_rfl, w, inner_sub_right] using hbound N

/-- For DG degree bound `m + 1`, positive step length and a nonnegative left
eigenvalue, the squared nodal error in that eigenmode is bounded by the squared
initial error plus a constant times `k^(2(m+1))`, the eigenvalue and the integral
of the squared `(m+1)`st derivative of the exact solution of class `C^(m+1)` in that mode.
The constant depends only on `m`. -/
theorem exists_dgNodal_sq_inner_error_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S) (ψ : S) (lam : ℝ), 0 ≤ lam →
      (∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) →
      ∀ k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ (m + 1 : ℕ) u →
      (∀ t, 0 ≤ t → deriv u t + A (u t) = f t) →
      ∀ (x : S) (c : ℕ → Fin (m + 1) → S), IsDGSolution A k f x c → ∀ N : ℕ,
        ⟪ψ, dgNodal x c N - u (N * k)⟫_ℝ ^ 2 ≤ ⟪ψ, x - u 0⟫_ℝ ^ 2 +
          C * k ^ (2 * (m + 1)) * lam * ∫ t in (0 : ℝ)..(N * k),
            ⟪ψ, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2 := by
  simpa only [add_zero, zero_add, pow_one] using
    exists_dgNodal_sq_inner_error_le_of_reference m 0 zero_le_one (isDGReferenceErrorBound_zero m)

private theorem exists_dg_error_sq_le_of_reference (m r : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hbound : IsDGReferenceErrorBound m r B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] (A : S →L[ℝ] S), (A : S →ₗ[ℝ] S).IsSymmetric →
      (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) → ∀ k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ (m + 1 : ℕ) u →
      (∀ t, 0 ≤ t → deriv u t + A (u t) = f t) → ∀ c : ℕ → Fin (m + 1) → S,
      IsDGSolution A k f (u 0) c → ∀ N : ℕ,
        ‖dgNodal (u 0) c N - u (N * k)‖ ^ 2 ≤
          C * k ^ (2 * (m + 1) + r) * ∫ t in (0 : ℝ)..(N * k),
            ⟪(A ^ (r + 1)) (iteratedDeriv (m + 1) u t), iteratedDeriv (m + 1) u t⟫_ℝ := by
  obtain ⟨C, hC, hnodal⟩ := exists_dgNodal_sq_inner_error_le_of_reference m r hB hbound
  refine ⟨C, hC, fun S _ _ _ A hA hpos k hk f u hu heq c hc N ↦ ?_⟩
  let b := hA.eigenvectorBasis (n := Module.finrank ℝ S) rfl
  let lam := hA.eigenvalues (n := Module.finrank ℝ S) rfl
  have hmode (i : Fin (Module.finrank ℝ S)) (y : S) :
      ⟪b i, A y⟫_ℝ = lam i * ⟪b i, y⟫_ℝ := by
    rw [← hA.apply_clm]
    have he := hA.apply_eigenvectorBasis (n := Module.finrank ℝ S) rfl i
    simp [b, lam, ← ContinuousLinearMap.coe_coe A, he, real_inner_smul_left]
  have hlam (i : Fin (Module.finrank ℝ S)) : 0 ≤ lam i :=
    eigenvalue_nonneg_of_nonneg (hA.hasEigenvalue_eigenvalues rfl i) (fun x ↦ by
      simpa [real_inner_comm x] using hpos x)
  have hmodeBound (i : Fin (Module.finrank ℝ S)) :
      ⟪b i, dgNodal (u 0) c N - u (N * k)⟫_ℝ ^ 2 ≤
        C * k ^ (2 * (m + 1) + r) * lam i ^ (r + 1) * ∫ t in (0 : ℝ)..(N * k),
          ⟪b i, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2 := by
    simpa using hnodal S A (b i) (lam i) (hlam i) (hmode i) k hk f u hu heq (u 0) c hc N
  have hp (i : Fin (Module.finrank ℝ S)) : (A ^ (r + 1) : S →L[ℝ] S) (b i) =
      (lam i ^ (r + 1)) • b i := by
    rw [← ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_pow]
    exact (hA.hasEigenvector_eigenvectorBasis rfl i).pow_apply (r + 1)
  rw [← b.sum_sq_inner_right]
  calc
    _ ≤ ∑ i, C * k ^ (2 * (m + 1) + r) * lam i ^ (r + 1) * ∫ t in (0 : ℝ)..(N * k),
          ⟪b i, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hmodeBound i
    _ = _ := by
      simp_rw [mul_assoc (C * k ^ (2 * (m + 1) + r))]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ by
        apply Continuous.intervalIntegrable
        fun_prop)]
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [RCLike.re_to_real, OrthonormalBasis.repr_apply_apply, RCLike.ofReal_real_eq_id,
        id_eq, Real.norm_eq_abs, sq_abs, ContinuousLinearMap.coe_coe] using
        (LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (A ^ (r + 1) : S →L[ℝ] S)
          b (μ := fun i ↦ lam i ^ (r + 1)) hp (iteratedDeriv (m + 1) u t)).symm

/-- Global squared nodal error estimate for the discontinuous Galerkin time discretization
of `u' + A u = f` with positive degree bound `q` and positive uniform step length `k`.
For a `C^q` exact solution and a symmetric positive semidefinite operator on a
finite-dimensional real inner product space, with the DG solution initialized at the
exact initial value, the bound is of order `k^(2q)` times
the integrated energy of the `q`th time derivative. The constant depends only on
`q`, not on the operator or the dimension. -/
theorem exists_dg_error_sq_le (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] (A : S →L[ℝ] S), (A : S →ₗ[ℝ] S).IsSymmetric →
      (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) → ∀ k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ q u →
      (∀ t, 0 ≤ t → deriv u t + A (u t) = f t) → ∀ c : ℕ → Fin q → S,
      IsDGSolution A k f (u 0) c → ∀ N : ℕ,
        ‖dgNodal (u 0) c N - u (N * k)‖ ^ 2 ≤
          C * k ^ (2 * q) * ∫ t in (0 : ℝ)..(N * k),
            ⟪A (iteratedDeriv q u t), iteratedDeriv q u t⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simpa only [add_zero, zero_add, pow_one] using
    exists_dg_error_sq_le_of_reference m 0 zero_le_one (isDGReferenceErrorBound_zero m)

/-- Nodal superconvergence for discontinuous Galerkin time stepping with degree bound q ≥ 2
and positive uniform step size k. For a C^q exact solution with matching initial data
and a symmetric positive semidefinite operator A on a finite-dimensional real inner product
space, the squared nodal error is bounded by C k^(4q-2) times the integrated quadratic form of
A^(2q-1) on the qth derivative. The nonnegative constant C depends only on q. -/
theorem exists_dg_nodal_superconvergence (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] (A : S →L[ℝ] S), (A : S →ₗ[ℝ] S).IsSymmetric →
      (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) → ∀ k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ q u →
      (∀ t, 0 ≤ t → deriv u t + A (u t) = f t) → ∀ c : ℕ → Fin q → S,
      IsDGSolution A k f (u 0) c → ∀ N : ℕ,
        ‖dgNodal (u 0) c N - u (N * k)‖ ^ 2 ≤
          C * k ^ (4 * q - 2) * ∫ t in (0 : ℝ)..(N * k),
            ⟪(A ^ (2 * q - 1)) (iteratedDeriv q u t), iteratedDeriv q u t⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have href : IsDGReferenceErrorBound m (2 * m) 8 := by
    intro z x hz u hu P h
    exact sq_eval_one_sub_le_of_dgHeatForm_superconvergence (by omega) hz hu P h
  have htime : 4 * (m + 1) - 2 = 2 * (m + 1) + 2 * m := by omega
  have hspace : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  simpa only [htime, hspace] using exists_dg_error_sq_le_of_reference m (2 * m) (by norm_num) href

end TauCeti
