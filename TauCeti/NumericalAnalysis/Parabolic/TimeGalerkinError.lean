/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DGStep
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.Analysis.Polynomial.RadauProjection
import TauCeti.NumericalAnalysis.Parabolic.AdjointTimeStep
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedDeriv.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Error of discontinuous Galerkin time stepping

The right Radau projection preserves the exact solution at the right endpoint of each
step. Its defect is orthogonal to the derivative part of the DG form, including the
upwind jump. The energy estimate for the remaining error in each eigenmode then
accumulates the squared projection defects. The constant in the resulting bound
depends only on the temporal degree bound and is independent of the spatial
dimension, the operator, and its eigenvalues. The adjoint estimate gives a second
bound of order `2q - 1` in the nodal norm for degree bound `q ≥ 2`.

Between the nodes, the difference of the DG step and the right Radau projection solves a
DG step whose load is the incoming nodal error and the scaled projection defect. Its values
are bounded, uniformly in the scaled eigenvalue, by those data
(`TauCeti.exists_sq_eval_le_of_forall_dgHeatForm_eq_load`), so on each step the error is
bounded by `C` times the sum of the incoming nodal error and `k^q` times a bound for the `q`th
derivative of the exact solution there (`TauCeti.exists_norm_dgPoly_sub_le`).

## Main results

* `TauCeti.exists_dg_error_sq_le`: the squared nodal error is of order `k^(2q)`.
* `TauCeti.exists_dg_nodal_superconvergence`: the squared nodal error is of order `k^(4q-2)`,
  for `q ≥ 2`.
* `TauCeti.exists_norm_dgPoly_sub_sq_le`: the squared error at every point of one step, in
  terms of the incoming error and the integral of the squared `q`th derivative.
* `TauCeti.exists_norm_dgPoly_sub_le`: the error at every point of one step,
  `C (‖x - u(a)‖ + k^q M)`, where `M` bounds the `q`th derivative on the step.
* `TauCeti.exists_norm_dgPoly_sub_le_of_isDGSolution`: the error between the nodes of a DG
  solution, `C (‖U^n - u(nk)‖ + k^q M)` on the `n`th step.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer,
  2006, Theorem 12.1, pp. 207–209, Theorem 12.2, p. 209, and Theorem 12.3, pp. 211–213.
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
squared right-endpoint error by the previous squared nodal error plus `z` times
the squared integral norm of the right Radau projection defect. The scaled
reaction coefficient `z` is nonnegative. -/
theorem sq_eval_one_sub_le_of_dgHeatForm {m : ℕ} {z x : ℝ} (hz : 0 ≤ z)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (P : degreeLT ℝ (m + 1))
    (h : ∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) :
    ((P : ℝ[X]).eval 1 - u 1) ^ 2 ≤ (x - u 0) ^ 2 +
      z * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 := by
  have hstep := sq_eval_one_le_of_dgHeatForm_self_eq hz
    ((P : ℝ[X]) - rightRadauProjection m u)
    ((hu.continuous.sub (rightRadauProjection m u : ℝ[X]).continuous).memLp_restrict_Ioc
      (p := 2))
    (dgHeatForm_sub_rightRadauProjection hu P h
      (Submodule.sub_mem _ P.property (rightRadauProjection m u).property))
  simpa only [eval_sub, eval_one_rightRadauProjection, Pi.sub_apply] using hstep

/-- For a continuously differentiable exact scalar profile and nonnegative scaled reaction
coefficient `z`, one dG step of degree at most `m` bounds the squared outgoing error by the
squared incoming error plus `8 z^(2m+1)` times the squared integral norm of the right Radau
projection defect. -/
theorem sq_eval_one_sub_le_pow_of_dgHeatForm_eq {m : ℕ}
    {z x : ℝ} (hz : 0 ≤ z)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (P : degreeLT ℝ (m + 1))
    (h : ∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) :
    ((P : ℝ[X]).eval 1 - u 1) ^ 2 ≤ (x - u 0) ^ 2 +
      8 * z ^ (2 * m + 1) * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2
      := by
  have hstep := sq_eval_one_le_of_orthogonal_load_of_dgHeatForm_eq hz
    (P - rightRadauProjection m u)
    ((hu.continuous.sub (rightRadauProjection m u : ℝ[X]).continuous).memLp_restrict_Ioc
      (p := 2))
    (fun p hp ↦ integral_sub_rightRadauProjection_mul_eval_eq_zero m
      (hu.continuous.intervalIntegrable 0 1) hp)
    (fun p ↦ by
      simpa only [Submodule.coe_sub, Pi.sub_apply] using
        dgHeatForm_sub_rightRadauProjection hu P h p.property)
  simpa only [Submodule.coe_sub, eval_sub, eval_one_rightRadauProjection, Pi.sub_apply] using hstep

/-- For degree at most `m` and every nonnegative scaled reaction parameter `z`, a scalar
reference step for a continuously differentiable exact profile increases the squared nodal error
by at most `B * z^(r+1)` times the squared integral Radau defect. -/
private abbrev IsDGReferenceErrorBound (m r : ℕ) (B : ℝ) :=
  ∀ {z x : ℝ}, 0 ≤ z → ∀ {u : ℝ → ℝ}, ContDiff ℝ 1 u → ∀ P : degreeLT ℝ (m + 1),
    (∀ p ∈ degreeLT ℝ (m + 1),
      dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) →
    ((P : ℝ[X]).eval 1 - u 1) ^ 2 ≤ (x - u 0) ^ 2 +
      B * z ^ (r + 1) * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2

private theorem isDGReferenceErrorBound_zero (m : ℕ) : IsDGReferenceErrorBound m 0 1 := by
  intro z x hz u hu P h
  simpa only [zero_add, pow_one, one_mul] using sq_eval_one_sub_le_of_dgHeatForm hz hu P h

/-- Rescaling a step `[a, a + k]` to the unit interval: if `u' + λ u = g` on `[a, a + k]`, then
`v(t) = u(a + k t)` solves `v' + kλ v = k g(a + k t)` on `[0, 1]`. -/
private theorem deriv_comp_add_mul_add_mul_eq {u g : ℝ → ℝ} (hu : Differentiable ℝ u)
    {a k lam : ℝ} (hk : 0 ≤ k) (heq : ∀ t ∈ Icc a (a + k), deriv u t + lam * u t = g t) :
    ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s ↦ u (a + k * s)) t + (k * lam) * u (a + k * t) =
      k * g (a + k * t) := by
  intro t ht
  have hda : HasDerivAt (fun s : ℝ ↦ a + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add a
  have hd := ((hu (a + k * t)).hasDerivAt.comp t hda).deriv
  simp only [Function.comp_def] at hd
  have hmem : a + k * t ∈ Icc a (a + k) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  rw [hd, ← heq _ hmem]
  ring

section ModeError

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {A : S →L[ℝ] S} {k lam : ℝ} {ψ x : S} {g : ℝ → S} {m : ℕ} {c : Fin (m + 1) → S}

/-- In a left eigenmode, the coordinates of a dG step solve the scalar dG equation whose exact
profile `u` solves the rescaled equation `u' + kλ u = k ⟪ψ, g⟫` on `[0, 1]`, with incoming value
`⟪ψ, x⟫`. -/
private theorem IsDGStep.dgHeatForm_inner_eq (hc : IsDGStep A k g x c)
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) {u : ℝ → ℝ}
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t + (k * lam) * u t = k * ⟪ψ, g t⟫_ℝ)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (m + 1)) :
    dgHeatForm (k * lam) ((degreeLTEquiv ℝ (m + 1)).symm (fun i ↦ ⟪ψ, c i⟫_ℝ) : ℝ[X]) p =
      (∫ t in (0 : ℝ)..1, (deriv u t + (k * lam) * u t) * p.eval t) + ⟪ψ, x⟫_ℝ * p.eval 0 := by
  rw [hc.dgHeatForm_inner hmode hp, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [heq t ht]
  ring

private theorem IsDGStep.sq_inner_sub_le_of_reference {r : ℕ} {B : ℝ}
    (hc : IsDGStep A k g x c) (hbound : IsDGReferenceErrorBound m r B)
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) (hz : 0 ≤ k * lam)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t + (k * lam) * u t = k * ⟪ψ, g t⟫_ℝ) :
    (⟪ψ, dgPoly c 1⟫_ℝ - u 1) ^ 2 ≤ (⟪ψ, x⟫_ℝ - u 0) ^ 2 +
      B * (k * lam) ^ (r + 1) *
        ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 := by
  have h := hbound hz hu ((degreeLTEquiv ℝ (m + 1)).symm (fun i ↦ ⟪ψ, c i⟫_ℝ))
    (fun p hp ↦ hc.dgHeatForm_inner_eq hmode heq hp)
  rw [eval_eq_sum_degreeLTEquiv (Subtype.prop _), LinearEquiv.apply_symm_apply] at h
  simpa only [one_pow, mul_one, dgPoly_apply_one, inner_sum] using h

/-- In a left eigenmode with nonnegative scaled eigenvalue, the squared outgoing
error of a dG step is bounded by the squared incoming error plus the scaled
eigenvalue times the squared integral norm of the right Radau defect of the
continuously differentiable exact scalar profile. -/
theorem IsDGStep.sq_inner_sub_le (hc : IsDGStep A k g x c)
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) (hz : 0 ≤ k * lam)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t + (k * lam) * u t = k * ⟪ψ, g t⟫_ℝ) :
    (⟪ψ, dgPoly c 1⟫_ℝ - u 1) ^ 2 ≤ (⟪ψ, x⟫_ℝ - u 0) ^ 2 +
      (k * lam) * ∫ t in (0 : ℝ)..1, (u t - (rightRadauProjection m u : ℝ[X]).eval t) ^ 2 := by
  simpa only [zero_add, pow_one, one_mul] using
    hc.sq_inner_sub_le_of_reference (isDGReferenceErrorBound_zero m) hmode hz hu heq

/-- The iterated derivatives of a coordinate `⟪ψ, u⟫` of a `C^n` curve `u` are the coordinates
of its iterated derivatives, up to order `n`. -/
private theorem iteratedDeriv_inner_left {n : ℕ} {u : ℝ → S} (hu : ContDiff ℝ n u) (ψ : S)
    {j : ℕ} (hj : j ≤ n) (t : ℝ) :
    iteratedDeriv j (fun s ↦ ⟪ψ, u s⟫_ℝ) t = ⟪ψ, iteratedDeriv j u t⟫_ℝ := by
  simpa only [Function.comp_def, innerSL_apply_apply] using
    (innerSL ℝ ψ).iteratedDeriv_comp_left hu.contDiffAt (i := j) (by exact_mod_cast hj)

/-- In a left eigenmode `ψ` of `A` with eigenvalue `λ`, the coordinate `⟪ψ, u⟫` of a curve `u`
differentiable at `t` with `u' + A u = f` at `t` satisfies `w' + λ w = ⟪ψ, f⟫` at `t`. -/
private theorem deriv_inner_add_mul_eq {u f : ℝ → S} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hmode : ∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) (h : deriv u t + A (u t) = f t) :
    deriv (fun s ↦ ⟪ψ, u s⟫_ℝ) t + lam * ⟪ψ, u t⟫_ℝ = ⟪ψ, f t⟫_ℝ := by
  rw [((hasDerivAt_const t ψ).inner ℝ hu.hasDerivAt).deriv, inner_zero_left, add_zero, ← hmode,
    ← inner_add_right, h]

/-- The vectors of the orthonormal eigenbasis of a symmetric operator are left eigenmodes:
`⟪bᵢ, A y⟫ = λᵢ ⟪bᵢ, y⟫`. -/
private theorem inner_eigenvectorBasis_apply [FiniteDimensional ℝ S]
    (hA : (A : S →ₗ[ℝ] S).IsSymmetric) (i : Fin (Module.finrank ℝ S)) (y : S) :
    ⟪hA.eigenvectorBasis rfl i, A y⟫_ℝ =
      hA.eigenvalues rfl i * ⟪hA.eigenvectorBasis rfl i, y⟫_ℝ := by
  simpa only [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe,
    RCLike.ofReal_real_eq_id, id] using
    hA.eigenvectorBasis_apply_self_apply rfl y i

/-- The eigenvalues of a symmetric positive semidefinite operator are nonnegative. -/
private theorem eigenvalues_nonneg [FiniteDimensional ℝ S] (hA : (A : S →ₗ[ℝ] S).IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (i : Fin (Module.finrank ℝ S)) : 0 ≤ hA.eigenvalues rfl i :=
  LinearMap.IsPositive.nonneg_eigenvalues ⟨hA, fun x ↦ by simpa using hpos x⟩ rfl i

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
      k * ⟪ψ, f (a + k * t)⟫_ℝ :=
    deriv_comp_add_mul_add_mul_eq (hu.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) hk.le
      heq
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
step is bounded by the incoming squared error plus `C k^(2(m+1)) λ` times the integral
of the squared `(m + 1)`st derivative of the exact scalar profile of class `C^(m + 1)`.
Here `k` is the step length, `λ` is the eigenvalue, and `C` depends only on `m`. -/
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
  have hw : ContDiff ℝ (m + 1 : ℕ) w := ContDiff.inner ℝ contDiff_const hu
  have heq' : ∀ t, 0 ≤ t → deriv w t + lam * w t = ⟪ψ, f t⟫_ℝ := fun t ht ↦
    deriv_inner_add_mul_eq ((hu.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) t) hmode
      (heq t ht)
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
  simpa only [iteratedDeriv_inner_left hu ψ le_rfl, w, inner_sub_right] using hbound N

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
  have hmodeBound (i : Fin (Module.finrank ℝ S)) :
      ⟪b i, dgNodal (u 0) c N - u (N * k)⟫_ℝ ^ 2 ≤
        C * k ^ (2 * (m + 1) + r) * lam i ^ (r + 1) * ∫ t in (0 : ℝ)..(N * k),
          ⟪b i, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2 := by
    simpa using hnodal S A (b i) (lam i) (eigenvalues_nonneg hA hpos i)
      (inner_eigenvectorBasis_apply hA i) k hk f u hu heq (u 0) c hc N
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
      exact (LinearMap.inner_apply_self_eq_sum_of_eigenbasis
        (A ^ (r + 1) : S →L[ℝ] S) b hp (iteratedDeriv (m + 1) u t)).symm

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

/-- Nodal superconvergence for discontinuous Galerkin time stepping with degree bound `q ≥ 2`
and positive uniform step size `k`. For a `C^q` solution of `u' + A u = f` with matching initial
data and a symmetric positive semidefinite operator `A` on a finite-dimensional real inner product
space, the squared nodal error is bounded by `C k^(4q-2)` times the integrated quadratic form of
`A^(2q-1)` on the `q`th derivative. The nonnegative constant `C` depends only on `q`. -/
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
    exact sq_eval_one_sub_le_pow_of_dgHeatForm_eq hz hu P h
  have htime : 4 * (m + 1) - 2 = 2 * (m + 1) + 2 * m := by omega
  have hspace : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  simpa only [htime, hspace] using exists_dg_error_sq_le_of_reference m (2 * m) (by norm_num) href

/-! ### The error between the nodes -/

/-- For a scalar profile of class `C^(m+1)` and a nonnegative scaled reaction coefficient `z`,
the squared error of a dG step of degree at most `m` is bounded at every point of the unit
interval by `C ((x - u(0))² + ∫₀¹ (u^(m+1))²)`, a constant times the sum of the squared incoming
error and the squared integral norm of the `(m+1)`st derivative of the profile. The constant `C`
depends only on `m`. -/
theorem exists_sq_eval_sub_le_of_dgHeatForm_eq (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z x : ℝ}, 0 ≤ z → ∀ {u : ℝ → ℝ}, ContDiff ℝ (m + 1 : ℕ) u →
      ∀ P : degreeLT ℝ (m + 1),
      (∀ p ∈ degreeLT ℝ (m + 1),
        dgHeatForm z P p = (∫ t in (0 : ℝ)..1, (deriv u t + z * u t) * p.eval t) + x * p.eval 0) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ((P : ℝ[X]).eval τ - u τ) ^ 2 ≤
        C * ((x - u 0) ^ 2 + ∫ t in (0 : ℝ)..1, (iteratedDeriv (m + 1) u t) ^ 2) := by
  obtain ⟨K, hK, hstab⟩ := exists_sq_eval_le_of_forall_dgHeatForm_eq_load m
  obtain ⟨C₁, hC₁, hpt⟩ := exists_sq_sub_eval_rightRadauProjection_le m
  obtain ⟨C₂, hC₂, hint⟩ := exists_integral_sq_sub_rightRadauProjection_le m
  refine ⟨2 * K * (1 + C₂) + 2 * C₁, by positivity, ?_⟩
  intro z x hz u hu P h τ hτ
  -- Split the error into the dG step minus the right Radau projection and the Radau defect.
  let R : ℝ[X] := rightRadauProjection m u
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hθ := hstab hz ((P : ℝ[X]) - R)
    (Submodule.sub_mem _ P.property (rightRadauProjection m u).property)
    ((hu.continuous.sub R.continuous).memLp_restrict_Ioc (p := 2))
    (fun p hp ↦ dgHeatForm_sub_rightRadauProjection hu1 P h hp) τ hτ
  have hρ := hpt u hu τ hτ
  have hρI := hint u hu
  set e := (x - u 0) ^ 2
  set I := ∫ t in (0 : ℝ)..1, (iteratedDeriv (m + 1) u t) ^ 2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  simp only [eval_sub] at hθ
  calc
    ((P : ℝ[X]).eval τ - u τ) ^ 2 ≤
        2 * ((P : ℝ[X]).eval τ - R.eval τ) ^ 2 + 2 * (u τ - R.eval τ) ^ 2 := by
      nlinarith only [sq_nonneg ((P : ℝ[X]).eval τ - R.eval τ + (u τ - R.eval τ))]
    _ ≤ 2 * (K * (e + C₂ * I)) + 2 * (C₁ * I) := by
      gcongr
      exact hθ.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρI) hK)
    _ ≤ (2 * K * (1 + C₂) + 2 * C₁) * (e + I) := by
      nlinarith only [mul_nonneg hK hI, mul_nonneg (mul_nonneg hK hC₂) (sq_nonneg (x - u 0)),
        mul_nonneg hC₁ (sq_nonneg (x - u 0)), mul_nonneg hK (sq_nonneg (x - u 0))]

/-- For DG degree bound `m + 1`, a positive step length `k` and a nonnegative left eigenvalue
`λ`, the squared error in that eigenmode at every point of one physical-time step is bounded by
a constant times the sum of the incoming squared error and `k^(2m+1)` times the integral over the
step of the squared `(m + 1)`st derivative of the exact scalar profile of class `C^(m + 1)`. The
constant depends only on `m`, not on `λ`. -/
theorem exists_sq_inner_dgPoly_sub_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S) (ψ : S) (lam : ℝ), 0 ≤ lam →
      (∀ y, ⟪ψ, A y⟫_ℝ = lam * ⟪ψ, y⟫_ℝ) →
      ∀ a k : ℝ, 0 < k → ∀ (f : ℝ → S) (u : ℝ → ℝ), ContDiff ℝ (m + 1 : ℕ) u →
        (∀ t ∈ Icc a (a + k), deriv u t + lam * u t = ⟪ψ, f t⟫_ℝ) →
        ∀ (x : S) (c : Fin (m + 1) → S),
          IsDGStep A k (fun t ↦ f (a + k * t)) x c → ∀ τ ∈ Icc (0 : ℝ) 1,
          (⟪ψ, dgPoly c τ⟫_ℝ - u (a + k * τ)) ^ 2 ≤ C * ((⟪ψ, x⟫_ℝ - u a) ^ 2 +
            k ^ (2 * m + 1) * ∫ t in a..(a + k), (iteratedDeriv (m + 1) u t) ^ 2) := by
  obtain ⟨C, hC, hscalar⟩ := exists_sq_eval_sub_le_of_dgHeatForm_eq m
  refine ⟨C, hC, fun S _ _ A ψ lam hlam hmode a k hk f u hu heq x c hc τ hτ ↦ ?_⟩
  -- Rescale the step to the unit interval, where the scalar profile solves the scaled equation.
  let v := fun t : ℝ ↦ u (a + k * t)
  have hv : ContDiff ℝ (m + 1 : ℕ) v := hu.comp (by fun_prop)
  have heq' : ∀ t ∈ Icc (0 : ℝ) 1, deriv v t + (k * lam) * v t =
      k * ⟪ψ, f (a + k * t)⟫_ℝ :=
    deriv_comp_add_mul_add_mul_eq (hu.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) hk.le
      heq
  let P : degreeLT ℝ (m + 1) := (degreeLTEquiv ℝ (m + 1)).symm (fun i ↦ ⟪ψ, c i⟫_ℝ)
  have h := hscalar (mul_nonneg hk.le hlam) hv P
    (fun p hp ↦ hc.dgHeatForm_inner_eq hmode heq' hp) τ hτ
  have hP : (P : ℝ[X]).eval τ = ⟪ψ, dgPoly c τ⟫_ℝ := by
    rw [real_inner_comm, dgPoly_inner_eq_eval]
    simp only [P, real_inner_comm ψ]
  have hs := mul_integral_norm_iteratedDeriv_comp_add_mul_sq (m + 1) hu a k 0 1
  simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, mul_one] at hs
  have hscale : ∫ t in (0 : ℝ)..1, (iteratedDeriv (m + 1) v t) ^ 2 =
      k ^ (2 * m + 1) * ∫ t in a..(a + k), (iteratedDeriv (m + 1) u t) ^ 2 := by
    apply mul_left_cancel₀ hk.ne'
    rw [hs, ← mul_assoc, ← pow_succ']
    ring_nf
  rw [hP, hscale] at h
  simpa [v] using h

/-- **The error of discontinuous Galerkin time stepping between the nodes.** For DG degree
bound `q`, a positive step length `k`, a symmetric positive semidefinite operator `A` on a
finite-dimensional real inner product space and a `C^q` solution of `u' + A u = f` on the step
`[a, a + k]`, the squared error of the DG step at every point of the step is bounded by
`C (‖x - u(a)‖² + k^(2q-1) ∫ₐ^{a+k} ‖u^(q)‖²)`, a constant times the sum of the squared incoming
nodal error and `k^(2q-1)` times the integral over the step of the squared norm of the `q`th
derivative of `u`. The constant `C` depends only on `q`, not on the operator or the
dimension. -/
theorem exists_norm_dgPoly_sub_sq_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] (A : S →L[ℝ] S), (A : S →ₗ[ℝ] S).IsSymmetric →
      (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) → ∀ a k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ q u →
      (∀ t ∈ Icc a (a + k), deriv u t + A (u t) = f t) → ∀ (x : S) (c : Fin q → S),
      IsDGStep A k (fun t ↦ f (a + k * t)) x c → ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖dgPoly c τ - u (a + k * τ)‖ ^ 2 ≤
          C * (‖x - u a‖ ^ 2 + k ^ (2 * q - 1) * ∫ t in a..(a + k), ‖iteratedDeriv q u t‖ ^ 2) := by
  -- A DG step has a positive degree bound, so `q = 0` is vacuous.
  rcases q with _ | m
  · exact ⟨0, le_rfl, fun S _ _ _ A _ _ a k _ f u _ _ x c hc ↦
      absurd (isDGStep_iff.1 hc).1 (lt_irrefl 0)⟩
  obtain ⟨C, hC, hmodeBound⟩ := exists_sq_inner_dgPoly_sub_le m
  refine ⟨C, hC, fun S _ _ _ A hA hpos a k hk f u hu heq x c hc τ hτ ↦ ?_⟩
  -- Decompose the error in an orthonormal eigenbasis of `A` and bound each mode.
  let b := hA.eigenvectorBasis (n := Module.finrank ℝ S) rfl
  have hmodeErr (i : Fin (Module.finrank ℝ S)) :
      ⟪b i, dgPoly c τ - u (a + k * τ)⟫_ℝ ^ 2 ≤ C * (⟪b i, x - u a⟫_ℝ ^ 2 +
        k ^ (2 * m + 1) * ∫ t in a..(a + k), ⟪b i, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2) := by
    have h := hmodeBound S A (b i) _ (eigenvalues_nonneg hA hpos i)
      (inner_eigenvectorBasis_apply hA i) a k hk f _ (ContDiff.inner ℝ contDiff_const hu)
      (fun t ht ↦ deriv_inner_add_mul_eq
        ((hu.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) t)
        (inner_eigenvectorBasis_apply hA i) (heq t ht)) x c hc τ hτ
    simpa only [iteratedDeriv_inner_left hu _ le_rfl, inner_sub_right] using h
  have hsum (y : S) : ‖y‖ ^ 2 = ∑ i, ⟪b i, y⟫_ℝ ^ 2 := (b.sum_sq_inner_right y).symm
  rw [hsum]
  calc
    _ ≤ ∑ i, C * (⟪b i, x - u a⟫_ℝ ^ 2 +
          k ^ (2 * m + 1) * ∫ t in a..(a + k), ⟪b i, iteratedDeriv (m + 1) u t⟫_ℝ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hmodeErr i
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum,
        ← intervalIntegral.integral_finsetSum (fun i _ ↦ by
          apply Continuous.intervalIntegrable
          have := hu.continuous_iteratedDeriv' (m + 1)
          fun_prop)]
      simp only [← hsum, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

/-- **Thomée's estimate between the nodes, for one step.** For DG degree bound `q`, a positive
step length `k`, a symmetric positive semidefinite operator `A` on a finite-dimensional real inner
product space and a `C^q` function `u` solving `u' + A u = f` on the step `[a, a + k]`, the error
of a DG step from `x` is bounded at every point of the step by `C (‖x - u(a)‖ + k^q M)`, where `M`
bounds the norm of the `q`th derivative of `u` on the step. The constant `C` depends only on `q`,
not on the operator, the dimension, the incoming value or the step. -/
theorem exists_norm_dgPoly_sub_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] (A : S →L[ℝ] S), (A : S →ₗ[ℝ] S).IsSymmetric →
      (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) → ∀ a k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ q u →
      (∀ t ∈ Icc a (a + k), deriv u t + A (u t) = f t) → ∀ (x : S) (c : Fin q → S),
      IsDGStep A k (fun t ↦ f (a + k * t)) x c → ∀ M : ℝ,
      (∀ t ∈ Icc a (a + k), ‖iteratedDeriv q u t‖ ≤ M) → ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖dgPoly c τ - u (a + k * τ)‖ ≤ C * (‖x - u a‖ + k ^ q * M) := by
  obtain ⟨C, hC, hstep⟩ := exists_norm_dgPoly_sub_sq_le q
  refine ⟨√C, Real.sqrt_nonneg _, fun S _ _ _ A hA hpos a k hk f u hu heq x c hc M hM τ hτ ↦ ?_⟩
  have h := hstep S A hA hpos a k hk f u hu heq x c hc τ hτ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, by linarith⟩)
  -- The integral over the step is at most `k M²`.
  have hint : ∫ t in a..(a + k), ‖iteratedDeriv q u t‖ ^ 2 ≤ k * M ^ 2 := by
    calc
      _ ≤ ∫ _ in a..(a + k), M ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith)
          (((hu.continuous_iteratedDeriv' q).norm.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2
      _ = k * M ^ 2 := by simp
  set E := ‖x - u a‖
  have hq : 0 < q := (isDGStep_iff.1 hc).1
  have hpow : k ^ (2 * q - 1) * (k * M ^ 2) = (k ^ q * M) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ, show 2 * q - 1 + 1 = q * 2 by omega]
  have hsq : ‖dgPoly c τ - u (a + k * τ)‖ ^ 2 ≤ (√C * (E + k ^ q * M)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
    calc
      _ ≤ C * (E ^ 2 + k ^ (2 * q - 1) * (k * M ^ 2)) :=
        h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hint (by positivity))) hC)
      _ ≤ _ := by
        have hE : 0 ≤ E := norm_nonneg _
        have hkM : 0 ≤ k ^ q * M := mul_nonneg (pow_nonneg hk.le q) hM0
        rw [hpow]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hE, hkM]) hC
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Thomée's estimate between the nodes.** For DG degree bound `q`, a positive uniform step
length `k`, a symmetric positive semidefinite operator `A` on a finite-dimensional real inner
product space and a `C^q` function `u` solving `u' + A u = f` on the `n`th step
`[nk, (n + 1)k]`, the error of a DG solution on that step is bounded at every point by
`C (‖U^n - u(nk)‖ + k^q M)`, where `U^n` is the incoming nodal value and `M` bounds the norm of
the `q`th derivative of `u` on that step. The constant `C` depends only on `q`, not on the
operator, the dimension, the initial value or the step. -/
theorem exists_norm_dgPoly_sub_le_of_isDGSolution (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] (A : S →L[ℝ] S), (A : S →ₗ[ℝ] S).IsSymmetric →
      (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) → ∀ k : ℝ, 0 < k → ∀ f u : ℝ → S, ContDiff ℝ q u →
      ∀ (v : S) (c : ℕ → Fin q → S), IsDGSolution A k f v c → ∀ (n : ℕ) (M : ℝ),
      (∀ t ∈ Icc (n * k) ((n + 1) * k), deriv u t + A (u t) = f t) →
      (∀ t ∈ Icc (n * k) ((n + 1) * k), ‖iteratedDeriv q u t‖ ≤ M) → ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖dgPoly (c n) τ - u ((n + τ) * k)‖ ≤ C * (‖dgNodal v c n - u (n * k)‖ + k ^ q * M) := by
  obtain ⟨C, hC, hstep⟩ := exists_norm_dgPoly_sub_le q
  refine ⟨C, hC, fun S _ _ _ A hA hpos k hk f u hu v c hc n M heq hM τ hτ ↦ ?_⟩
  have hc' : IsDGStep A k (fun t ↦ f (n * k + k * t)) (dgNodal v c n) (c n) := by
    simpa [add_mul, mul_comm k] using (isDGSolution_iff.1 hc) n
  have hIcc : Icc (n * k) (n * k + k) = Icc (n * k) ((n + 1) * k) := by rw [add_mul, one_mul]
  rw [show ((n : ℝ) + τ) * k = n * k + k * τ by ring]
  exact hstep S A hA hpos (n * k) k hk f u hu (fun t ht ↦ heq t (hIcc ▸ ht)) (dgNodal v c n)
    (c n) hc' M (fun t ht ↦ hM t (hIcc ▸ ht)) τ hτ

end TauCeti
