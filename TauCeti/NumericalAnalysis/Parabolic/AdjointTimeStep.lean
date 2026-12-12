/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DiscontinuousTimeStep
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.PowerSeries.Exp.Trunc

/-!
# The discrete adjoint of a scalar discontinuous Galerkin step

For polynomial degree at most m, the discrete adjoint represents evaluation at the
right endpoint in the upwind form. For a load profile d with reaction term z ∫ d p,
orthogonality of d to degrees less than m gives an outgoing squared value bounded by
the incoming squared value plus 8 z^(2m+1) ∫ d². This holds for every m and z ≥ 0.
The adjoint argument treats m > 0 and 0 < z ≤ 1, and the energy estimate covers the
remaining cases.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed.,
  Springer, 2006, Theorem 12.3, pp. 211–213, for the adjoint and orthogonality argument.
* The scalar upwind form used here comes from the prior formalization
  [lean-NASC](https://github.com/bjbraams/lean-NASC) in
  NASC/TimeDependentGalerkin/DiscontinuousTime.lean.
-/

public section

noncomputable section

open Polynomial MeasureTheory Set
open PowerSeries (trunc rescale)

namespace TauCeti

/-- A uniform bound on the absolute value of a function on the unit interval bounds
its squared integral norm by the square of that bound. -/
private theorem integral_sq_le_of_abs_le_on_unitInterval {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, |f t| ≤ C) : (∫ t in (0 : ℝ)..1, f t ^ 2) ≤ C ^ 2 := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ f t ^ 2) (a := 0) (b := 1) (C := C ^ 2) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
  simpa [Real.norm_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
    (f := fun t ↦ f t ^ 2) fun t _ ↦ sq_nonneg (f t))] using hnorm

/-- For 0 ≤ z ≤ 1 and degree bound m + 1 with m > 0, the adjoint polynomial representing
right endpoint evaluation has squared left endpoint value at most 1 - z / 2. -/
theorem sq_eval_zero_le_of_forall_dgHeatForm_eq_eval_one {m : ℕ} (hm : 0 < m)
    {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1) :
    (Q : ℝ[X]).eval 0 ^ 2 ≤ 1 - z / 2 := by
  -- The trial polynomial X bounds the integral norm of the adjoint from below.
  let Xq : degreeLT ℝ (m + 1) :=
    ⟨X, mem_degreeLT_succ_iff_natDegree_le.2 (by simpa using Nat.succ_le_of_lt hm)⟩
  have hone := hQ Xq
  simp only [Xq, dgHeatForm_apply, derivative_X, eval_one, eval_X, zero_mul, add_zero] at hone
  have hc : Continuous (fun t : ℝ ↦ 1 + z * t) := by fun_prop
  have hCS := sq_intervalIntegral_mul_le (μ := volume) (a := 0) (b := 1)
    (f := fun t ↦ 1 + z * t) (g := (Q : ℝ[X]).eval)
    (by simpa only [uIoc_of_le zero_le_one] using hc.memLp_restrict_Ioc (p := 2))
    (by simpa only [uIoc_of_le zero_le_one] using
      (Q : ℝ[X]).continuous.memLp_restrict_Ioc (p := 2))
  rw [hone, one_pow] at hCS
  have hfour : (∫ t in (0 : ℝ)..1, (1 + z * t) ^ 2) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 := integral_sq_le_of_abs_le_on_unitInterval fun t ht ↦ by
        rw [abs_of_nonneg (by linarith [mul_nonneg hz ht.1.le])]
        linarith [mul_le_of_le_one_right hz ht.2]
      _ = 4 := by norm_num
  have hnon := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (f := fun t ↦ (Q : ℝ[X]).eval t ^ 2) fun _ _ ↦ sq_nonneg _
  have hmass := hCS.trans (mul_le_mul_of_nonneg_right hfour hnon)
  have henergy := hQ Q
  rw [dgHeatForm_self] at henergy
  nlinarith only [henergy, sq_nonneg ((Q : ℝ[X]).eval 1 - 1),
    mul_le_mul_of_nonneg_left hmass hz]

/-- For positive z, the squared integral norm of `T(1)Q - T` is at most z^(2m),
where Q is the discrete adjoint and T is the degree-at-most-m truncation of exp(zX). -/
private theorem integral_sq_adjoint_taylor_error_le {m : ℕ} {z : ℝ} (hz : 0 < z)
    (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1) :
    let T := trunc (m + 1) (rescale z (PowerSeries.exp ℝ))
    (∫ t in (0 : ℝ)..1, (T.eval 1 * (Q : ℝ[X]).eval t - T.eval t) ^ 2) ≤ z ^ (2 * m) := by
  intro T
  let R := fun t ↦ (T.derivative.eval t - z * T.eval t) / z
  have hT : T ∈ degreeLT ℝ (m + 1) :=
    Polynomial.mem_degreeLT.2 (PowerSeries.degree_trunc_lt _ _)
  have hres := integral_sq_scaled_adjoint_sub_le hz Q hQ ⟨T, hT⟩
  have hRbound (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : |R t| ≤ z ^ m := by
    simp only [R, abs_div, abs_of_pos hz]
    rw [div_le_iff₀ hz, ← pow_succ]
    simpa only [T, abs_of_pos hz] using
      abs_eval_derivative_sub_mul_eval_trunc_rescale_exp_le z
        ((abs_of_nonneg ht.1.le).trans_le ht.2) m
  have hR₂ := integral_sq_le_of_abs_le_on_unitInterval hRbound
  rw [← pow_mul, Nat.mul_comm m] at hR₂
  simpa only [eval_sub, eval_smul, smul_eq_mul] using hres.trans hR₂

/-- For positive z, the squared integral distance from the scaled discrete adjoint
to the exponential Taylor polynomial of degree less than m is at most 4 z^(2m). -/
private theorem integral_sq_adjoint_sub_trunc_le {m : ℕ} {z : ℝ} (hz : 0 < z)
    (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1) :
    let F := rescale z (PowerSeries.exp ℝ)
    let T := trunc (m + 1) F
    ∫ t in (0 : ℝ)..1, (T.eval 1 * (Q : ℝ[X]).eval t - (trunc m F).eval t) ^ 2 ≤
      4 * z ^ (2 * m) := by
  intro F T
  let L := trunc m F
  let u := fun t ↦ T.eval 1 * (Q : ℝ[X]).eval t - T.eval t
  let e := fun t ↦ T.eval 1 * (Q : ℝ[X]).eval t - L.eval t
  have hT : (∫ t in (0 : ℝ)..1, u t ^ 2) ≤ z ^ (2 * m) :=
    integral_sq_adjoint_taylor_error_le hz Q hQ
  have hu : Continuous u := by dsimp only [u]; fun_prop
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), |u t - e t| ≤ z ^ m := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht
    have heq : u t - e t = -(T.eval t - L.eval t) := by dsimp only [u, e]; ring
    rw [heq, abs_neg]
    simpa only [T, L, F, abs_of_pos hz] using
      abs_eval_trunc_succ_sub_trunc_rescale_exp_le z m ((abs_of_nonneg ht.1.le).trans_le ht.2)
  have h := MeasureTheory.integral_sq_le_two_mul_integral_sq_add
    ((hu.pow 2).intervalIntegrable (μ := volume) 0 1).1 hdiff
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le zero_le_one,
    sub_zero, mul_one, ← intervalIntegral.integral_of_le zero_le_one, ← pow_mul,
    Nat.mul_comm m] at h
  linarith only [h, hT]

/-- Against a square-integrable load orthogonal to all degrees less than m, the adjoint
polynomial for positive z has squared pairing at most 4 z^(2m) times the squared integral
norm of the load. -/
theorem sq_integral_mul_eval_le_of_forall_dgHeatForm_eq_eval_one {m : ℕ}
    {z : ℝ} (hz : 0 < z) (Q : degreeLT ℝ (m + 1))
    (hQ : ∀ p : degreeLT ℝ (m + 1), dgHeatForm z p Q = (p : ℝ[X]).eval 1)
    {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (horth : ∀ p ∈ degreeLT ℝ m, ∫ t in (0 : ℝ)..1, d t * p.eval t = 0) :
    (∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t) ^ 2 ≤
      4 * z ^ (2 * m) * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  let F := rescale z (PowerSeries.exp ℝ)
  let T := trunc (m + 1) F
  let L := trunc m F
  let e := fun t ↦ T.eval 1 * (Q : ℝ[X]).eval t - L.eval t
  have hL : L ∈ degreeLT ℝ m := Polynomial.mem_degreeLT.2 (PowerSeries.degree_trunc_lt _ _)
  have he : Continuous e := by dsimp only [e]; fun_prop
  have hsplit : (∫ t in (0 : ℝ)..1, e t ^ 2) ≤ 4 * z ^ (2 * m) :=
    integral_sq_adjoint_sub_trunc_le hz Q hQ
  have hpair : (∫ t in (0 : ℝ)..1, d t * e t) =
      T.eval 1 * ∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t := by
    have hInt (p : ℝ[X]) : IntervalIntegrable (fun t ↦ d t * p.eval t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn]
      exact (hd.integrable_mul (p.continuous.memLp_restrict_Ioc (p := 2))).congr
        (Filter.Eventually.of_forall fun t ↦ Pi.mul_apply d p.eval t)
    rw [intervalIntegral.integral_congr (g := fun t ↦
      T.eval 1 * (d t * (Q : ℝ[X]).eval t) - d t * L.eval t) (fun t _ ↦ by dsimp only [e]; ring),
      intervalIntegral.integral_sub ((hInt Q).const_mul _) (hInt L)]
    simp only [intervalIntegral.integral_const_mul, horth L hL, sub_zero]
  have hp : 1 ≤ T.eval 1 := one_le_eval_trunc_rescale_exp (by simpa using hz.le) m
  have hCS := sq_intervalIntegral_mul_le (μ := volume) (a := 0) (b := 1) (f := d) (g := e)
    (by simpa only [uIoc_of_le zero_le_one] using hd)
    (by simpa only [uIoc_of_le zero_le_one] using he.memLp_restrict_Ioc (p := 2))
  calc
    _ ≤ (T.eval 1 * ∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hp)
    _ ≤ _ := by
      rw [← hpair]
      calc
        _ ≤ _ := hCS
        _ ≤ _ := by
          rw [mul_comm (4 * z ^ (2 * m))]
          exact mul_le_mul_of_nonneg_left hsplit
            (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

private theorem sq_eval_one_le_of_orthogonal_load_of_dgHeatForm_eq_of_le_one {m : ℕ} (hm : 0 < m)
    {z x : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (W : degreeLT ℝ (m + 1))
    {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (horth : ∀ p ∈ degreeLT ℝ m, ∫ t in (0 : ℝ)..1, d t * p.eval t = 0)
    (hW : ∀ p : degreeLT ℝ (m + 1),
      dgHeatForm z W p = x * (p : ℝ[X]).eval 0 + z * ∫ t in (0 : ℝ)..1, d t * (p : ℝ[X]).eval t) :
    (W : ℝ[X]).eval 1 ^ 2 ≤ x ^ 2 + 8 * z ^ (2 * m + 1) * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  obtain ⟨Q, hQ, _⟩ := existsUnique_forall_dgHeatForm_flip_eq hz.le
    ((leval 1).comp (degreeLT ℝ (m + 1)).subtype)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, leval_apply] at hQ
  have hgap := sq_eval_zero_le_of_forall_dgHeatForm_eq_eval_one hm hz.le hz₁ Q hQ
  have hload := sq_integral_mul_eval_le_of_forall_dgHeatForm_eq_eval_one hz Q hQ hd horth
  have heq := (hQ W).symm.trans (hW Q)
  set r := (Q : ℝ[X]).eval 0
  set J := (∫ t in (0 : ℝ)..1, d t * (Q : ℝ[X]).eval t)
  set I := (∫ t in (0 : ℝ)..1, d t ^ 2)
  rw [heq, pow_succ z]
  -- Weighted Cauchy–Schwarz for the incoming value and the load pairing.
  nlinarith only [mul_le_mul_of_nonneg_left hload (by positivity : 0 ≤ 2 * z),
    mul_nonneg hz.le (sq_nonneg (x - 2 * r * J)),
    mul_nonneg (sub_nonneg.2 hgap) (by positivity : 0 ≤ x ^ 2 + 2 * z * J ^ 2)]

/-- For degree at most m and scaled reaction parameter z ≥ 0, let d be a square-integrable
load profile orthogonal to polynomials of degree less than m. If the variational right-hand
side is x p(0) + z ∫ d p, then the squared outgoing value is at most x² + 8 z^(2m+1) ∫ d². -/
theorem sq_eval_one_le_of_orthogonal_load_of_dgHeatForm_eq {m : ℕ}
    {z x : ℝ} (hz : 0 ≤ z) (W : degreeLT ℝ (m + 1))
    {d : ℝ → ℝ} (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (horth : ∀ p ∈ degreeLT ℝ m, ∫ t in (0 : ℝ)..1, d t * p.eval t = 0)
    (hW : ∀ p : degreeLT ℝ (m + 1),
      dgHeatForm z W p = x * (p : ℝ[X]).eval 0 + z * ∫ t in (0 : ℝ)..1, d t * (p : ℝ[X]).eval t) :
    (W : ℝ[X]).eval 1 ^ 2 ≤ x ^ 2 + 8 * z ^ (2 * m + 1) * ∫ t in (0 : ℝ)..1, d t ^ 2 := by
  by_cases hsmall : 0 < m ∧ 0 < z ∧ z ≤ 1
  · exact sq_eval_one_le_of_orthogonal_load_of_dgHeatForm_eq_of_le_one hsmall.1 hsmall.2.1
      hsmall.2.2 W hd horth hW
  have hweight : z ≤ 8 * z ^ (2 * m + 1) := by
    rcases hz.eq_or_lt with rfl | hz'
    · positivity
    rw [pow_succ, ← mul_assoc]
    apply le_mul_of_one_le_left hz
    apply one_le_mul_of_one_le_of_one_le (by norm_num)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact one_le_pow₀ (le_of_not_ge fun hz₁ ↦ hsmall ⟨hm, hz', hz₁⟩)
  exact (sq_eval_one_le_of_dgHeatForm_self_eq hz W hd (hW W)).trans (by
    gcongr
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

end TauCeti
