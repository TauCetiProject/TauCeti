/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.Calculus.GaussianDecay
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Scale-invariant bounds on the space-time derivatives of the heat kernel

On a finite-dimensional real inner product space `E` of dimension `n`, the heat kernel
`K_t(x) = (4πt)^(-n/2) exp(-‖x‖² / (4t))` has the parabolic scaling
`D^m K_t(x) = t^(-(n + m) / 2) D^m K_1(t^(-1/2) x)`. This file turns that scaling into estimates
whose constants do not depend on the time, as needed for the Hölder estimates of heat potentials:

* for all orders `j` in time and `m` in space,
  `‖∂ₜ^j D^m K_t(x)‖ ≤ C t^(-(n + m + 2j) / 2) exp(-‖x‖² / (8t))` for all `t > 0`;
* equivalently for `j = 0`, `‖D^m K_t(x)‖ ≤ C t^(-m / 2) K_{2t}(x)`;
* rescaling the case `t = 1 / 4`, the derivatives of the Gaussian `exp(-c ‖x‖²)` satisfy
  `‖D^m exp(-c ‖x‖²)‖ ≤ C c^(m / 2) exp(-c ‖x‖² / 2)` uniformly in `c ≥ 0`;
* `‖D^m K_t(x)‖ ‖x‖^α ≤ C t^((α - m) / 2) K_{4t}(x)` for `α ≥ 0`;
* consequently `∫ ‖D^m K_t(x)‖ ‖x‖^α dx ≤ C t^((α - m) / 2)`, in particular
  `∫ ‖D^m K_t‖ ≤ C t^(-m / 2)`;
* for time differences, `∫ ‖D^m K_b(x) - D^m K_a(x)‖ ‖x‖^α dx ≤ C (b - a) a^((α - m - 2) / 2)`
  when `0 < a ≤ b ≤ 2a`, by the mean value theorem in time;
* `∫ D^m K_t = 0` for `m ≥ 1`;
* the weighted `L¹` norms scale exactly, `∫ ‖D^m K_t(x)‖ ‖x‖^α dx = c t^((α - m) / 2)`; for
  `α ≥ 0`, `c > 0` on a nontrivial space, so they are integrable in time near `t = 0` exactly
  when `m < α + 2`. In particular `∫₀^T ‖D²K_t‖_{L¹} dt = ∞`: in the second derivatives of heat
  potentials the absolute values of the kernel are not enough, and the cancellation
  `∫ D²K_t = 0` has to be combined with the Hölder continuity of the datum.

Between two times, the parabolic scaling `(x, t) ↦ (r x, r² t)`, `r > 0`, multiplies the
space-time derivatives by `r^(-(n + m + 2j))`: `∂ₛ^j D^m K_s(r x)` at `s = r² t` is
`r^(-(n + m + 2j)) ∂ₛ^j D^m K_s(x)` at `s = t`, for every time `t`. The Gaussian majorant
`t^(-(n + m + 2j) / 2) exp(-‖x‖² / (8t))` changes by the same factor, so the space-time bound holds
at `(r x, r² t)` exactly when it holds, with the same constant, at `(x, t)`.

Every time derivative of `D^m K_s(x)` at `s = t` again has the scaling form `s^(-b) Ψ(s^(-1/2) x)`
for a profile `Ψ` all of whose derivatives decay like `exp(-‖y‖² / 8)`, so the time bound
reduces to a bound on the profile. The vanishing integral follows by integrating by parts against
the constant function `1`.

## Main declarations

* `TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul`: parabolic scaling of the derivatives.
* `TauCeti.iteratedFDeriv_heatKernel_sq_mul_smul`,
  `TauCeti.iteratedDeriv_iteratedFDeriv_heatKernel_sq_mul_smul`: parabolic scaling between two
  times, of the spatial and of the space-time derivatives.
* `TauCeti.differentiableAt_iteratedFDeriv_heatKernel`: the spatial derivatives are
  differentiable in time.
* `TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le`: Gaussian bounds on the
  space-time derivatives.
* `TauCeti.norm_iteratedDeriv_iteratedFDeriv_heatKernel_sq_mul_smul_le_iff`: these bounds are
  invariant under parabolic scaling.
* `TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp`: the case of spatial
  derivatives.
* `TauCeti.exists_norm_iteratedFDeriv_exp_neg_mul_norm_sq_le`: the derivatives of the Gaussian
  `exp(-c ‖ξ‖²)` are `O(c^{k/2} exp(-c ‖ξ‖² / 2))`, uniformly in `c ≥ 0`.
* `TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel`: the bound by
  `C t^(-m / 2) K_{2t}(x)`.
* `TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le`: the weighted bound by
  `C t^((α - m) / 2) K_{4t}(x)`.
* `TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_heatKernel_Ioc`,
  `TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_Ioc` and
  `TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le_Ioc`: pointwise Gaussian domination,
  uniform spatial bounds and uniform `L¹` bounds on the time interval `(t₀ / 2, 2 * t₀]`.
* `TauCeti.exists_eventually_norm_iteratedFDeriv_heatKernel_mul_rpow_le`: weighted derivative
  bounds uniform in space for times near a positive time.
* `TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow`: integrability of the weighted
  derivatives.
* `TauCeti.integrable_norm_rpow_mul_heatKernel`: integrability of the weight `‖x‖^α K_t(x)`.
* `TauCeti.integrable_heatKernel_smul_apply`: integrability of `K_t(y) L y` for linear `L`.
* `TauCeti.heatKernelMoment`: the absolute moment `∫ ‖y‖^α K_1(y) dy`.
* `TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le`: the weighted `L¹` bound.
* `TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le`: the `L¹` bound.
* `TauCeti.exists_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le`,
  `TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le`: the weighted bounds
  on time differences.
* `TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero`: the derivatives have integral zero.
* `TauCeti.integral_heatKernel_smul_apply_eq_zero`: the first moment `∫ K_t(y) L y dy` vanishes.
* `TauCeti.integral_norm_iteratedFDeriv_heatKernel_mul_rpow`: exact parabolic scaling of the
  weighted `L¹` norms.
* `TauCeti.exists_iteratedFDeriv_heatKernel_ne_zero`,
  `TauCeti.integral_norm_iteratedFDeriv_heatKernel_mul_rpow_pos`: on a nontrivial space no
  derivative vanishes identically, and the weighted `L¹` norms are positive.
* `TauCeti.integrableOn_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_iff`: the weighted `L¹`
  norms are integrable on `(0, T]` exactly when `m < α + 2`.
* `TauCeti.not_integrableOn_integral_norm_iteratedFDeriv_two_heatKernel`: the `L¹` norm of
  `D²K_t` is not integrable on `(0, T]`.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Chapter 1 (Gaussian bounds on
  the derivatives of the fundamental solution).
* A. Lunardi, *Linear and nonlinear diffusion problems*, Chapter 4 (weighted kernel estimates for
  heat potentials).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Real Set
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Parabolic scaling of the derivatives of the heat kernel.** For `t ≥ 0`,
`D^m K_t(x) = t^(-(n + m) / 2) D^m K_1(t^(-1/2) x)`, where `n = dim E`. At `t = 0` both sides are
junk values, by Mathlib's conventions for real powers and division by zero. -/
theorem iteratedFDeriv_heatKernel_eq_rpow_smul {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (heatKernel t) x = t ^ (-(finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1) (t ^ (-1 / 2 : ℝ) • x) := by
  have hc : (√t)⁻¹ = t ^ (-1 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_neg ht]
    norm_num
  have hK : heatKernel t =
      fun y : E => (t ^ (-1 / 2 : ℝ)) ^ finrank ℝ E • heatKernel 1 (t ^ (-1 / 2 : ℝ) • y) :=
    funext fun y => by rw [heatKernel_eq_mul_heatKernel_one_smul ht y, hc, smul_eq_mul]
  have hsmooth : ContDiffAt ℝ m (fun y : E => heatKernel 1 (t ^ (-1 / 2 : ℝ) • y)) x :=
    ((contDiff_heatKernel 1).comp (contDiff_const_smul _)).contDiffAt
  rw [hK, iteratedFDeriv_const_smul_apply' hsmooth,
    iteratedFDeriv_comp_const_smul _ (contDiff_heatKernel 1), smul_smul, ← pow_add,
    ← rpow_natCast, ← rpow_mul ht]
  congr 2
  push_cast
  ring

/-- **Parabolic scaling of the spatial derivatives of the heat kernel.** For `r > 0` and every
time `t`, `D^m K_{r² t}(r x) = r^(-(n + m)) D^m K_t(x)`, where `n = dim E`. -/
theorem iteratedFDeriv_heatKernel_sq_mul_smul {r : ℝ} (hr : 0 < r) (m : ℕ) (t : ℝ) (x : E) :
    iteratedFDeriv ℝ m (heatKernel (r ^ 2 * t)) (r • x) =
      r⁻¹ ^ (finrank ℝ E + m) • iteratedFDeriv ℝ m (heatKernel t) x := by
  have hK : heatKernel (r ^ 2 * t) = fun y : E => r⁻¹ ^ finrank ℝ E • heatKernel t (r⁻¹ • y) :=
    funext fun y => by
      rw [heatKernel_mul_eq_mul_heatKernel_smul (sq_nonneg r) y, sqrt_sq hr.le, smul_eq_mul]
  have hsmooth : ContDiffAt ℝ m (fun y : E => heatKernel t (r⁻¹ • y)) (r • x) :=
    ((contDiff_heatKernel t).comp (contDiff_const_smul _)).contDiffAt
  rw [hK, iteratedFDeriv_const_smul_apply' hsmooth, iteratedFDeriv_comp_const_smul_apply,
    smul_smul, ← pow_add, inv_smul_smul₀ hr.ne']

section TimeDerivatives

/-! ### Time derivatives

By parabolic scaling, `D^m K_s(x) = s^(-a) Ψ(s^(-1/2) x)` with `a = (n + m) / 2` and
`Ψ = D^m K_1`. Differentiating such an expression in `s` gives one of the same shape,
`s^(-(a + 1)) Ψ'(s^(-1/2) x)` with `Ψ'(y) = -a Ψ(y) - (1/2) DΨ(y) y`. Since `Ψ` has Gaussian
decay at rate `1 / 8` and that class is closed under `Ψ ↦ Ψ'`
(`exists_gaussianDecay_iteratedDeriv_rpow_smul`), every time derivative has a Gaussian bound. -/

/-- The derivatives of `K_1` have Gaussian decay at rate `1 / 8`. -/
private theorem gaussianDecay_iteratedFDeriv_heatKernel_one (m : ℕ) :
    GaussianDecay (1 / 8) (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ)) := by
  refine ⟨(contDiff_heatKernel 1 (k := ω)).iteratedFDeriv_right le_top, fun i p => ?_⟩
  obtain ⟨C, -, hC⟩ :=
    exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := E) one_pos (i + m) p
  refine ⟨C * (4 * π * 2) ^ (-(finrank ℝ E : ℝ) / 2), fun y => ?_⟩
  rw [norm_iteratedFDeriv_iteratedFDeriv]
  calc (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ (i + m) (heatKernel 1) y‖
      ≤ C * heatKernel (2 * 1) y := hC y
    _ = _ := by
        rw [mul_one, heatKernel_apply]
        ring_nf

/-- **Gaussian bounds on the space-time derivatives of the heat kernel.** For all orders `j` in
time and `m` in space there is a constant `C`, independent of the time, such that
`‖∂ₜ^j D^m K_t(x)‖ ≤ C t^(-(n + m + 2j) / 2) exp(-‖x‖² / (8t))` for all `t > 0` and all `x`,
where `n = dim E`. -/
theorem exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (j m : ℕ) :
    ∃ C, ∀ t, 0 < t → ∀ x : E,
      ‖iteratedDeriv j (fun s => iteratedFDeriv ℝ m (heatKernel s) x) t‖ ≤
        C * t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  obtain ⟨Φ, hΦ, hj⟩ := exists_gaussianDecay_iteratedDeriv_rpow_smul j
    ((finrank ℝ E + m : ℝ) / 2) (gaussianDecay_iteratedFDeriv_heatKernel_one (E := E) m)
  obtain ⟨C, hC⟩ := hΦ.exists_bound 0 0
  refine ⟨C, fun t ht x => ?_⟩
  have heq : (fun s => iteratedFDeriv ℝ m (heatKernel s) x) =ᶠ[nhds t]
      fun s => s ^ (-((finrank ℝ E + m : ℝ) / 2)) •
        iteratedFDeriv ℝ m (heatKernel 1) (s ^ (-1 / 2 : ℝ) • x) :=
    (eventually_gt_nhds ht).mono fun s hs => by
      simp only [iteratedFDeriv_heatKernel_eq_rpow_smul hs.le, neg_div]
  have htwo : (-1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
  have hexp : -(1 / 8) * ‖t ^ (-1 / 2 : ℝ) • x‖ ^ 2 = -‖x‖ ^ 2 / (8 * t) := by
    rw [norm_smul, norm_of_nonneg (by positivity), mul_pow, ← rpow_natCast, ← rpow_mul ht.le,
      htwo, rpow_neg_one]
    field_simp
  have hΦx := hC (t ^ (-1 / 2 : ℝ) • x)
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, hexp] at hΦx
  have hpow :
      t ^ (-((finrank ℝ E + m : ℝ) / 2 + j)) = t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) := by
    congr 1
    ring
  rw [heq.iteratedDeriv_eq, hj x t ht, norm_smul, norm_of_nonneg (by positivity), hpow]
  calc t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * ‖Φ (t ^ (-1 / 2 : ℝ) • x)‖
      ≤ t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * (C * exp (-‖x‖ ^ 2 / (8 * t))) :=
        mul_le_mul_of_nonneg_left hΦx (by positivity)
    _ = _ := by ring

/-- For `t > 0`, the spatial derivative `D^m K_s(x)` of the heat kernel is differentiable in the
time `s` at `s = t`. -/
theorem differentiableAt_iteratedFDeriv_heatKernel {t : ℝ} (ht : 0 < t) (m : ℕ) (x : E) :
    DifferentiableAt ℝ (fun s => iteratedFDeriv ℝ m (heatKernel s) x) t := by
  have heq : (fun s => s ^ (-(finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1) (s ^ (-1 / 2 : ℝ) • x)) =ᶠ[nhds t]
        fun s => iteratedFDeriv ℝ m (heatKernel s) x :=
    (eventually_gt_nhds ht).mono fun s hs => (iteratedFDeriv_heatKernel_eq_rpow_smul hs.le m x).symm
  have hscale : DifferentiableAt ℝ (fun s : ℝ => s ^ (-1 / 2 : ℝ) • x) t :=
    (differentiableAt_id.rpow_const (Or.inl ht.ne')).smul_const x
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq.symm
  exact (differentiableAt_id.rpow_const (Or.inl ht.ne')).smul
    (((contDiff_heatKernel (E := E) (k := ⊤) 1).differentiable_iteratedFDeriv
      (WithTop.coe_lt_top _) _).comp t hscale)

/-- **Parabolic scaling of the space-time derivatives of the heat kernel.** For `r > 0`, every
time `t` and all orders `j` in time and `m` in space, the derivative `∂ₛ^j D^m K_s(r x)` at
`s = r² t` is `r^(-(n + m + 2j))` times `∂ₛ^j D^m K_s(x)` at `s = t`, where `n = dim E`. -/
theorem iteratedDeriv_iteratedFDeriv_heatKernel_sq_mul_smul {r : ℝ} (hr : 0 < r) (j m : ℕ)
    (t : ℝ) (x : E) :
    iteratedDeriv j (fun s => iteratedFDeriv ℝ m (heatKernel s) (r • x)) (r ^ 2 * t) =
      r⁻¹ ^ (finrank ℝ E + m + 2 * j) •
        iteratedDeriv j (fun s => iteratedFDeriv ℝ m (heatKernel s) x) t := by
  have hG : (fun s => iteratedFDeriv ℝ m (heatKernel (r ^ 2 * s)) (r • x)) =
      r⁻¹ ^ (finrank ℝ E + m) • fun s => iteratedFDeriv ℝ m (heatKernel s) x :=
    funext fun s => iteratedFDeriv_heatKernel_sq_mul_smul hr m s x
  have h := congrFun (iteratedDeriv_comp_mul_left j (r ^ 2)
    fun s => iteratedFDeriv ℝ m (heatKernel s) (r • x)) t
  rw [hG, iteratedDeriv_const_smul_field] at h
  have hc : (r ^ 2) ^ j ≠ 0 := by positivity
  rw [← inv_smul_smul₀ hc (iteratedDeriv j _ (r ^ 2 * t)), ← h, smul_smul]
  congr 1
  ring

/-- **The Gaussian bounds on the space-time derivatives of the heat kernel are invariant under
parabolic scaling.** For `r > 0` and `t > 0`, the bound
`‖∂ₛ^j D^m K_s(y)‖ ≤ C s^(-(n + m + 2j) / 2) exp(-‖y‖² / (8s))` of
`TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le` holds at `(y, s) = (r x, r² t)`
if and only if it holds, with the same constant `C`, at `(y, s) = (x, t)`: both sides of the bound
change by the factor `r^(-(n + m + 2j))`, where `n = dim E`. -/
theorem norm_iteratedDeriv_iteratedFDeriv_heatKernel_sq_mul_smul_le_iff {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) (j m : ℕ) (x : E) (C : ℝ) :
    ‖iteratedDeriv j (fun s => iteratedFDeriv ℝ m (heatKernel s) (r • x)) (r ^ 2 * t)‖ ≤
        C * (r ^ 2 * t) ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) *
          exp (-‖r • x‖ ^ 2 / (8 * (r ^ 2 * t))) ↔
      ‖iteratedDeriv j (fun s => iteratedFDeriv ℝ m (heatKernel s) x) t‖ ≤
        C * t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  have hpow : (r ^ 2 * t) ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) =
      r⁻¹ ^ (finrank ℝ E + m + 2 * j) * t ^ (-(finrank ℝ E + m + 2 * j : ℝ) / 2) := by
    rw [mul_rpow (by positivity) ht.le, ← rpow_natCast r 2, ← rpow_mul hr.le, inv_pow,
      ← rpow_natCast, ← rpow_neg hr.le]
    congr 2
    push_cast
    ring
  have hexp : -‖r • x‖ ^ 2 / (8 * (r ^ 2 * t)) = -‖x‖ ^ 2 / (8 * t) := by
    rw [norm_smul, norm_of_nonneg hr.le]
    field_simp
  rw [iteratedDeriv_iteratedFDeriv_heatKernel_sq_mul_smul hr, norm_smul,
    norm_of_nonneg (by positivity), hpow, hexp, mul_left_comm C, mul_assoc]
  exact mul_le_mul_iff_right₀ (by positivity)

end TimeDerivatives

/-- **Scale-invariant Gaussian bounds on the derivatives of the heat kernel.** For every order
`m` there is a constant `C`, independent of the time, such that
`‖D^m K_t(x)‖ ≤ C t^(-(n + m) / 2) exp(-‖x‖² / (8t))` for all `t > 0` and all `x`, where
`n = dim E`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (m : ℕ) :
    ∃ C, ∀ t, 0 < t → ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤
      C * t ^ (-(finrank ℝ E + m : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
  simpa using exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 0 m

/-- **Derivatives of a Gaussian.** For every order `k` there is a constant `C` such that, for
every `c ≥ 0`, `‖D^k exp(-c ‖ξ‖²)‖ ≤ C c^{k/2} exp(-c ‖ξ‖² / 2)`. -/
theorem exists_norm_iteratedFDeriv_exp_neg_mul_norm_sq_le (k : ℕ) :
    ∃ C, ∀ c, 0 ≤ c → ∀ ξ : E,
      ‖iteratedFDeriv ℝ k (fun ξ ↦ exp (-(c * ‖ξ‖ ^ 2))) ξ‖ ≤
        C * √c ^ k * exp (-(c * ‖ξ‖ ^ 2) / 2) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) k
  set a : ℝ := π ^ ((finrank ℝ E : ℝ) / 2)
  set G : E → ℝ := fun η ↦ exp (-‖η‖ ^ 2)
  -- The unit Gaussian `exp(-‖η‖²)` is `π^(n/2) K_{1/4}(η)`.
  have hG : G = fun η ↦ a • heatKernel (1 / 4) η := by
    funext η
    rw [heatKernel_apply, smul_eq_mul, ← mul_assoc, show 4 * π * (1 / 4) = π by ring,
      show -‖η‖ ^ 2 / (4 * (1 / 4)) = -‖η‖ ^ 2 by ring, neg_div, rpow_neg pi_pos.le,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hK : ContDiff ℝ k (heatKernel (1 / 4) : E → ℝ) := contDiff_heatKernel _
  refine ⟨a * (C * (1 / 4) ^ (-(finrank ℝ E + k : ℝ) / 2)), fun c hc ξ ↦ ?_⟩
  -- `exp(-c ‖ξ‖²)` is the unit Gaussian at `√c ξ`.
  have hfun : (fun ξ : E ↦ exp (-(c * ‖ξ‖ ^ 2))) = fun ξ ↦ G (√c • ξ) := by
    funext ξ
    simp only [G, norm_smul, mul_pow, norm_of_nonneg (sqrt_nonneg c), sq_sqrt hc]
  have he : -‖√c • ξ‖ ^ 2 / (8 * (1 / 4)) = -(c * ‖ξ‖ ^ 2) / 2 := by
    rw [norm_smul, mul_pow, norm_of_nonneg (sqrt_nonneg c), sq_sqrt hc]
    ring
  have hb := he ▸ hC (1 / 4) (by norm_num) (√c • ξ)
  rw [hfun, iteratedFDeriv_comp_const_smul _ (hG ▸ hK.const_smul a)]
  beta_reduce
  rw [hG, iteratedFDeriv_const_smul_apply' hK.contDiffAt, norm_smul, norm_smul, norm_pow,
    norm_of_nonneg (sqrt_nonneg c), norm_of_nonneg (by positivity)]
  calc √c ^ k * (a * ‖iteratedFDeriv ℝ k (heatKernel (1 / 4)) (√c • ξ)‖)
      ≤ √c ^ k * (a * (C * (1 / 4) ^ (-(finrank ℝ E + k : ℝ) / 2) *
          exp (-(c * ‖ξ‖ ^ 2) / 2))) := by
        gcongr
    _ = _ := by ring

/-- The Gaussian `exp(-‖x‖² / (8t))` is `(8πt)^(n/2) K_{2t}(x)`. -/
private theorem exp_neg_norm_sq_div_eq_mul_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    exp (-‖x‖ ^ 2 / (8 * t)) = (8 * π * t) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (2 * t) x := by
  have hc : 4 * π * (2 * t) = 8 * π * t := by ring
  have he : -‖x‖ ^ 2 / (4 * (2 * t)) = -‖x‖ ^ 2 / (8 * t) := by ring
  rw [heatKernel_apply, ← mul_assoc, hc, he, neg_div (2 : ℝ),
    rpow_neg (by positivity), mul_inv_cancel₀ (by positivity), one_mul]

/-- **Scale-invariant Gaussian bounds on the derivatives of the heat kernel**, against the heat
kernel at the doubled time. For every order `m` there is a constant `C > 0`, independent of the
time, such that `‖D^m K_t(x)‖ ≤ C t^(-m / 2) K_{2t}(x)` for all `t > 0` and all `x`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (m : ℕ) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ C * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) x := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) m
  refine ⟨max C 1 * (8 * π) ^ ((finrank ℝ E : ℝ) / 2), by positivity, fun t ht x => ?_⟩
  have hexp : t ^ (-(finrank ℝ E + m : ℝ) / 2) * t ^ ((finrank ℝ E : ℝ) / 2) =
      t ^ (-(m : ℝ) / 2) := by
    rw [← rpow_add ht]
    congr 1
    ring
  calc ‖iteratedFDeriv ℝ m (heatKernel t) x‖
      ≤ C * t ^ (-(finrank ℝ E + m : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := hC t ht x
    _ ≤ max C 1 * t ^ (-(finrank ℝ E + m : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * t)) := by
        gcongr
        exact le_max_left C 1
    _ = _ := by
        rw [exp_neg_norm_sq_div_eq_mul_heatKernel ht, mul_rpow (by positivity) ht.le, ← hexp]
        ring

/-- On the time interval `(t₀ / 2, 2 * t₀]`, each spatial derivative of the heat kernel is
dominated by a fixed multiple of the heat kernel at time `4 * t₀`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_mul_heatKernel_Ioc {t₀ : ℝ} (ht₀ : 0 < t₀)
    (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t, t₀ / 2 < t → t ≤ 2 * t₀ → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ B * heatKernel (4 * t₀) x := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
  let d : ℝ := finrank ℝ E
  refine ⟨C * (t₀ / 2) ^ (-(m : ℝ) / 2) * 4 ^ (d / 2), by positivity, fun t ht₁ ht₂ x ↦ ?_⟩
  have ht : 0 < t := (half_pos ht₀).trans ht₁
  have hp : t ^ (-(m : ℝ) / 2) ≤ (t₀ / 2) ^ (-(m : ℝ) / 2) :=
    rpow_le_rpow_of_nonpos (half_pos ht₀) ht₁.le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by positivity))
  have hK : heatKernel (2 * t) x ≤ 4 ^ (d / 2) * heatKernel (4 * t₀) x := by
    refine (heatKernel_le_mul_heatKernel (s := 2 * t) (s' := 4 * t₀) (by positivity)
      (by linarith) x).trans ?_
    have hratio : 4 * t₀ / (2 * t) ≤ 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hratio (by positivity))
      (heatKernel_pos (by positivity) x).le
  calc
    ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ C * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) x :=
      hC t ht x
    _ ≤ C * (t₀ / 2) ^ (-(m : ℝ) / 2) * (4 ^ (d / 2) * heatKernel (4 * t₀) x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hC₀.le) hK
        (heatKernel_pos (by positivity) x).le (by positivity)
    _ = _ := by ring

/-- On the time interval `(t₀ / 2, 2 * t₀]`, the spatial derivatives of the heat kernel of a
fixed order are uniformly bounded in space and time. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_Ioc {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t, t₀ / 2 < t → t ≤ 2 * t₀ →
      ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ B := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_heatKernel_Ioc (E := E) ht₀ m
  exact ⟨_, by positivity, fun t ht₁ ht₂ x ↦ (hC t ht₁ ht₂ x).trans
    (mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) x) hC₀)⟩

/-- **Scale-invariant weighted Gaussian bounds on the derivatives of the heat kernel.** For every
order `m` and every `α ≥ 0` there is a constant `C > 0`, independent of the time, with
`‖D^m K_t(x)‖ ‖x‖^α ≤ C t^((α - m)/2) K_{4t}(x)` for all `t > 0` and all `x`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t → ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α ≤
      C * t ^ ((α - m) / 2) * heatKernel (4 * t) x := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) hα
  refine ⟨C₁ * C₂ * 2 ^ (α / 2), by positivity, fun t ht x => ?_⟩
  have h4 : 2 * (2 * t) = 4 * t := by ring
  have hpow : t ^ (-(m : ℝ) / 2) * (2 * t) ^ (α / 2) = 2 ^ (α / 2) * t ^ ((α - m) / 2) := by
    rw [mul_rpow (by norm_num) ht.le, mul_left_comm, ← rpow_add ht]
    ring_nf
  calc ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α
      ≤ C₁ * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) x * ‖x‖ ^ α := by
        gcongr
        exact hC₁ t ht x
    _ = C₁ * t ^ (-(m : ℝ) / 2) * (‖x‖ ^ α * heatKernel (2 * t) x) := by ring
    _ ≤ C₁ * t ^ (-(m : ℝ) / 2) * (C₂ * (2 * t) ^ (α / 2) * heatKernel (2 * (2 * t)) x) :=
        mul_le_mul_of_nonneg_left (hC₂ (2 * t) (by positivity) x) (by positivity)
    _ = C₁ * C₂ * (t ^ (-(m : ℝ) / 2) * (2 * t) ^ (α / 2)) * heatKernel (2 * (2 * t)) x := by
        ring
    _ = _ := by rw [hpow, h4]; ring

/-- Weighted spatial derivatives of the heat kernel are uniformly bounded in space locally
in positive time. In particular, integrating against an arbitrary finite measure needs no
moment condition. -/
theorem exists_eventually_norm_iteratedFDeriv_heatKernel_mul_rpow_le {t : ℝ} (ht : 0 < t) (k : ℕ)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ B : ℝ, ∀ᶠ v in nhds t, ∀ z : E,
      ‖iteratedFDeriv ℝ k (heatKernel v) z‖ * ‖z‖ ^ α ≤ B := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le
    (E := E) k hα
  let b : ℝ → ℝ := fun v ↦ C * v ^ ((α - k) / 2) *
    (4 * π * (4 * v)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hb : ContinuousAt b t := by
    have hv : ContinuousAt (fun v : ℝ ↦ v ^ ((α - k) / 2)) t :=
      continuousAt_id.rpow_const (Or.inl ht.ne')
    have hs : ContinuousAt (fun v : ℝ ↦ 4 * π * (4 * v)) t := by
      fun_prop
    exact (continuousAt_const.mul hv).mul (hs.rpow_const (Or.inl (by positivity)))
  refine ⟨b t + 1, ?_⟩
  filter_upwards [eventually_gt_nhds ht, hb.eventually (eventually_lt_nhds (lt_add_one (b t)))]
    with v hv hbv z
  exact ((hC v hv z).trans (mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) z)
    (by positivity))).trans hbv.le

/-- **Mean value estimate for the time differences of the derivatives of the heat kernel.** For
every order `m` there is a constant `C > 0` such that for `0 < a ≤ b`,
`‖D^m K_b(x) - D^m K_a(x)‖ ≤ C a^(-(n + m + 2)/2) ((8πb)^(n/2) K_{2b}(x)) (b - a)`, where
`n = dim E`. -/
private theorem exists_norm_iteratedFDeriv_heatKernel_sub_le (m : ℕ) :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ ≤
        C * a ^ (-(finrank ℝ E + m + 2 : ℝ) / 2) *
          ((8 * π * b) ^ ((finrank ℝ E : ℝ) / 2) * heatKernel (2 * b) x) * (b - a) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) 1 m
  refine ⟨max C₁ 1, by positivity, fun a b ha hab x => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have _ : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  have _ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- On `[a, b]` the time derivative is at most `C₁ a^(-(n + m + 2)/2) exp(-‖x‖² / (8b))`.
  have hderiv : ∀ s ∈ Icc a b, ‖deriv (fun s => iteratedFDeriv ℝ m (heatKernel s) x) s‖ ≤
      max C₁ 1 * a ^ (-(finrank ℝ E + m + 2 : ℝ) / 2) * exp (-‖x‖ ^ 2 / (8 * b)) := by
    rintro s ⟨has, hsb⟩
    have hs : 0 < s := ha.trans_le has
    have h := hC₁ s hs x
    rw [iteratedDeriv_one, Nat.cast_one, mul_one] at h
    refine h.trans ?_
    gcongr ?_ * ?_ * exp ?_
    · exact le_max_left _ _
    · exact rpow_le_rpow_of_nonpos ha has (by linarith)
    · rw [neg_div, neg_div, neg_le_neg_iff]
      gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (hs : s ∈ Icc a b) => differentiableAt_iteratedFDeriv_heatKernel (ha.trans_le hs.1) m x)
    hderiv
    (convex_Icc a b) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [norm_of_nonneg (sub_nonneg.2 hab), exp_neg_norm_sq_div_eq_mul_heatKernel hb] at hmvt
  exact hmvt

/-- **Time differences of the derivatives of the heat kernel.** For every order `m` and every
`α ≥ 0` there is a constant `C > 0`, independent of the times, such that
`‖D^m K_b(x) - D^m K_a(x)‖ ‖x‖^α ≤ C (b - a) a^((α - m - 2)/2) K_{4b}(x)` whenever
`0 < a ≤ b ≤ 2a`. One time derivative costs a factor `a⁻¹` compared with
`TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a → ∀ x : E,
      ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ * ‖x‖ ^ α ≤
        C * (b - a) * a ^ ((α - m - 2) / 2) * heatKernel (4 * b) x := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_sub_le (E := E) m
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) hα
  set n : ℝ := (finrank ℝ E : ℝ)
  refine ⟨C₁ * C₂ * (16 * π) ^ (n / 2) * 4 ^ (α / 2), by positivity,
    fun a b ha hab hb2 x => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hmvt := hC₁ a b ha hab x
  -- Collect the powers of `b`, then bound them by powers of `a` using `b ≤ 2a`.
  have hpow : (8 * π * b) ^ (n / 2) * (2 * b) ^ (α / 2) ≤
      (16 * π) ^ (n / 2) * 4 ^ (α / 2) * a ^ ((n + α) / 2) := by
    calc (8 * π * b) ^ (n / 2) * (2 * b) ^ (α / 2)
        ≤ (16 * π * a) ^ (n / 2) * (4 * a) ^ (α / 2) := by
          have h₁ : 8 * π * b ≤ 16 * π * a := by nlinarith [pi_pos]
          have h₂ : 2 * b ≤ 4 * a := by linarith
          exact mul_le_mul (rpow_le_rpow (by positivity) h₁ (by positivity))
            (rpow_le_rpow (by positivity) h₂ (by positivity)) (by positivity) (by positivity)
      _ = _ := by
          rw [mul_rpow (by positivity) ha.le, mul_rpow (by norm_num) ha.le, add_div,
            rpow_add ha]
          ring
  have ha' : a ^ (-(n + m + 2) / 2) * a ^ ((n + α) / 2) = a ^ ((α - m - 2) / 2) := by
    rw [← rpow_add ha]
    congr 1
    ring
  calc ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ * ‖x‖ ^ α
      ≤ C₁ * a ^ (-(n + m + 2) / 2) *
          ((8 * π * b) ^ (n / 2) * heatKernel (2 * b) x) * (b - a) * ‖x‖ ^ α := by
        gcongr
    _ = C₁ * a ^ (-(n + m + 2) / 2) * (8 * π * b) ^ (n / 2) * (b - a) *
          (‖x‖ ^ α * heatKernel (2 * b) x) := by ring
    _ ≤ C₁ * a ^ (-(n + m + 2) / 2) * (8 * π * b) ^ (n / 2) * (b - a) *
          (C₂ * (2 * b) ^ (α / 2) * heatKernel (2 * (2 * b)) x) := by
        exact mul_le_mul_of_nonneg_left (hC₂ (2 * b) (by linarith) x)
          (mul_nonneg (by positivity) (sub_nonneg.2 hab))
    _ = C₁ * C₂ * a ^ (-(n + m + 2) / 2) *
          ((8 * π * b) ^ (n / 2) * (2 * b) ^ (α / 2)) * (b - a) * heatKernel (4 * b) x := by
        rw [show 2 * (2 * b) = 4 * b by ring]
        ring
    _ ≤ C₁ * C₂ * a ^ (-(n + m + 2) / 2) *
          ((16 * π) ^ (n / 2) * 4 ^ (α / 2) * a ^ ((n + α) / 2)) * (b - a) *
            heatKernel (4 * b) x := by
        gcongr
        exact (heatKernel_pos (by positivity) x).le
    _ = _ := by
        rw [← ha']
        ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `t > 0` and `α ≥ 0`, the weighted derivative `x ↦ ‖D^m K_t(x)‖ ‖x‖^α` of the heat kernel
is integrable. -/
theorem integrable_norm_iteratedFDeriv_heatKernel_mul_rpow {t : ℝ} (ht : 0 < t) (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) :
    Integrable fun x : E => ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x‖ * ‖x‖ ^ α := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m hα
  refine ((integrable_heatKernel (by positivity : 0 < 4 * t)).const_mul
    (C * t ^ ((α - m) / 2))).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (((contDiff_heatKernel (k := ⊤) t).continuous_iteratedFDeriv le_top).norm.mul
      (continuous_norm.rpow_const fun _ => Or.inr hα)).aestronglyMeasurable
  · rw [norm_of_nonneg (by positivity)]
    exact hC t ht x

/-- For `t > 0` and `α ≥ 0`, the weight `x ↦ ‖x‖^α K_t(x)` is integrable. -/
theorem integrable_norm_rpow_mul_heatKernel {t : ℝ} (ht : 0 < t) {α : ℝ} (hα : 0 ≤ α) :
    Integrable fun x : E => ‖x‖ ^ α * heatKernel t x := by
  refine (integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) ht 0 hα).congr
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_iteratedFDeriv_zero, norm_of_nonneg (heatKernel_pos ht x).le, mul_comm]

/-- For `t > 0`, a continuous linear map is integrable against `K_t`. -/
theorem integrable_heatKernel_smul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) (L : E →L[ℝ] F) : Integrable fun y : E ↦ heatKernel t y • L y := by
  refine ((integrable_norm_rpow_mul_heatKernel (E := E) ht zero_le_one).const_mul
    ‖L‖).mono' ((contDiff_heatKernel (k := 0) t).continuous.smul L.continuous).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, norm_of_nonneg (heatKernel_pos ht y).le, rpow_one, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm y) (heatKernel_pos ht y).le

variable (E) in
/-- The **absolute moment** `M_α = ∫ ‖y‖^α K_1(y) dy` of order `α` of the heat kernel at time one.
It is the constant in the Hölder estimates of heat potentials. -/
def heatKernelMoment (α : ℝ≥0) : ℝ≥0 :=
  ⟨∫ y : E, ‖y‖ ^ (α : ℝ) * heatKernel 1 y,
    integral_nonneg fun y => mul_nonneg (by positivity) (heatKernel_pos one_pos y).le⟩

/-- The defining formula of `TauCeti.heatKernelMoment`. -/
theorem coe_heatKernelMoment (α : ℝ≥0) :
    (heatKernelMoment E α : ℝ) = ∫ y : E, ‖y‖ ^ (α : ℝ) * heatKernel 1 y :=
  (rfl)

/-- **Weighted `L¹` bounds on the derivatives of the heat kernel.** For every order `m` and every
`α ≥ 0` there is a constant `C > 0`, independent of the time, with
`∫ ‖D^m K_t(x)‖ ‖x‖^α dx ≤ C t^((α - m)/2)` for all `t > 0`. Combined with the cancellation
`∫ D^m K_t = 0`, this is the kernel estimate behind Hölder bounds for heat convolutions. -/
theorem exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t, 0 < t →
      ∫ x, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x‖ * ‖x‖ ^ α ≤ C * t ^ ((α - m) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m hα
  refine ⟨C, hC0, fun t ht => ?_⟩
  have h4t : 0 < 4 * t := by positivity
  calc ∫ x, ‖iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x‖ * ‖x‖ ^ α
      ≤ ∫ x, C * t ^ ((α - m) / 2) * heatKernel (4 * t) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrable_heatKernel h4t).const_mul _) (ae_of_all _ (hC t ht))
    _ = C * t ^ ((α - m) / 2) := by rw [integral_const_mul, integral_heatKernel h4t, mul_one]

/-- **Weighted `L¹` bounds on time differences of the derivatives of the heat kernel.** For every
order `m` and every `α ≥ 0` there is a constant `C > 0`, independent of the times, with
`∫ ‖D^m K_b(x) - D^m K_a(x)‖ ‖x‖^α dx ≤ C (b - a) a^((α - m - 2)/2)` whenever `0 < a ≤ b ≤ 2a`.
This is the kernel estimate behind temporal Hölder bounds for heat convolutions. -/
theorem exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ C > 0, ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ *
        ‖x‖ ^ α ≤ C * (b - a) * a ^ ((α - m - 2) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) m hα
  refine ⟨C, hC0, fun a b ha hab hb2 => ?_⟩
  have h4b : 0 < 4 * b := by linarith
  calc ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel b) x - iteratedFDeriv ℝ m (heatKernel a) x‖ *
        ‖x‖ ^ α
      ≤ ∫ x, C * (b - a) * a ^ ((α - m - 2) / 2) * heatKernel (4 * b) x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((integrable_heatKernel h4b).const_mul _) (ae_of_all _ (hC a b ha hab hb2))
    _ = C * (b - a) * a ^ ((α - m - 2) / 2) := by
        rw [integral_const_mul, integral_heatKernel h4b, mul_one]

/-- **Scale-invariant `L¹` bounds on the derivatives of the heat kernel.** For every order `m`
there is a constant `C`, independent of the time, such that `‖D^m K_t‖_{L¹} ≤ C t^(-m / 2)` for
all `t > 0`. -/
theorem exists_integral_norm_iteratedFDeriv_heatKernel_le (m : ℕ) :
    ∃ C, ∀ t, 0 < t → ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ C * t ^ (-(m : ℝ) / 2) := by
  obtain ⟨C, -, hC⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m le_rfl
  exact ⟨C, fun t ht => by simpa using hC t ht⟩

/-- On the time interval `(t₀ / 2, 2 * t₀]`, the spatial derivatives of the heat kernel of a
fixed order have uniformly bounded `L¹` norms. -/
theorem exists_integral_norm_iteratedFDeriv_heatKernel_le_Ioc {t₀ : ℝ} (ht₀ : 0 < t₀) (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t, t₀ / 2 < t → t ≤ 2 * t₀ →
      ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ B := by
  obtain ⟨B, hB₀, hB⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_heatKernel_Ioc (E := E) ht₀ m
  refine ⟨B, hB₀, fun t ht₁ ht₂ ↦ ?_⟩
  have ht : 0 < t := (half_pos ht₀).trans ht₁
  have h4t₀ : 0 < 4 * t₀ := by positivity
  calc
    ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ ≤ ∫ x : E, B * heatKernel (4 * t₀) x :=
      integral_mono (integrable_iteratedFDeriv_heatKernel ht m).norm
        ((integrable_heatKernel h4t₀).const_mul B) (hB t ht₁ ht₂)
    _ = B := by rw [integral_const_mul, integral_heatKernel h4t₀, mul_one]

/-- **The derivatives of the heat kernel have integral zero.** For every order `m ≥ 1` and every
`t > 0`, `∫ D^m K_t = 0`. -/
@[simp]
theorem integral_iteratedFDeriv_heatKernel_eq_zero {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : m ≠ 0) :
    ∫ x : E, iteratedFDeriv ℝ m (heatKernel t) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hD := contDiff_heatKernel (E := E) t (k := ⊤)
  ext v
  rw [ContinuousMultilinearMap.integral_apply (integrable_iteratedFDeriv_heatKernel ht (k + 1)),
    zero_apply]
  -- `D^(k+1) K_t(x) v` is the derivative in the direction `v 0` of `y ↦ D^k K_t(y) (tail v)`.
  set h : E → ℝ := fun y => iteratedFDeriv ℝ k (heatKernel t) y (Fin.tail v)
  have hh : Differentiable ℝ h := fun y =>
    (hD.differentiable_iteratedFDeriv (WithTop.coe_lt_top _) y).continuousMultilinear_apply_const _
  have hderiv : ∀ x, iteratedFDeriv ℝ (k + 1) (heatKernel t) x v = fderiv ℝ h x (v 0) := fun x =>
    (hD.differentiable_iteratedFDeriv (WithTop.coe_lt_top _) x).iteratedFDeriv_succ_apply_left'
  have hint : ∀ m, Integrable fun x => iteratedFDeriv ℝ m (heatKernel t : E → ℝ) x := fun m =>
    integrable_iteratedFDeriv_heatKernel ht m
  simp only [hderiv]
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := fun _ : E => (1 : ℝ))
    (g := h) (v := v 0) (by simp)
    (by simpa [← hderiv] using
      (ContinuousMultilinearMap.apply ℝ _ ℝ v).integrable_comp (hint (k + 1)))
    (by simpa using (ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.tail v)).integrable_comp (hint k))
    (fun x _ => differentiableAt_const _) (fun x _ => hh x)

/-- **The first moment of the heat kernel vanishes.** For every time `t` and every continuous
linear map `L`, `∫ K_t(y) L y dy = 0`, since `K_t` is even. -/
theorem integral_heatKernel_smul_apply_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (t : ℝ) (L : E →L[ℝ] F) : ∫ y, heatKernel t y • L y = 0 :=
  integral_eq_zero_of_odd (Filter.Eventually.of_forall fun y ↦ by simp [heatKernel_neg])

/-- **Exact parabolic scaling of the weighted `L¹` norms of the derivatives of the heat kernel.**
For `t > 0`, every order `m` and every real `α`,
`∫ ‖D^m K_t(x)‖ ‖x‖^α dx = t^((α - m) / 2) ∫ ‖D^m K_1(x)‖ ‖x‖^α dx`. On a nontrivial space and
for `α ≥ 0`, where the integral at `t = 1` is positive
(`TauCeti.integral_norm_iteratedFDeriv_heatKernel_mul_rpow_pos`), the power of `t` in
`TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le` cannot be improved. When the
integrand is not integrable both sides are `0`, by the convention for the Bochner integral. -/
theorem integral_norm_iteratedFDeriv_heatKernel_mul_rpow {t : ℝ} (ht : 0 < t) (m : ℕ) (α : ℝ) :
    ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α =
      t ^ ((α - m) / 2) * ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel 1) x‖ * ‖x‖ ^ α := by
  set s : ℝ := t ^ (-1 / 2 : ℝ) with hs_def
  have hs : 0 < s := rpow_pos_of_pos ht _
  have hsα : s ^ α = t ^ (-1 / 2 * α) := by rw [hs_def, ← rpow_mul ht.le]
  have hsn : s ^ finrank ℝ E = t ^ (-(finrank ℝ E : ℝ) / 2) := by
    rw [hs_def, ← rpow_natCast, ← rpow_mul ht.le]
    congr 1
    ring
  have hpt : ∀ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α =
      t ^ ((α - finrank ℝ E - m) / 2) *
        (‖iteratedFDeriv ℝ m (heatKernel 1) (s • x)‖ * ‖s • x‖ ^ α) := by
    intro x
    have hpow : t ^ ((α - finrank ℝ E - m) / 2) * t ^ (-1 / 2 * α) =
        t ^ (-(finrank ℝ E + m : ℝ) / 2) := by
      rw [← rpow_add ht]
      ring_nf
    rw [iteratedFDeriv_heatKernel_eq_rpow_smul ht.le, ← hs_def, norm_smul,
      norm_of_nonneg (rpow_pos_of_pos ht _).le, norm_smul, norm_of_nonneg hs.le,
      mul_rpow hs.le (norm_nonneg x), hsα, ← hpow]
    ring
  have hsub : ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel 1) (s • x)‖ * ‖s • x‖ ^ α =
      t ^ ((finrank ℝ E : ℝ) / 2) * ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel 1) x‖ * ‖x‖ ^ α := by
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun y : E => ‖iteratedFDeriv ℝ m (heatKernel 1) y‖ * ‖y‖ ^ α) s (hR := hs.le),
      smul_eq_mul, hsn, ← rpow_neg ht.le]
    congr 2
    ring
  simp_rw [hpt]
  rw [integral_const_mul, hsub, ← mul_assoc, ← rpow_add ht]
  ring_nf

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The derivatives of the heat kernel do not vanish identically.** On a nontrivial space, for
`t > 0` and every order `m`, `D^m K_t(x) ≠ 0` at some point `x`. -/
theorem exists_iteratedFDeriv_heatKernel_ne_zero [Nontrivial E] {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∃ x : E, iteratedFDeriv ℝ m (heatKernel t) x ≠ 0 := by
  borelize E
  -- A derivative that vanished identically would make the derivative of the order below a
  -- nonzero integrable constant.
  induction m with
  | zero =>
    refine ⟨0, fun h => (heatKernel_pos ht (0 : E)).ne' ?_⟩
    simpa using congrArg norm h
  | succ m ih =>
    obtain ⟨x₀, hx₀⟩ := ih
    by_contra! h
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) :=
      (contDiff_heatKernel (k := ⊤) t).differentiable_iteratedFDeriv (WithTop.coe_lt_top _)
    have hconst : iteratedFDeriv ℝ m (heatKernel t : E → ℝ) =
        fun _ => iteratedFDeriv ℝ m (heatKernel t) x₀ :=
      funext fun x => is_const_of_fderiv_eq_zero hdiff
        (fun y => norm_eq_zero.1 (by rw [norm_fderiv_iteratedFDeriv, h y, norm_zero])) x x₀
    have hint := integrable_iteratedFDeriv_heatKernel (E := E) ht m
    rw [hconst, integrable_const_iff_isFiniteMeasure hx₀] at hint
    exact measure_ne_top (volume : Measure E) univ
      (measure_univ_of_isAddLeftInvariant (volume : Measure E))

/-- On a nontrivial space, for `t > 0`, every order `m` and every `α ≥ 0`, the weighted `L¹` norm
`∫ ‖D^m K_t(x)‖ ‖x‖^α dx` is positive. -/
theorem integral_norm_iteratedFDeriv_heatKernel_mul_rpow_pos [Nontrivial E] {t : ℝ} (ht : 0 < t)
    (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 < ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α := by
  have hD : Continuous (iteratedFDeriv ℝ m (heatKernel t : E → ℝ)) :=
    (contDiff_heatKernel (k := ⊤) t).continuous_iteratedFDeriv le_top
  -- `D^m K_t` is nonzero on a nonempty open set, which contains a point other than `0`.
  obtain ⟨x, hx, hx0⟩ := (dense_compl_singleton (0 : E)).inter_open_nonempty _
    (isOpen_ne_fun hD continuous_const) (exists_iteratedFDeriv_heatKernel_ne_zero ht m)
  exact integral_pos_of_integrable_nonneg_ne_zero
    (hD.norm.mul (continuous_norm.rpow_const fun _ => Or.inr hα))
    (integrable_norm_iteratedFDeriv_heatKernel_mul_rpow ht m hα) (fun y => by positivity)
    (mul_ne_zero (norm_ne_zero_iff.2 hx) (rpow_pos_of_pos (norm_pos_iff.2 hx0) α).ne')

/-- **Time integrability of the weighted `L¹` norms of the derivatives of the heat kernel.** On a
nontrivial space, for `α ≥ 0` and `T > 0`, the function `t ↦ ∫ ‖D^m K_t(x)‖ ‖x‖^α dx` is
integrable on `(0, T]` exactly when `m < α + 2`. In heat potentials the weight `‖x‖^α` comes from
the Hölder seminorm of order `α` of the datum, so for `m = 2` time integrability needs `α > 0`. -/
theorem integrableOn_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_iff [Nontrivial E] (m : ℕ)
    {α : ℝ} (hα : 0 ≤ α) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => ∫ x : E, ‖iteratedFDeriv ℝ m (heatKernel t) x‖ * ‖x‖ ^ α) (Ioc 0 T) ↔
      (m : ℝ) < α + 2 := by
  have hc := integral_norm_iteratedFDeriv_heatKernel_mul_rpow_pos (E := E) one_pos m hα
  rw [integrableOn_congr_fun (fun t (ht : t ∈ Ioc 0 T) =>
      integral_norm_iteratedFDeriv_heatKernel_mul_rpow ht.1 m α)
    measurableSet_Ioc, integrableOn_Ioc_iff_integrableOn_Ioo, IntegrableOn,
    integrable_mul_const_iff (isUnit_iff_ne_zero.2 hc.ne'), ← IntegrableOn,
    intervalIntegral.integrableOn_Ioo_rpow_iff hT]
  constructor <;> intro h <;> linarith

/-- **The second derivatives of the heat kernel are not integrable in space-time near `t = 0`.**
On a nontrivial space, `∫₀^T ‖D²K_t‖_{L¹} dt = ∞` for every `T > 0`, since
`‖D²K_t‖_{L¹} = t⁻¹ ‖D²K_1‖_{L¹}`. So the second derivatives of the Duhamel potential
`∫₀^t K_{t-s} ⋆ f(s) ds` of a bounded datum `f` are not controlled by `‖f‖_∞` through the
absolute values of the kernel: estimates of them rest on the cancellation `∫ D²K_t = 0`
(`TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero`) together with the Hölder continuity of
`f`, for which the weighted norms are time integrable
(`TauCeti.integrableOn_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_iff`). -/
theorem not_integrableOn_integral_norm_iteratedFDeriv_two_heatKernel [Nontrivial E] {T : ℝ}
    (hT : 0 < T) :
    ¬ IntegrableOn (fun t => ∫ x : E, ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖) (Ioc 0 T) := by
  simpa using (integrableOn_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_iff (E := E) 2
    le_rfl hT).not

end TauCeti
