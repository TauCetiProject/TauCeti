/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fourier decay of amplitudes with a complex phase divided by a small parameter

Let `V` be a finite-dimensional real inner product space, `c, q : V → ℂ` smooth, with `c` vanishing
off a compact set `K`, and `a ∈ ℂ`. The function `c · exp (q / a)` oscillates and decays at the
scale `a`; its Fourier transform decays like `(‖a‖ (1 + ‖b‖))⁻¹` to every order, with a constant
times any bound for `|exp (q / a)|` on `K`. Here `q` may have any real part, so `exp (q / a)` may
be a Gaussian of width `‖a‖`.

One integration by parts in the direction `v = b / ‖b‖` multiplies the Fourier transform at `b` of
`c · exp (q / a)` by `a (i + 2πi ⟪b, v⟫)`, a number of norm at least `‖a‖ (1 + ‖b‖)`, and turns
`c · exp (q / a)` into `(a (i c + ∂_v c) + c ∂_v q) · exp (q / a)`: a function of the same kind,
whose amplitude depends smoothly on `v` and `a` as further parameters. Induction on the order, with
the parameters carried along, gives a constant that is uniform in bounded parameters.

## Main results

* `TauCeti.mul_norm_fourier_mul_exp_div_le`: one integration by parts.
* `TauCeti.exists_pow_mul_norm_fourier_mul_exp_div_le`: for amplitudes and phases depending
  smoothly on a parameter `s` of a proper normed space, for every `M` there is `C` such that
  `(‖a‖ (1 + ‖b‖)) ^ M |𝓕 (c(s, ·) exp (q(s, ·) / a)) b| ≤ C D` for `‖s‖ ≤ 1`, `‖a‖ ≤ 1` and every
  bound `D` of `|exp (q(s, ·) / a)|` on `K`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), at commit `bc0e48a9c6`, file
`src/Lib/General/Analysis/FourierTransforms.lean` (`New.one_add_norm_le_norm_I_add_inner`,
`fderiv_mul_exp_div_apply`, `New.norm_fourier_le_of_forall_notMem_eq_zero`,
`New.mul_norm_fourier_le_of_contDiff`, `New.exists_pow_mul_norm_fourier_le`).

## References

* L. Hörmander, *The analysis of linear partial differential operators I*, Springer (1983),
  Theorem 7.7.1.
-/

public section

open Complex Real SchwartzMap FourierTransform MeasureTheory LineDeriv
open scoped ContDiff

namespace TauCeti

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

/-- *One integration by parts* in the direction `v = b / ‖b‖`: for smooth `c, q : V → ℂ` with `c`
vanishing off a compact set `K` and any `a : ℂ`, `‖a‖ (1 + ‖b‖)` times the norm of the Fourier
transform at `b` of `c · exp (q / a)` is at most the norm of the Fourier transform at `b` of
`(a (i c + ∂_v c) + c ∂_v q) · exp (q / a)`. -/
theorem mul_norm_fourier_mul_exp_div_le (hK : IsCompact K) {c q : V → ℂ} (hc : ContDiff ℝ ∞ c)
    (hq : ContDiff ℝ ∞ q) (h_zero : ∀ x ∉ K, c x = 0) (b : V) (a : ℂ) :
    ‖a‖ * (1 + ‖b‖) * ‖𝓕 (fun x ↦ c x * cexp (q x / a)) b‖ ≤
      ‖𝓕 (fun x ↦ (a * (I * c x + fderiv ℝ c x (‖b‖⁻¹ • b)) +
        c x * fderiv ℝ q x (‖b‖⁻¹ • b)) * cexp (q x / a)) b‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  set v : V := ‖b‖⁻¹ • b
  let F : 𝓢(V, ℂ) := HasCompactSupport.toSchwartzMap (f := fun x ↦ c x * cexp (q x / a))
    (.intro hK fun x hx ↦ by simp [h_zero x hx]) (by fun_prop)
  have hF : (F : V → ℂ) = fun x ↦ c x * cexp (q x / a) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  -- `a • (i • F + ∂_v F) = (a (i c + ∂_v c) + c ∂_v q) · exp (q / a)`, by the product rule.
  have h_parts (x : V) :
      (a * (I * c x + fderiv ℝ c x v) + c x * fderiv ℝ q x v) * cexp (q x / a) =
        (a • (I • F + ∂_{v} F)) x := by
    have hc_diff : Differentiable ℝ c := hc.differentiable (by simp)
    have hq_diff : Differentiable ℝ q := hq.differentiable (by simp)
    have h_leibniz : ∂_{v} F x = fderiv ℝ c x v * cexp (q x / a) +
        c x * (cexp (q x / a) * (fderiv ℝ q x v / a)) := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hF]
      simp only [div_eq_mul_inv]
      rw [((hc_diff x).hasFDerivAt.fun_mul ((hq_diff x).hasFDerivAt.mul_const a⁻¹).cexp).fderiv]
      simp [add_comm, mul_comm]
    -- The value of `a • (i • F + ∂_v F)` at `x` is `a (i F x + ∂_v F x)` by definition.
    change _ = a * (I * F x + ∂_{v} F x)
    rw [h_leibniz, hF]
    field
  -- On the Fourier side the operator is multiplication by `a (i + 2πi ⟪b, v⟫)`.
  have h_fourier : 𝓕 (a • (I • F + ∂_{v} F)) b = a * (I + 2 * π * I * inner ℝ b v) * 𝓕 F b := by
    simp (disch := fun_prop) [fourier_lineDerivOp_eq, add_mul, mul_add, mul_assoc]
  -- Its imaginary part is `1 + 2π ‖b‖ ≥ 1 + ‖b‖`.
  have h_factor : 1 + ‖b‖ ≤ ‖(I + 2 * π * I * inner ℝ b v : ℂ)‖ := by
    have h_inner : inner ℝ b v = ‖b‖ := by simp [v, inner_smul_right, field]
    calc 1 + ‖b‖ ≤ 1 + 2 * π * ‖b‖ := by
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg b) (by linarith [two_le_pi])
      _ = (I + 2 * π * I * inner ℝ b v : ℂ).im := by simp [h_inner]
      _ ≤ _ := im_le_norm _
  rw [← hF, funext h_parts, ← fourier_coe, ← fourier_coe, h_fourier, norm_mul, norm_mul]
  gcongr

/-- *Fourier decay* of `c · exp (q / a)`, uniformly in a parameter: let `T` be a proper real normed
space and `c, q : T × V → ℂ` smooth, with `c (s, x) = 0` for `x` off the compact set `K`. For each
`M` there is a `C` such that for `‖s‖ ≤ 1`, `‖a‖ ≤ 1` and every bound `D` of
`|exp (q (s, ·) / a)|` on `K`, the Fourier transform at any `b` of `c (s, ·) · exp (q (s, ·) / a)`,
times `(‖a‖ (1 + ‖b‖)) ^ M`, has norm at most `C D`. -/
theorem exists_pow_mul_norm_fourier_mul_exp_div_le {T : Type u} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [ProperSpace T] (hK : IsCompact K) (M : ℕ) {c q : T × V → ℂ}
    (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q) (h_zero : ∀ (s : T) (x : V), x ∉ K → c (s, x) = 0) :
    ∃ C : ℝ, ∀ (b : V) (s : T) (a : ℂ) (D : ℝ), ‖s‖ ≤ 1 → ‖a‖ ≤ 1 →
      (∀ x ∈ K, ‖cexp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M * ‖𝓕 (fun x ↦ c (s, x) * cexp (q (s, x) / a)) b‖ ≤ C * D := by
  induction M generalizing T with
  | zero =>
    -- Bound the integral by the supremum of the integrand times the volume of `K`.
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ Metric.closedBall (0 : T) 1 ×ˢ K, ‖c p‖ ≤ B :=
      ((isCompact_closedBall 0 1).prod hK).exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨B * volume.real K, fun b s a D hs _ hD ↦ ?_⟩
    rw [pow_zero, one_mul, fourier_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun x hx ↦ by simp [h_zero s x hx], mul_right_comm]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx ↦ by
      simpa using norm_mul_le_of_le (hB (s, x) ⟨mem_closedBall_zero_iff.2 hs, hx⟩) (hD x hx)
  | succ M ih =>
    -- After one integration by parts the amplitude `c'` depends smoothly on `(s, v, a)` and `x`,
    -- and still vanishes off `K`.
    let c' : (T × V × ℂ) × V → ℂ := fun ((s, v, a), x) ↦
      a * (I * c (s, x) + fderiv ℝ (fun y ↦ c (s, y)) x v) +
        c (s, x) * fderiv ℝ (fun y ↦ q (s, y)) x v
    have h_supp (p : T × V × ℂ) (x : V) (hx : x ∉ K) : c' (p, x) = 0 := by
      obtain ⟨s, v, a⟩ := p
      have h_near : (fun y ↦ c (s, y)) =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hK.isClosed.compl_mem_nhds hx) (h_zero s)
      simp [c', h_near.fderiv_eq, h_zero s x hx]
    obtain ⟨C, hC⟩ :=
      ih (c := c') (q := fun ((s, _), x) ↦ q (s, x)) (by fun_prop) (by fun_prop) h_supp
    refine ⟨C, fun b s a D hs ha hD ↦ ?_⟩
    have h_param : ‖(s, ‖b‖⁻¹ • b, a)‖ ≤ 1 := by
      simp [Prod.norm_def, hs, ha, norm_smul, inv_mul_le_one]
    calc (‖a‖ * (1 + ‖b‖)) ^ (M + 1) * ‖𝓕 (fun x ↦ c (s, x) * cexp (q (s, x) / a)) b‖
      _ = (‖a‖ * (1 + ‖b‖)) ^ M *
          (‖a‖ * (1 + ‖b‖) * ‖𝓕 (fun x ↦ c (s, x) * cexp (q (s, x) / a)) b‖) := by
        rw [pow_succ, mul_assoc]
      _ ≤ (‖a‖ * (1 + ‖b‖)) ^ M *
          ‖𝓕 (fun x ↦ c' ((s, ‖b‖⁻¹ • b, a), x) * cexp (q (s, x) / a)) b‖ := by
        gcongr
        exact mul_norm_fourier_mul_exp_div_le hK (by fun_prop) (by fun_prop) (h_zero s) b a
      _ ≤ C * D := hC b (s, ‖b‖⁻¹ • b, a) a D h_param ha hD

end TauCeti
