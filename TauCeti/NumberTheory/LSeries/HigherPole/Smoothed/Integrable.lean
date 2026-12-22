/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.Smoothed.Boundary
public import TauCeti.NumberTheory.LSeries.HigherPole.WeightedLaplace
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Integrability in Delange's smoothing argument

`integrableOn_delangeWeight_mul_exp_mul_squaredSinc_sub` proves that a nonnegative function
with Laplace transform satisfying `PoleBoundary` has integrable smoothing on `[0, ∞)`
after weighting by `delangeWeight` and normalizing by `exp (-a * t)`, for every bandwidth
and center.
`PoleBoundary.exists_tendsto_integral_regularizedRemainder_mul_triangle` gives the boundary limit of
the regularized remainder integrated against the Fourier triangle and phase, with a locally
integrable trace. The theorem
`PoleBoundary.exists_integrableOn_and_integral_delangeWeight_mul_squaredSinc_sub_eq` uses this trace
to identify the undamped, model-subtracted smoothing with a boundary integral.

See H. Delange, *Généralisation du théorème de Ikehara* (1954), §3.3.4.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace TauCeti

open HigherPoleTauberian

namespace HigherPoleTauberian

/-- Under `PoleBoundary`, there is a locally integrable trace of `regularizedRemainder`
that gives the limit of its integrals against the Fourier triangle and phase,
for every bandwidth magnitude and center. -/
theorem PoleBoundary.exists_tendsto_integral_regularizedRemainder_mul_triangle
    {F : ℂ → ℂ} {a A : ℝ} {k : ℕ} (h : PoleBoundary F a k A) :
    ∃ b : ℝ → ℂ, (∀ L : ℝ, 0 < L → IntegrableOn b (Icc (-L) L)) ∧ ∀ ell T : ℝ,
      Tendsto (fun ε : ℝ ↦ ∫ y in (-(2 * |ell|))..(2 * |ell|),
        regularizedRemainder F a k A ((a : ℂ) + ε + y * I) *
          (((1 - |y| / (2 * |ell|) : ℝ) : ℂ) * cexp (I * y * T)))
        (𝓝[>] 0) (𝓝 (∫ y in (-(2 * |ell|))..(2 * |ell|),
          b y * (((1 - |y| / (2 * |ell|) : ℝ) : ℂ) * cexp (I * y * T)))) := by
  obtain ⟨b, hb⟩ := regularizedBoundaryL1 h
  refine ⟨b, fun L hL ↦ (hb L hL).1, fun ell T ↦ ?_⟩
  rcases eq_or_ne ell 0 with rfl | hell
  · simp
  set L : ℝ := 2 * |ell| with hL_def
  have hL : 0 < L := by
    rw [hL_def]
    exact mul_pos (by norm_num) (abs_pos.mpr hell)
  have hle : -L ≤ L := by linarith
  obtain ⟨hb_int, hb_lim⟩ := hb L hL
  let m : ℝ → ℂ := fun y ↦ ((1 - |y| / L : ℝ) : ℂ) * cexp (I * y * T)
  have hm : Continuous m := by fun_prop
  have hm_bound : ∀ᵐ y ∂volume.restrict (Icc (-L) L), ‖m y‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [m, norm_mul, norm_real, Real.norm_eq_abs, norm_exp, mul_re, I_re, I_im,
      ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    rw [hL_def]
    exact abs_one_sub_abs_div_le_one (ell := |ell|) (abs_le.mpr hy)
  have hε_int : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      IntegrableOn (fun y : ℝ ↦ regularizedRemainder F a k A ((a : ℂ) + ε + y * I))
        (Icc (-L) L) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (h.interior.differentiableOn.continuous_regularizedRemainder_of_pos hε)
      |>.continuousOn.integrableOn_Icc
  simp only [intervalIntegral.integral_of_le hle, restrict_Ioc_eq_restrict_Icc]
  exact tendsto_integral_mul_of_integral_norm_sub hε_int hb_int
    hm.aestronglyMeasurable hm_bound hb_lim

end HigherPoleTauberian

/-- Split `exp (-(a + ε) * t)` into the boundary weight and the positive damping,
  cancelling the model factor `exp (a * t)`. -/
private theorem delange_damping_eq (k : ℕ) (a A ε ell T x t : ℝ) :
    Real.exp (-(a + ε) * t) *
        (delangeWeight k t * (x - A / k.factorial * (Real.exp (a * t) * t ^ k))) *
        squaredSinc ell (t - T) =
      Real.exp (-ε * t) * ((delangeWeight k t * Real.exp (-a * t) * x -
        A / k.factorial * (delangeWeight k t * t ^ k)) * squaredSinc ell (t - T)) := by
  have hadd : -(a + ε) * t = -ε * t + -a * t := by ring
  have hzero : -a * t + a * t = 0 := by ring
  have hcancel : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add, hzero, Real.exp_zero]
  rw [hadd, Real.exp_add]
  linear_combination
    -Real.exp (-ε * t) * delangeWeight k t * (A / k.factorial) * t ^ k *
      squaredSinc ell (t - T) * hcancel

namespace HigherPoleTauberian.PoleBoundary

/-- For an almost everywhere nonnegative input on the positive half-line whose Laplace
transform is `F` to the right of `a`, with `F` satisfying `PoleBoundary`, the smoothing is
integrable at every center. Its undamped, model-subtracted integral equals the real part of
the normalized boundary Fourier integral against the triangle, at the bandwidth magnitude. -/
theorem exists_integrableOn_and_integral_delangeWeight_mul_squaredSinc_sub_eq
    {α : ℝ → ℝ} {F : ℂ → ℂ} {a A : ℝ} {k : ℕ} (h : PoleBoundary F a k A)
    (hF : ∀ s : ℂ, a < s.re → HasLaplace (fun t ↦ (α t : ℂ)) s (F s))
    (hα : 0 ≤ᵐ[volume.restrict (Ioi 0)] α) :
    ∃ b : ℝ → ℂ, (∀ L : ℝ, 0 < L → IntegrableOn b (Icc (-L) L)) ∧
      ∀ ell T : ℝ,
        IntegrableOn (fun t ↦ delangeWeight k t * Real.exp (-a * t) * α t *
          squaredSinc |ell| (t - T)) (Ioi 0) ∧
        (∫ t in Ioi 0, (delangeWeight k t * Real.exp (-a * t) * α t -
          A / k.factorial * (delangeWeight k t * t ^ k)) * squaredSinc |ell| (t - T)) =
          (1 / (2 * (π : ℂ)) * ∫ y in (-(2 * |ell|))..(2 * |ell|),
            b y * (((1 - |y| / (2 * |ell|) : ℝ) : ℂ) * cexp (I * y * T))).re := by
  obtain ⟨b, hb_int, hb⟩ := h.exists_tendsto_integral_regularizedRemainder_mul_triangle
  refine ⟨b, hb_int, fun ell T ↦ ?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine integrableOn_and_integral_delangeWeight_mul_sub_mul_pow_mul_squaredSinc_eq_of_tendsto
    k hα ?_ ?_
  · refine hpos.mono fun ε hε ↦ ?_
    refine (integrableOn_exp_mul_delangeWeight_mul_squaredSinc_sub (A := A) k hF hε |ell| T).congr
      (.of_forall fun t ↦ ?_)
    exact delange_damping_eq _ _ _ _ _ _ _ _
  · have hlim := (hb ell T).const_mul (1 / (2 * (π : ℂ)))
    refine ((continuous_re.tendsto _).comp hlim).congr' (hpos.mono fun ε hε ↦ ?_)
    symm
    simp only [Function.comp_apply, ← mul_assoc (regularizedRemainder F a k A _) _ _]
    rw [← integral_exp_mul_delangeWeight_mul_squaredSinc_sub (A := A) k hF hε (abs_nonneg ell) T,
      ofReal_re]
    exact integral_congr_ae (.of_forall fun t ↦ (delange_damping_eq _ _ _ _ _ _ _ _).symm)

end HigherPoleTauberian.PoleBoundary

/-- If a nonnegative function on the half-line has Laplace transform `F` to the right of `a`
and `F` satisfies `PoleBoundary F a k A`, its `delangeWeight`-weighted squared-sinc smoothing
at `a` is integrable on `[0, ∞)` for every bandwidth and center. -/
theorem integrableOn_delangeWeight_mul_exp_mul_squaredSinc_sub {α : ℝ → ℝ} {F : ℂ → ℂ}
    {a A : ℝ} {k : ℕ}
    (hF : ∀ s : ℂ, a < s.re → HasLaplace (fun t ↦ (α t : ℂ)) s (F s))
    (h : PoleBoundary F a k A) (hα : 0 ≤ᵐ[volume.restrict (Ioi 0)] α) (ell T : ℝ) :
    IntegrableOn (fun t ↦ delangeWeight k t * Real.exp (-a * t) * α t *
      squaredSinc ell (t - T)) (Ici 0) := by
  rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
  obtain ⟨_, -, hb⟩ := h.exists_integrableOn_and_integral_delangeWeight_mul_squaredSinc_sub_eq hF hα
  have hi := (hb ell T).1
  have hk : Continuous (fun t : ℝ ↦ squaredSinc ell (t - T)) := by
    fun_prop [continuous_squaredSinc]
  have hi_abs : Integrable (fun t ↦ |squaredSinc ell (t - T)| •
      (delangeWeight k t * Real.exp (-a * t) * α t)) (volume.restrict (Ioi 0)) := by
    refine hi.congr (.of_forall fun t ↦ ?_)
    simp only [squaredSinc_abs_left, smul_eq_mul, mul_comm |squaredSinc ell (t - T)|]
  exact ((integrable_smul_iff_abs_smul hk.aestronglyMeasurable).mpr hi_abs).congr
    (.of_forall fun t ↦ by simp only [smul_eq_mul, mul_comm (squaredSinc ell (t - T))])

end TauCeti
