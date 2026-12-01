/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.Smoothed.Boundary
public import TauCeti.NumberTheory.LSeries.HigherPole.WeightedLaplace
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Integrability in Delange's smoothing argument

`TauCeti.HasLaplace.smoothed_integrand_integrable` uses the damped Fourier identity,
`regularizedBoundaryL1`, and the undamping lemma for the squared-sinc kernel.
`PoleBoundary.tendsto_integral_regularizedRemainder_mul_triangle` pairs the boundary trace
with the Fourier transform of that kernel.

See H. Delange, *Généralisation du théorème de Ikehara* (1954), §3.3.4.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace TauCeti

open HigherPoleTauberian

namespace HigherPoleTauberian

/-- The locally `L¹` trace of `regularizedRemainder` gives the limit of its integrals
against the Fourier triangle and phase, for every bandwidth magnitude and center. -/
theorem PoleBoundary.tendsto_integral_regularizedRemainder_mul_triangle
    {F : ℂ → ℂ} {a A : ℝ} {k : ℕ} (h : PoleBoundary F a k A) :
    ∃ b : ℝ → ℂ, ∀ ell T : ℝ,
      Tendsto (fun ε : ℝ ↦ ∫ y in (-(2 * |ell|))..(2 * |ell|),
        regularizedRemainder F a k A ((a : ℂ) + ε + y * I) *
          ((1 - |y| / (2 * |ell|) : ℝ) : ℂ) * cexp (I * y * T))
        (𝓝[>] 0) (𝓝 (∫ y in (-(2 * |ell|))..(2 * |ell|),
          b y * ((1 - |y| / (2 * |ell|) : ℝ) : ℂ) * cexp (I * y * T))) := by
  obtain ⟨b, hb⟩ := regularizedBoundaryL1 h
  refine ⟨b, fun ell T ↦ ?_⟩
  rcases eq_or_ne ell 0 with rfl | hell
  · simp
  let L : ℝ := 2 * |ell|
  have hL : 0 < L := mul_pos (by norm_num) (abs_pos.mpr hell)
  have hle : -L ≤ L := by linarith
  obtain ⟨hb_int, hb_lim⟩ := hb L hL
  let m : ℝ → ℂ := fun y ↦ ((1 - |y| / L : ℝ) : ℂ) * cexp (I * y * T)
  have hm : Continuous m := by fun_prop
  have hm_bound : ∀ᵐ y ∂volume.restrict (Icc (-L) L), ‖m y‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [m, norm_mul, norm_real, Real.norm_eq_abs, norm_exp, mul_re, I_re, I_im,
      ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
    exact abs_one_sub_abs_div_le_one (ell := |ell|) (abs_le.mpr hy)
  have hε_int : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      IntegrableOn (fun y : ℝ ↦ regularizedRemainder F a k A ((a : ℂ) + ε + y * I))
        (Icc (-L) L) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (h.interior.differentiableOn.continuous_regularizedRemainder_of_pos hε)
      |>.continuousOn.integrableOn_Icc
  have hlim := tendsto_integral_mul_of_integral_norm_sub hε_int hb_int
    hm.aestronglyMeasurable hm_bound hb_lim
  have hendpoints : -(2 * |ell|) ≤ 2 * |ell| := hle
  simpa only [intervalIntegral.integral_of_le hendpoints, restrict_Ioc_eq_restrict_Icc,
    m, L, mul_assoc] using hlim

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

/-- If a nonnegative function on the half-line has Laplace transform `F` to the right of `a`
and `F` satisfies `PoleBoundary F a k A`, its `delangeWeight`-weighted squared-sinc smoothing
at `a` is integrable on `[0, ∞)` for every bandwidth and center. -/
theorem HasLaplace.smoothed_integrand_integrable {α : ℝ → ℝ} {F : ℂ → ℂ}
    {a A : ℝ} {k : ℕ}
    (hF : ∀ s : ℂ, a < s.re → HasLaplace (fun t ↦ (α t : ℂ)) s (F s))
    (h : PoleBoundary F a k A) (hα : 0 ≤ᵐ[volume.restrict (Ioi 0)] α) (ell T : ℝ) :
    IntegrableOn (fun t ↦ delangeWeight k t * Real.exp (-a * t) * α t *
      squaredSinc ell (t - T)) (Ici 0) := by
  rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
  let e : ℝ := |ell|
  have he : 0 ≤ e := abs_nonneg ell
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hd : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn
      (fun t ↦ Real.exp (-ε * t) *
        ((delangeWeight k t * Real.exp (-a * t) * α t -
          A / k.factorial * (delangeWeight k t * t ^ k)) * squaredSinc e (t - T))) (Ioi 0) := by
    refine hpos.mono fun ε hε ↦ ?_
    refine (integrableOn_exp_mul_delangeWeight_mul_squaredSinc_sub (A := A) k hF hε e T).congr
      (.of_forall fun t ↦ ?_)
    exact delange_damping_eq _ _ _ _ _ _ _ _
  obtain ⟨b, hb⟩ := h.tendsto_integral_regularizedRemainder_mul_triangle
  have hlim := (hb ell T).const_mul (1 / (2 * (π : ℂ)))
  have htend := (continuous_re.tendsto _).comp hlim
  have heq (ε : ℝ) (hε : 0 < ε) :
      (∫ t in Ioi 0, Real.exp (-ε * t) *
        ((delangeWeight k t * Real.exp (-a * t) * α t -
          A / k.factorial * (delangeWeight k t * t ^ k)) * squaredSinc e (t - T))) =
        (1 / (2 * (π : ℂ)) * ∫ y in (-(2 * |ell|))..(2 * |ell|),
          regularizedRemainder F a k A ((a : ℂ) + ε + y * I) *
            ((1 - |y| / (2 * |ell|) : ℝ) : ℂ) * cexp (I * y * T)).re := by
    rw [← integral_exp_mul_delangeWeight_mul_squaredSinc_sub (A := A) k hF hε he T, ofReal_re]
    exact integral_congr_ae (.of_forall fun t ↦ (delange_damping_eq _ _ _ _ _ _ _ _).symm)
  have htend' := htend.congr' (hpos.mono fun ε hε ↦ (heq ε hε).symm)
  have hi := (integrableOn_and_integral_delangeWeight_mul_sub_mul_pow_mul_squaredSinc_eq_of_tendsto
    k hα hd htend').1
  rcases le_or_gt 0 ell with hell | hell
  · simpa only [IntegrableOn, e, abs_of_nonneg hell] using hi
  · simpa only [IntegrableOn, e, abs_of_neg hell, squaredSinc_neg_bandwidth, mul_neg,
      ← Pi.neg_def, neg_neg]
      using hi.neg

end TauCeti
