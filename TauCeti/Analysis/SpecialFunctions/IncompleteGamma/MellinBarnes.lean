/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.PowerLog
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Integrals
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Mellin–Barnes integrals of the incomplete Gamma functions

This file proves the Mellin–Barnes integrals DLMF 8.6.10–8.6.12. Each is an integral over a
vertical line `Re s = c` that separates the poles of the integrand as the formula requires, written
as `(2π)⁻¹ ∫ f(c + iy) dy` over `y ∈ ℝ`:

* 8.6.10: `γ(a, z) = (2πi)⁻¹ ∫ Γ(s) z^{a − s}/(a − s) ds` for `Re z > 0` and `0 < c < Re a`;
* 8.6.11: `Γ(a, z) = (2πi)⁻¹ ∫ Γ(s + a) z^{−s}/s ds` for `Re z > 0` and `c > max(0, −Re a)`;
* 8.6.12: `Γ(a, z) = −z^{a−1} e^{−z} Γ(1 − a)⁻¹ (2πi)⁻¹ ∫ Γ(s + 1 − a) π z^{−s}/sin(πs) ds` for
  `|ph z| < 3π/2` and `max(Re a − 1, −1) < c < 0`.

For `Re z > 0` all three are cases of the Parseval formula
`MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes` for Laplace transforms, applied to
`t^{a−1}` on `(0, 1]`, to `t^{a−1}` on `(1, ∞)` and to `t^{−a}/(1 + t)` on `(0, ∞)`. The integrand
of 8.6.12 decays like `e^{−3π|y|/2}`, so its integral is holomorphic in `w = log z` on the strip
`|Im w| < 3π/2`, and the identity theorem extends the formula there. The sector is wider than the
principal sheet, so that statement is for the continuation `Complex.upperIncompleteGammaLog`.

## Main results

* `Complex.lowerIncompleteGamma_eq_mellinBarnes`: DLMF 8.6.10.
* `Complex.upperIncompleteGamma_eq_mellinBarnes`: DLMF 8.6.11.
* `Complex.upperIncompleteGammaLog_eq_mellinBarnes`: DLMF 8.6.12 in logarithmic coordinates.
* `Complex.upperIncompleteGamma_eq_mellinBarnes_sin`: DLMF 8.6.12 for `z` in the slit plane.

## References

* NIST *Digital Library of Mathematical Functions*, [§8.6(iii)](https://dlmf.nist.gov/8.6.iii).
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (3.4.10)–(3.4.12), p. 113.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- **DLMF 8.6.10**, with the absolute convergence of the integral: for `Re z > 0` and
`0 < c < Re a`, `γ(a, z) = (2πi)⁻¹ ∫ Γ(s) z^{a − s}/(a − s) ds` over the line `Re s = c`. -/
theorem lowerIncompleteGamma_eq_mellinBarnes {a z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c)
    (hca : c < a.re) :
    Integrable (fun y : ℝ ↦
        Gamma (c + y * I) * z ^ (a - (c + y * I)) / (a - (c + y * I))) ∧
      lowerIncompleteGamma a z = (2 * π : ℂ)⁻¹ * ∫ y : ℝ,
        Gamma (c + y * I) * z ^ (a - (c + y * I)) / (a - (c + y * I)) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hφ (s : ℂ) (hs : s.re = c) := hasMellin_cpow_Ioc (a - 1) (s := 1 - s)
    (by simp only [sub_re, one_re, hs]; linarith)
  obtain ⟨hint, heq⟩ := MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes
    (hφ c (ofReal_re c)).1 hc hz
  -- the integrand of the Parseval formula, multiplied by `z ^ a`
  have hG (y : ℝ) : z ^ a * ((Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
      mellin ((Ioc 0 1).indicator fun t : ℝ ↦ (t : ℂ) ^ (a - 1)) (1 - (c + y * I))) =
      Gamma (c + y * I) * z ^ (a - (c + y * I)) / (a - (c + y * I)) := by
    rw [(hφ _ (by simp)).2, sub_add_sub_cancel', sub_eq_add_neg a, cpow_add _ _ hz0, smul_eq_mul]
    ring
  refine ⟨(hint.const_mul (z ^ a)).congr (.of_forall hG), ?_⟩
  simp only [← hG]
  rw [integral_const_mul, mul_left_comm, ← smul_eq_mul (a := (2 * π : ℂ)⁻¹), ← heq,
    lowerIncompleteGamma_eq_integral (hc.trans hca), intervalIntegral.integral_of_le zero_le_one]
  simp_rw [← indicator_smul, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0), smul_eq_mul, mul_comm (cexp _)]

/-- **DLMF 8.6.11**, with the absolute convergence of the integral: for `Re z > 0` and
`c > max(0, −Re a)`, `Γ(a, z) = (2πi)⁻¹ ∫ Γ(s + a) z^{−s}/s ds` over the line `Re s = c`, which is
to the right of all poles of the integrand. -/
theorem upperIncompleteGamma_eq_mellinBarnes (a : ℂ) {z : ℂ} (hz : 0 < z.re) {c : ℝ}
    (hc : 0 < c) (hca : -a.re < c) :
    Integrable (fun y : ℝ ↦ Gamma (c + y * I + a) * z ^ (-((c : ℂ) + y * I)) / (c + y * I)) ∧
      upperIncompleteGamma a z = (2 * π : ℂ)⁻¹ * ∫ y : ℝ,
        Gamma (c + y * I + a) * z ^ (-((c : ℂ) + y * I)) / (c + y * I) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hφ (s : ℂ) (hs : s.re = c + a.re) := hasMellin_cpow_Ioi (a - 1) (s := 1 - s)
    (by simp only [sub_re, one_re, hs]; linarith)
  obtain ⟨hint, heq⟩ := MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes
    (hφ (c + a.re : ℝ) (ofReal_re _)).1 (by linarith) hz
  set G : ℝ → ℂ := fun y ↦ (Gamma ((c + a.re : ℝ) + y * I) *
    z ^ (-(((c + a.re : ℝ) : ℂ) + y * I))) •
      mellin ((Ioi 1).indicator fun t : ℝ ↦ (t : ℂ) ^ (a - 1)) (1 - ((c + a.re : ℝ) + y * I))
  -- the integrand of the Parseval formula at height `y + Im a`, multiplied by `z ^ a`
  have hG (y : ℝ) : z ^ a * G (y + a.im) =
      Gamma (c + y * I + a) * z ^ (-((c : ℂ) + y * I)) / (c + y * I) := by
    have hs : ((c + a.re : ℝ) : ℂ) + (y + a.im : ℝ) * I = c + y * I + a := by
      apply Complex.ext <;> simp
    simp only [G]
    rw [(hφ _ (by simp)).2, hs, neg_add _ a, cpow_add _ _ hz0, cpow_neg _ a, smul_eq_mul]
    have hza : z ^ a ≠ 0 := by simp [cpow_eq_zero_iff, hz0]
    have hexp : 1 - (c + y * I + a) + (a - 1) = -((c : ℂ) + y * I) := by ring
    rw [hexp, neg_div_neg_eq]
    field_simp
  refine ⟨((hint.comp_add_right a.im).const_mul (z ^ a)).congr (.of_forall hG), ?_⟩
  simp only [← hG]
  rw [integral_const_mul, integral_add_right_eq_self G, mul_left_comm,
    ← smul_eq_mul (a := (2 * π : ℂ)⁻¹), ← heq]
  simp_rw [← indicator_smul, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi zero_le_one : Ioi (1 : ℝ) ⊆ Ioi 0), smul_eq_mul]
  have h := TauCeti.cpow_one_sub_mul_expIntegralE (1 - a) hz0
  rw [TauCeti.expIntegralE_eq_integral _ hz, sub_sub_cancel, neg_sub] at h
  exact h.symm

/-! ### DLMF 8.6.12 -/

/-- The integrand of 8.6.12 on the half-plane `Re z > 0`. -/
private theorem upperIncompleteGamma_eq_mellinBarnes_sin_of_re_pos {a z : ℂ} (hz : 0 < z.re)
    {c : ℝ} (hca : a.re - 1 < c) (hc1 : -1 < c) (hc0 : c < 0) :
    upperIncompleteGamma a z = -(z ^ (a - 1) * cexp (-z) / Gamma (1 - a)) *
      ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (c + y * I + 1 - a) * (π * z ^ (-((c : ℂ) + y * I))) /
        sin (π * (c + y * I))) := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hφ (s : ℂ) (hs : s.re = c + 1 - a.re) :
      HasMellin (fun t : ℝ ↦ (t : ℂ) ^ (-a) • (1 + (t : ℂ)) ^ (-1 : ℂ)) (1 - s)
        (π / sin (π * (1 - s - a))) := by
    have h := (hasMellin_one_add_cpow_neg (s := 1 - s + -a) (a := 1)
      (by simp only [add_re, sub_re, one_re, neg_re, hs]; linarith)
      (by simp only [add_re, sub_re, one_re, neg_re, hs]; linarith)).cpow_smul
    rwa [Gamma_mul_Gamma_one_sub, Gamma_one, div_one, ← sub_eq_add_neg] at h
  obtain ⟨-, heq⟩ := MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes
    (hφ (c + 1 - a.re : ℝ) (ofReal_re _)).1 (by linarith) hz
  set G : ℝ → ℂ := fun y ↦ (Gamma ((c + 1 - a.re : ℝ) + y * I) *
    z ^ (-(((c + 1 - a.re : ℝ) : ℂ) + y * I))) •
      mellin (fun t : ℝ ↦ (t : ℂ) ^ (-a) • (1 + (t : ℂ)) ^ (-1 : ℂ))
        (1 - ((c + 1 - a.re : ℝ) + y * I))
  -- the integrand of the Parseval formula at height `y - Im a`
  have hG (y : ℝ) : G (y - a.im) = -z ^ (a - 1) * (Gamma (c + y * I + 1 - a) *
      (π * z ^ (-((c : ℂ) + y * I))) / sin (π * (c + y * I))) := by
    have hs : ((c + 1 - a.re : ℝ) : ℂ) + (y - a.im : ℝ) * I = c + y * I + 1 - a := by
      apply Complex.ext <;> simp
    have h1 : -((c : ℂ) + y * I + 1 - a) = a - 1 + -(c + y * I) := by ring
    have h2 : (π : ℂ) * (1 - (c + y * I + 1 - a) - a) = -(π * (c + y * I)) := by ring
    simp only [G]
    rw [(hφ _ (by simp)).2, hs, h1, cpow_add _ _ hz0, h2, sin_neg, div_neg, smul_eq_mul]
    ring
  have hint : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(z * t)) / (1 + t) =
      (2 * π : ℂ)⁻¹ * ∫ y, G y := by
    rw [← smul_eq_mul, ← heq]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, cpow_neg_one]
    ring
  rw [upperIncompleteGamma_eq_exp_neg_div_Gamma_mul_integral (by linarith) hz, hint,
    ← integral_sub_right_eq_self G a.im]
  simp only [hG]
  rw [integral_const_mul]
  ring

/-- The kernel `Γ(s + 1 − a) π/sin(πs)` of 8.6.12 on `Re s = c`, multiplied by `e^{σy}`, is
integrable for `|σ| < 3π/2`. -/
private theorem integrable_Gamma_mul_div_sin_mul_exp {a : ℂ} {c : ℝ} (hca : a.re - 1 < c)
    (hc1 : -1 < c) (hc0 : c < 0) {σ : ℝ} (hσ : |σ| < 3 * π / 2) :
    Integrable fun y : ℝ ↦
      Gamma (c + y * I + 1 - a) * (π / sin (π * (c + y * I))) * (Real.exp y ^ σ : ℝ) := by
  have hw (y : ℝ) : (c : ℂ) + y * I + 1 - a = c + 1 - a + y * I := by ring
  have hwre (n : ℕ) : (c + 1 - a : ℂ).re ≠ -n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [sub_re, add_re, ofReal_re, one_re]
    linarith
  have hsin : Real.sin (π * c) ≠ 0 :=
    (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos hc0)
      (by nlinarith [Real.pi_pos])).ne
  have hre (y : ℝ) : ((π : ℂ) * (c + y * I)).re = π * c := by simp
  have him (y : ℝ) : ((π : ℂ) * (c + y * I)).im = π * y := by simp
  have hne (y : ℝ) : sin (π * (c + y * I)) ≠ 0 := fun h ↦ by
    have := abs_sin_re_mul_cosh_im_le_norm_sin (π * (c + y * I))
    rw [h, norm_zero, hre] at this
    exact (mul_pos (abs_pos.2 hsin) (Real.cosh_pos _)).not_ge this
  obtain ⟨C, hC, hΓ⟩ := TauCeti.exists_norm_Gamma_add_I_le hwre
  set p := (c + 1 - a : ℂ).re - 1 / 2
  refine ((TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs p
    (sub_pos.2 hσ)).const_mul (C * (π * (2 / |Real.sin (π * c)|)))).mono' ?_
    (.of_forall fun y ↦ ?_)
  · simp only [hw]
    refine Continuous.aestronglyMeasurable (((continuous_Gamma_add_mul_I hwre).mul
      (continuous_const.div (by fun_prop) hne)).mul
      (continuous_ofReal.comp (Real.continuous_exp.rpow_const fun y ↦ .inl (Real.exp_ne_zero y))))
  · have hs := norm_inv_sin_le (z := π * (c + y * I)) (by rwa [hre])
    rw [hre, him, abs_mul, abs_of_pos Real.pi_pos] at hs
    have he : Real.exp y ^ σ ≤ Real.exp (|σ| * |y|) := by
      rw [← Real.exp_mul, mul_comm y, ← abs_mul]
      exact Real.exp_le_exp.2 (le_abs_self _)
    rw [hw, norm_mul, norm_mul, norm_div, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← norm_inv]
    calc _ ≤ C * (1 + |y|) ^ p * Real.exp (-(π / 2) * |y|) *
          (π * (2 / |Real.sin (π * c)| * Real.exp (-(π * |y|)))) * Real.exp (|σ| * |y|) := by
          gcongr
          exact hΓ y
      _ = C * (π * (2 / |Real.sin (π * c)|)) * ((1 + |y|) ^ p *
          (Real.exp (-(π / 2) * |y|) * Real.exp (-(π * |y|)) * Real.exp (|σ| * |y|))) := by ring
      _ = _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf

/-- For `max(Re a − 1, −1) < c < 0`, the integrand of 8.6.12 at `z = e^w` is integrable on the line
`Re s = c` when `|Im w| < 3π/2`, and its integral is holomorphic in `w` on that strip. -/
private theorem integrable_and_differentiableOn_mellinBarnes_sin {a : ℂ} {c : ℝ}
    (hca : a.re - 1 < c) (hc1 : -1 < c) (hc0 : c < 0) :
    (∀ w : ℂ, |w.im| < 3 * π / 2 → Integrable fun y : ℝ ↦ Gamma (c + y * I + 1 - a) *
        (π * cexp (-((c + y * I) * w))) / sin (π * (c + y * I))) ∧
      DifferentiableOn ℂ (fun w ↦ ∫ y : ℝ, Gamma (c + y * I + 1 - a) *
        (π * cexp (-((c + y * I) * w))) / sin (π * (c + y * I))) {w | |w.im| < 3 * π / 2} := by
  set K : ℝ → ℂ := fun y ↦ Gamma (c + y * I + 1 - a) * (π / sin (π * (c + y * I)))
  -- the integrand is `e^{-cw}` times the kernel times a complex power of `e^y`
  have hK (v : ℂ) (y : ℝ) : Gamma (c + y * I + 1 - a) * (π * cexp (-((c + y * I) * v))) /
      sin (π * (c + y * I)) = cexp (-(c * v)) * (K y * (Real.exp y : ℂ) ^ (-(I * v))) := by
    have he : -((c + y * I) * v) = -(c * v) + y * -(I * v) := by ring
    rw [he, Complex.exp_add, TauCeti.ofReal_exp_cpow]
    ring
  have hre (v : ℂ) : (-(I * v)).re = v.im := by simp
  -- integrability and holomorphy on a slightly smaller strip around a given point
  have hstrip (v : ℂ) (hv : |v.im| < 3 * π / 2) : ∃ θ, |v.im| < θ ∧ |θ| < 3 * π / 2 := by
    obtain ⟨θ, h1, h2⟩ := exists_between hv
    exact ⟨θ, h1, by rwa [abs_of_pos ((abs_nonneg _).trans_lt h1)]⟩
  refine ⟨fun w hw ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨θ, hwθ, hθ⟩ := hstrip w hw
    simp only [hK]
    refine (TauCeti.integrable_mul_cpow_of_re_mem_Icc Real.exp_pos ?_
      (integrable_Gamma_mul_div_sin_mul_exp hca hc1 hc0 (by rwa [abs_neg]))
      (integrable_Gamma_mul_div_sin_mul_exp hca hc1 hc0 hθ) ?_).const_mul _
    · linarith [(abs_nonneg _).trans_lt hwθ]
    · rw [hre]
      exact abs_le.1 hwθ.le
  · obtain ⟨θ, hvθ, hθ⟩ := hstrip v hv
    simp only [hK, integral_const_mul]
    have h := TauCeti.differentiableOn_integral_mul_cpow_of_integrable Real.exp_pos
      (integrable_Gamma_mul_div_sin_mul_exp hca hc1 hc0 (by rwa [abs_neg]))
      (integrable_Gamma_mul_div_sin_mul_exp hca hc1 hc0 hθ)
    have hmem : -(I * v) ∈ re ⁻¹' Ioo (-θ) θ := by
      rw [mem_preimage, hre]
      exact abs_lt.1 hvθ
    refine DifferentiableAt.differentiableWithinAt (.mul (by fun_prop) ?_)
    exact (h.differentiableAt ((isOpen_Ioo.preimage continuous_re).mem_nhds hmem)).comp v
      (f := fun v ↦ -(I * v)) (by fun_prop)

/-- **DLMF 8.6.12**, with the absolute convergence of the integral, in logarithmic coordinates
`z = e^w`: for `|Im w| < 3π/2` and `max(Re a − 1, −1) < c < 0`,
`Γ(a, z) = −z^{a−1} e^{−z} Γ(1 − a)⁻¹ (2πi)⁻¹ ∫ Γ(s + 1 − a) π z^{−s}/sin(πs) ds` over the line
`Re s = c`, which separates the poles of `Γ(s + 1 − a)` from those of `1/sin(πs)` at
`s = 0, 1, 2, …`. -/
theorem upperIncompleteGammaLog_eq_mellinBarnes {a w : ℂ} (hw : |w.im| < 3 * π / 2) {c : ℝ}
    (hca : a.re - 1 < c) (hc1 : -1 < c) (hc0 : c < 0) :
    Integrable (fun y : ℝ ↦ Gamma (c + y * I + 1 - a) * (π * cexp (-((c + y * I) * w))) /
        sin (π * (c + y * I))) ∧
      upperIncompleteGammaLog a w = -(cexp ((a - 1) * w - cexp w) / Gamma (1 - a)) *
        ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (c + y * I + 1 - a) *
          (π * cexp (-((c + y * I) * w))) / sin (π * (c + y * I))) := by
  obtain ⟨hint, hdiff⟩ := integrable_and_differentiableOn_mellinBarnes_sin hca hc1 hc0
  refine ⟨hint w hw, ?_⟩
  -- both sides are holomorphic on the strip and agree for `|Im v| < π/2`
  have hU := TauCeti.isOpen_setOf_abs_im_lt (3 * π / 2)
  refine ((differentiable_upperIncompleteGammaLog a).differentiableOn.analyticOnNhd
    hU).eqOn_of_preconnected_of_eventuallyEq
    (g := fun v ↦ -(cexp ((a - 1) * v - cexp v) / Gamma (1 - a)) *
      ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (c + y * I + 1 - a) *
        (π * cexp (-((c + y * I) * v))) / sin (π * (c + y * I))))
    (DifferentiableOn.analyticOnNhd ?_ hU)
    (TauCeti.convex_setOf_abs_im_lt _).isPreconnected (z₀ := 0) (by simp [Real.pi_pos]) ?_ hw
  · exact .mul (by fun_prop) (hdiff.const_mul _)
  · filter_upwards [(TauCeti.isOpen_setOf_abs_im_lt (π / 2)).mem_nhds
      (by simp [Real.pi_pos] : (0 : ℂ) ∈ {v : ℂ | |v.im| < π / 2})] with v (hv : |v.im| < π / 2)
    have hvπ : |v.im| < π := by linarith [Real.pi_pos]
    have hre : 0 < (cexp v).re := by
      rw [exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hv))
    have hpow := TauCeti.exp_cpow (abs_lt.1 hvπ).1 (abs_lt.1 hvπ).2.le
    rw [upperIncompleteGammaLog_eq_upperIncompleteGamma_exp a hvπ,
      upperIncompleteGamma_eq_mellinBarnes_sin_of_re_pos hre hca hc1 hc0]
    simp only [hpow, neg_mul]
    rw [sub_eq_add_neg _ (cexp v), Complex.exp_add]

/-- **DLMF 8.6.12** on the principal sheet: for `z` in the slit plane and
`max(Re a − 1, −1) < c < 0`,
`Γ(a, z) = −z^{a−1} e^{−z} Γ(1 − a)⁻¹ (2πi)⁻¹ ∫ Γ(s + 1 − a) π z^{−s}/sin(πs) ds` over the line
`Re s = c`, with absolute convergence. For `|ph z| < 3π/2` see
`Complex.upperIncompleteGammaLog_eq_mellinBarnes`. -/
theorem upperIncompleteGamma_eq_mellinBarnes_sin {a z : ℂ} (hz : z ∈ slitPlane) {c : ℝ}
    (hca : a.re - 1 < c) (hc1 : -1 < c) (hc0 : c < 0) :
    Integrable (fun y : ℝ ↦ Gamma (c + y * I + 1 - a) * (π * z ^ (-((c : ℂ) + y * I))) /
        sin (π * (c + y * I))) ∧
      upperIncompleteGamma a z = -(z ^ (a - 1) * cexp (-z) / Gamma (1 - a)) *
        ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (c + y * I + 1 - a) *
          (π * z ^ (-((c : ℂ) + y * I))) / sin (π * (c + y * I))) := by
  have hz0 := slitPlane_ne_zero hz
  have hlog : |(log z).im| < 3 * π / 2 := by
    rw [log_im]
    linarith [abs_arg_le_pi z, Real.pi_pos]
  have hpow (s : ℂ) : cexp (s * log z) = z ^ s := by rw [cpow_def_of_ne_zero hz0, mul_comm]
  have h := upperIncompleteGammaLog_eq_mellinBarnes hlog hca hc1 hc0
  rw [upperIncompleteGammaLog_log hz, sub_eq_add_neg _ (cexp _), Complex.exp_add, exp_log hz0,
    hpow] at h
  simpa only [← neg_mul, hpow] using h

end Complex
