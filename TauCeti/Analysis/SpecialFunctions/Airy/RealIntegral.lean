/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.RayIntegral

/-!
# The real integrals of the Airy functions

For real `x`, as improper integrals (DLMF 9.5.1–9.5.3):

* `Ai(x) = π⁻¹ ∫₀^∞ cos(t³/3 + x t) dt` (`TauCeti.airyAi_cos_integral`);
* `Ai(−x) = (√x/π) ∫_{−1}^∞ cos(x^{3/2}(t³/3 + t² − 2/3)) dt` for `x > 0`
  (`TauCeti.airyAi_neg_cos_integral`);
* `Bi(x) = π⁻¹ ∫₀^∞ (exp(−t³/3 + x t) + sin(t³/3 + x t)) dt`, the first integral absolutely
  convergent (`TauCeti.airyBi_real_integral`).

All three come from one complex limit: `∫₀^R exp(i(t³/3 + x t)) dt → π (Ai(x) + i Gi(x))` as
`R → ∞`, locally uniformly in `x`
(`TauCeti.tendstoLocallyUniformly_integral_cexp_I_mul_cube_div_three_add_mul`). The integrand is
entire; the segment `[0, R]` is rotated onto the ray `arg t = π/6`, where
`exp(i(t³/3 + x t))` decays like `exp(−r³/3)`, and the arc `|t| = R`, `0 ≤ arg t ≤ π/6`
contributes at most `π/R²` by a Jordan-type bound. The rotated ray is the ray of the Airy contour
integrals through `e^{−πi/3}` (`TauCeti.integral_cexp_cube_div_three_sub_mul_eq_scorerHi`), whose
value is `π Hi(x e^{2πi/3})`, and the connection formula 9.12.13 of the Scorer functions turns
`π e^{πi/6} Hi(x e^{2πi/3})` into `π (Ai(x) + i Gi(x))`. The real and imaginary parts give the
cosine integral of `Ai` and the sine integral `Gi(x) = π⁻¹ ∫₀^∞ sin(t³/3 + x t) dt`
(DLMF 9.12.19, `TauCeti.scorerGi_sin_integral`), whose sum with `Hi(x)` is 9.5.3.

## Main results

* `TauCeti.tendstoLocallyUniformly_integral_cexp_I_mul_cube_div_three_add_mul`;
* `TauCeti.tendstoLocallyUniformly_integral_cos_cube_div_three_add_mul`,
  `TauCeti.tendstoLocallyUniformly_integral_sin_cube_div_three_add_mul`: the cosine and sine
  integrals converge locally uniformly in `x`;
* `TauCeti.airyAi_cos_integral` (9.5.1), `TauCeti.scorerGi_sin_integral` (9.12.19),
  `TauCeti.airyAi_neg_cos_integral` (9.5.2), `TauCeti.airyBi_real_integral` (9.5.3).

## References

* NIST Digital Library of Mathematical Functions, §9.5(i) and §9.12(vii),
  <https://dlmf.nist.gov/9.5.i>, <https://dlmf.nist.gov/9.12.vii>.

The rotation onto the ray `arg t = π/6`, the arc bound and the substitution for 9.5.2 are adapted
from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Airy/IntegralRepresentations/Oscillatory.lean` (`tendsto_oscillatory`, `arc_bound`,
`airyAi_cos_integral`, `airyBi_real_integral`, `airyAi_neg_cos_integral`); there the limit is
identified through the contour integrals of `Ai` and `Bi`, here through the ray integral of `Hi`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### The rotation onto the ray `arg t = π/6` -/

/-- `e^{πi/6} = i e^{−πi/3}`. -/
private theorem exp_pi_mul_I_div_six_eq : cexp (π * I / 6) = I * cexp (-(π * I / 3)) := by
  rw [exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three]
  linear_combination ((√3 : ℂ) / 2) * I_sq

/-- The integral of `exp(i(t³/3 + x t))` over `[0, R]` is the integral along the segment
`[0, R e^{πi/6}]` minus the integral along the arc `|t| = R`, `0 ≤ arg t ≤ π/6`, since the
integrand is entire. -/
private theorem integral_eq_ray_sub_arc (x R : ℝ) :
    ∫ t in (0 : ℝ)..R, cexp (I * ((t : ℂ) ^ 3 / 3 + x * t)) =
      (∫ r in (0 : ℝ)..R, cexp (π * I / 6) * cexp (I * (((r : ℂ) * cexp (π * I / 6)) ^ 3 / 3 +
        x * ((r : ℂ) * cexp (π * I / 6))))) -
      ∫ y in (0 : ℝ)..(π / 6), I * R * cexp (y * I) *
        cexp (I * (((R : ℂ) * cexp (y * I)) ^ 3 / 3 + x * ((R : ℂ) * cexp (y * I)))) := by
  set f : ℂ → ℂ := fun w => cexp (I * (w ^ 3 / 3 + x * w))
  have hfd : Differentiable ℂ f := by fun_prop
  obtain ⟨g, hg⟩ := hfd.isExactOn_univ
  have hg' (w : ℂ) : HasDerivAt g (f w) w := hg w (mem_univ w)
  have hline (c : ℂ) : ∫ r in (0 : ℝ)..R, c * f (r * c) = g (R * c) - g (((0 : ℝ) : ℂ) * c) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => g (r * c))
      (fun r _ => ?_)
      (Continuous.intervalIntegrable (u := fun r : ℝ => c * f (r * c))
        (continuous_const.mul (hfd.continuous.comp
        (continuous_ofReal.mul continuous_const))) _ _)
    have h := (hg' ((r : ℂ) * c)).comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const c)
    simp only [Function.comp_def, id, one_mul] at h
    rw [mul_comm]
    exact h.comp_ofReal (z := r)
  have harc : ∫ y in (0 : ℝ)..(π / 6), I * R * cexp (y * I) * f (R * cexp (y * I)) =
      g (R * cexp (((π / 6 : ℝ) : ℂ) * I)) - g (R * cexp (((0 : ℝ) : ℂ) * I)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => g (R * cexp (y * I))) (fun y _ => ?_)
      (Continuous.intervalIntegrable
        (u := fun y : ℝ => I * R * cexp (y * I) * f (R * cexp (y * I)))
        ((by fun_prop : Continuous fun y : ℝ => I * R * cexp (y * I)).mul (hfd.continuous.comp
          (by fun_prop : Continuous fun y : ℝ => (R : ℂ) * cexp (y * I)))) _ _)
    have h1 : HasDerivAt (fun w : ℂ => (R : ℂ) * cexp (w * I)) (R * (cexp (y * I) * I)) y :=
      ((hasDerivAt_id (y : ℂ)).mul_const I).cexp.const_mul (R : ℂ) |>.congr_deriv (by simp)
    have h := ((hg' _).comp (y : ℂ) h1).comp_ofReal
    rw [show I * R * cexp (y * I) * f (R * cexp (y * I)) =
      f (R * cexp (y * I)) * (R * (cexp (y * I) * I)) by ring]
    exact h
  have h1 := hline 1
  have h2 := hline (cexp (π * I / 6))
  simp only [mul_one, one_mul, zero_mul, ofReal_zero] at h1 h2 harc
  rw [show ((π / 6 : ℝ) : ℂ) * I = π * I / 6 by push_cast; ring, exp_zero, mul_one] at harc
  simp only [f] at h1 h2 harc
  rw [h1, h2, harc]
  ring

/-- On the ray `arg t = π/6`, `e^{πi/6} exp(i(t³/3 + x t))` is `i` times the integrand of the
Airy contour integrals along the ray through `e^{−πi/3}`. -/
private theorem ray_integrand_eq (x r : ℝ) :
    cexp (π * I / 6) * cexp (I * (((r : ℂ) * cexp (π * I / 6)) ^ 3 / 3 +
        x * ((r : ℂ) * cexp (π * I / 6)))) =
      I * (cexp (-(π * I / 3)) * cexp (((r : ℂ) * cexp (-(π * I / 3))) ^ 3 / 3 -
        x * ((r : ℂ) * cexp (-(π * I / 3))))) := by
  have hc := exp_neg_pi_mul_I_div_three_pow_three
  rw [exp_pi_mul_I_div_six_eq]
  have he : I * (((r : ℂ) * (I * cexp (-(π * I / 3)))) ^ 3 / 3 +
      x * ((r : ℂ) * (I * cexp (-(π * I / 3))))) =
      ((r : ℂ) * cexp (-(π * I / 3))) ^ 3 / 3 - x * ((r : ℂ) * cexp (-(π * I / 3))) := by
    simp only [mul_pow, hc, I_pow_three]
    linear_combination ((r : ℂ) ^ 3 / 3 + x * r * cexp (-(π * I / 3))) * I_sq
  rw [he]
  ring

/-- The integral along the ray `arg t = π/6` is `π (Ai(x) + i Gi(x))`. -/
private theorem integral_ray_eq (x : ℝ) :
    ∫ r in Ioi (0 : ℝ), cexp (π * I / 6) * cexp (I * (((r : ℂ) * cexp (π * I / 6)) ^ 3 / 3 +
        x * ((r : ℂ) * cexp (π * I / 6)))) = π * (airyAi x + I * scorerGi x) := by
  simp only [ray_integrand_eq]
  have hneg : -cexp (-(π * I / 3)) = cexp (2 * π * I / 3) := by
    rw [← neg_exp_two_pi_mul_I_div_three, neg_neg]
  rw [integral_const_mul, integral_const_mul, integral_cexp_cube_div_three_sub_mul_eq_scorerHi
    exp_neg_pi_mul_I_div_three_pow_three, hneg, mul_comm (cexp (2 * π * I / 3)),
    scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi]
  linear_combination (-(π * airyAi x)) * I_sq

/-! ### The arc and the tail of the ray -/

/-- The norm of the integrand on the arc `|t| = R`. -/
private theorem norm_arc_integrand (x R y : ℝ) :
    ‖I * R * cexp (y * I) *
        cexp (I * (((R : ℂ) * cexp (y * I)) ^ 3 / 3 + x * ((R : ℂ) * cexp (y * I))))‖ =
      |R| * Real.exp (-(R ^ 3 * Real.sin (3 * y) / 3 + x * R * Real.sin y)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    norm_exp_ofReal_mul_I, mul_one, norm_exp]
  congr 2
  have h3 : ((R : ℂ) * cexp (y * I)) ^ 3 = ((R ^ 3 : ℝ) : ℂ) * cexp (((3 * y : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← exp_natCast_mul]
    push_cast
    ring_nf
  rw [h3]
  simp only [mul_re, I_re, I_im, add_im, div_ofNat_im, mul_im, ofReal_re, ofReal_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, one_mul, add_re, div_ofNat_re]
  ring

/-- `∫₀^b e^{−ay} dy ≤ 1/a` for `a > 0`. -/
private theorem integral_exp_neg_mul_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ y in (0 : ℝ)..b, Real.exp (-(a * y)) ≤ 1 / a := by
  have hd (y : ℝ) (_ : y ∈ uIcc 0 b) :
      HasDerivAt (fun y => -Real.exp (-(a * y)) / a) (Real.exp (-(a * y))) y := by
    have h1 : HasDerivAt (fun y : ℝ => -(a * y)) (-(a * 1)) y :=
      ((hasDerivAt_id' y).const_mul a).neg
    refine ((h1.exp.neg).div_const a).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := Real.exp_pos (-(a * b))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [div_sub_div_same, div_le_div_iff_of_pos_right ha]
  linarith

/-- **Jordan-type bound** for the arc `|t| = R`, `0 ≤ arg t ≤ π/6`: its contribution is at most
`π/R²` once `R > 0` and `R² ≥ 6|x|`. -/
private theorem norm_integral_arc_le (x : ℝ) {R : ℝ} (hR0 : 0 < R) (hRx : 6 * |x| ≤ R ^ 2) :
    ‖∫ y in (0 : ℝ)..(π / 6), I * R * cexp (y * I) *
        cexp (I * (((R : ℂ) * cexp (y * I)) ^ 3 / 3 + x * ((R : ℂ) * cexp (y * I))))‖ ≤
      π / R ^ 2 := by
  have hpi := Real.pi_pos
  have ha0 : 0 < R ^ 3 / π := by positivity
  have hbound (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) (π / 6)) :
      ‖I * R * cexp (y * I) *
        cexp (I * (((R : ℂ) * cexp (y * I)) ^ 3 / 3 + x * ((R : ℂ) * cexp (y * I))))‖ ≤
        R * Real.exp (-(R ^ 3 / π * y)) := by
    rw [norm_arc_integrand, abs_of_pos hR0]
    gcongr
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2])
    have hs2 : Real.sin y ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy.1]) (by linarith) hy.2
    have h3 : Real.sin y ≤ Real.sin (3 * y) := by
      rw [Real.sin_three_mul]
      nlinarith [mul_nonneg hs (by nlinarith : (0 : ℝ) ≤ 1 / 4 - Real.sin y ^ 2)]
    have hj : 2 / π * (3 * y) ≤ Real.sin (3 * y) :=
      Real.mul_le_sin (by linarith [hy.1]) (by linarith [hy.2])
    have hxr : -(x * R * Real.sin y) ≤ R ^ 3 / 6 * Real.sin (3 * y) := by
      have h1 : -(x * R * Real.sin y) ≤ |x| * R * Real.sin (3 * y) := by
        have : -(x * R * Real.sin y) ≤ |x| * R * Real.sin y := by
          nlinarith [neg_abs_le x, mul_nonneg hR0.le hs]
        exact this.trans (by gcongr)
      have : |x| * R ≤ R ^ 3 / 6 := by nlinarith
      nlinarith [hs.trans h3]
    have : R ^ 3 / π * y = R ^ 3 / 6 * (2 / π * (3 * y)) := by field_simp; ring
    rw [this]
    nlinarith [pow_pos hR0 3]
  calc _ ≤ ∫ y in (0 : ℝ)..(π / 6), R * Real.exp (-(R ^ 3 / π * y)) :=
        intervalIntegral.norm_integral_le_of_norm_le (by positivity)
          (Eventually.of_forall hbound) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = R * ∫ y in (0 : ℝ)..(π / 6), Real.exp (-(R ^ 3 / π * y)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ R * (1 / (R ^ 3 / π)) := by gcongr; exact integral_exp_neg_mul_le ha0 _
    _ = π / R ^ 2 := by field_simp

/-- `t ↦ exp(−t³/3 + a t)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_exp_neg_cube_div_three_add_mul (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 3 / 3 + a * t)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Complex.integrableOn_cexp_neg_cube_div_three_add_mul a).norm
    (fun t _ => ?_) measurableSet_Ioi
  rw [norm_exp]
  congr 1
  simp [pow_succ]

/-- For all large `R` and all `|x| ≤ M`, the distance of `∫₀^R exp(i(t³/3 + x t)) dt` from
its limit is at most the tail `∫_R^∞ exp(−t³/3 + M t) dt` plus the arc bound `π/R²`. -/
private theorem eventually_norm_integral_sub_le (M : ℝ) : ∀ᶠ R in atTop, ∀ x : ℝ, |x| ≤ M →
    ‖(∫ t in (0 : ℝ)..R, cexp (I * ((t : ℂ) ^ 3 / 3 + x * t))) -
        π * (airyAi x + I * scorerGi x)‖ ≤
      ((∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + M * t)) -
        ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 3 / 3 + M * t)) + π / R ^ 2 := by
  filter_upwards [eventually_ge_atTop (6 * M + 1)] with R hRM x hx
  have hR : 1 ≤ R := by linarith [(abs_nonneg x).trans hx]
  set φ : ℝ → ℂ := fun r => cexp (π * I / 6) * cexp (I * (((r : ℂ) * cexp (π * I / 6)) ^ 3 / 3 +
    x * ((r : ℂ) * cexp (π * I / 6))))
  have hg := integrableOn_exp_neg_cube_div_three_add_mul M
  have hφ : IntegrableOn φ (Ioi 0) := by
    simp only [φ, ray_integrand_eq]
    exact ((integrableOn_cexp_cube_div_three_sub_mul exp_neg_pi_mul_I_div_three_pow_three
      x).const_mul _).const_mul _
  have hle (r : ℝ) (hr : r ∈ Ioi R) : ‖φ r‖ ≤ Real.exp (-r ^ 3 / 3 + M * r) := by
    have hr0 : 0 ≤ r := by linarith [mem_Ioi.mp hr]
    have hcn : ‖cexp (-(π * I / 3))‖ = 1 := by
      rw [norm_exp]
      simp
    have hre : (((r : ℂ) * cexp (-(π * I / 3))) ^ 3 / 3 - x * ((r : ℂ) * cexp (-(π * I / 3)))).re =
        -r ^ 3 / 3 - x * r / 2 := by
      rw [mul_pow, exp_neg_pi_mul_I_div_three_pow_three, exp_neg_pi_mul_I_div_three]
      simp [pow_succ]
      ring
    simp only [φ, ray_integrand_eq, norm_mul, norm_I, one_mul, hcn, norm_exp, hre,
      Real.exp_le_exp]
    nlinarith [neg_abs_le x, abs_nonneg x]
  have htail : ‖(∫ r in Ioi (0 : ℝ), φ r) - ∫ r in (0 : ℝ)..R, φ r‖ ≤
      (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + M * t)) -
        ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 3 / 3 + M * t) := by
    have hR0 : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
    rw [← intervalIntegral.integral_interval_add_Ioi hφ (hφ.mono_set hR0),
      ← intervalIntegral.integral_interval_add_Ioi hg (hg.mono_set hR0), add_sub_cancel_left,
      add_sub_cancel_left]
    exact norm_integral_le_of_norm_le (hg.mono_set hR0)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))
  have harc := norm_integral_arc_le x (R := R) (by linarith) (by nlinarith [abs_nonneg x])
  rw [integral_eq_ray_sub_arc, ← integral_ray_eq]
  calc _ = ‖-((∫ r in Ioi (0 : ℝ), φ r) - ∫ r in (0 : ℝ)..R, φ r) -
        ∫ y in (0 : ℝ)..(π / 6), I * R * cexp (y * I) *
          cexp (I * (((R : ℂ) * cexp (y * I)) ^ 3 / 3 + x * ((R : ℂ) * cexp (y * I))))‖ := by
        congr 1
        ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le htail) harc)

/-! ### The limits -/

/-- **The oscillatory Airy integral**: for real `x`,
`∫₀^R exp(i(t³/3 + x t)) dt → π (Ai(x) + i Gi(x))` as `R → ∞`, locally uniformly in `x`. -/
theorem tendstoLocallyUniformly_integral_cexp_I_mul_cube_div_three_add_mul :
    TendstoLocallyUniformly
      (fun (R : ℝ) (x : ℝ) => ∫ t in (0 : ℝ)..R, cexp (I * ((t : ℂ) ^ 3 / 3 + x * t)))
      (fun x : ℝ => π * (airyAi x + I * scorerGi x)) atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK => ?_
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hg := integrableOn_exp_neg_cube_div_three_add_mul M
  have htail := (intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id).const_sub
    (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + M * t))
  rw [sub_self] at htail
  have hpi : Tendsto (fun R : ℝ => π / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(htail.add hpi).eventually (gt_mem_nhds (by simpa using hε)),
    eventually_norm_integral_sub_le M] with R h hR x hx
  rw [dist_comm, dist_eq_norm]
  exact (hR x (by simpa using hM x hx)).trans_lt h

/-- The real part of the oscillatory integrand is `cos(t³/3 + x t)`, its imaginary part
`sin(t³/3 + x t)`. -/
private theorem cexp_I_mul_eq (x t : ℝ) :
    cexp (I * ((t : ℂ) ^ 3 / 3 + x * t)) = cexp (((t ^ 3 / 3 + x * t : ℝ) : ℂ) * I) := by
  push_cast
  ring_nf

/-- **Locally uniform convergence of the cosine integral**: for real `x`,
`∫₀^R cos(t³/3 + x t) dt → π Ai(x)` as `R → ∞`, locally uniformly in `x`. -/
theorem tendstoLocallyUniformly_integral_cos_cube_div_three_add_mul :
    TendstoLocallyUniformly (fun (R : ℝ) (x : ℝ) => ∫ t in (0 : ℝ)..R, Real.cos (t ^ 3 / 3 + x * t))
      (fun x : ℝ => π * Real.airyAi x) atTop := by
  refine (reCLM.uniformContinuous.comp_tendstoLocallyUniformly
    tendstoLocallyUniformly_integral_cexp_I_mul_cube_div_three_add_mul).congr (fun R x => ?_)
    |>.congr_right fun x => ?_
  · simp only [Function.comp_apply, reCLM_apply]
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [RCLike.re_to_complex, cexp_I_mul_eq, exp_ofReal_mul_I_re]
  · simp only [Function.comp_apply, reCLM_apply]
    rw [← Real.ofReal_real_airyAi, ← Real.ofReal_real_scorerGi]
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    ring

/-- **Locally uniform convergence of the sine integral**: for real `x`,
`∫₀^R sin(t³/3 + x t) dt → π Gi(x)` as `R → ∞`, locally uniformly in `x`. -/
theorem tendstoLocallyUniformly_integral_sin_cube_div_three_add_mul :
    TendstoLocallyUniformly (fun (R : ℝ) (x : ℝ) => ∫ t in (0 : ℝ)..R, Real.sin (t ^ 3 / 3 + x * t))
      (fun x : ℝ => π * Real.scorerGi x) atTop := by
  refine (imCLM.uniformContinuous.comp_tendstoLocallyUniformly
    tendstoLocallyUniformly_integral_cexp_I_mul_cube_div_three_add_mul).congr (fun R x => ?_)
    |>.congr_right fun x => ?_
  · simp only [Function.comp_apply, imCLM_apply]
    rw [← RCLike.im_to_complex, ← intervalIntegral.intervalIntegral_im
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [RCLike.im_to_complex, cexp_I_mul_eq, exp_ofReal_mul_I_im]
  · simp only [Function.comp_apply, imCLM_apply]
    rw [← Real.ofReal_real_airyAi, ← Real.ofReal_real_scorerGi]
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    ring

/-- **The cosine integral of `Ai`** (DLMF 9.5.1): for real `x`,
`Ai(x) = π⁻¹ ∫₀^∞ cos(t³/3 + x t) dt` as an improper integral. -/
theorem airyAi_cos_integral (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.cos (t ^ 3 / 3 + x * t)) atTop
      (𝓝 (π * Real.airyAi x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr
    tendstoLocallyUniformly_integral_cos_cube_div_three_add_mul).tendsto_at (mem_univ x)

/-- **The sine integral of `Gi`** (DLMF 9.12.19): for real `x`,
`Gi(x) = π⁻¹ ∫₀^∞ sin(t³/3 + x t) dt` as an improper integral. -/
theorem scorerGi_sin_integral (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.sin (t ^ 3 / 3 + x * t)) atTop
      (𝓝 (π * Real.scorerGi x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr
    tendstoLocallyUniformly_integral_sin_cube_div_three_add_mul).tendsto_at (mem_univ x)

/-- **The real integral of `Bi`** (DLMF 9.5.3): for real `x`,
`Bi(x) = π⁻¹ ∫₀^∞ (exp(−t³/3 + x t) + sin(t³/3 + x t)) dt`, where the first integrand is
integrable on `(0, ∞)` and the integral of the sum is improper. -/
theorem airyBi_real_integral (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 3 / 3 + x * t)) (Ioi 0) ∧
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        (Real.exp (-t ^ 3 / 3 + x * t) + Real.sin (t ^ 3 / 3 + x * t))) atTop
        (𝓝 (π * Real.airyBi x)) := by
  have hg := integrableOn_exp_neg_cube_div_three_add_mul x
  refine ⟨hg, ?_⟩
  have hBi : π * Real.airyBi x =
      (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t)) + π * Real.scorerGi x := by
    rw [Real.scorerGi_def, Complex.scorerGi_def, sub_re, ← Real.airyBi_def, Real.scorerHi_ofReal,
      ofReal_re, Real.scorerHi_eq_integral]
    field_simp
    ring
  rw [hBi]
  refine ((intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id).add
    (scorerGi_sin_integral x)).congr fun R => ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rfl

/-- **The cosine integral of `Ai` on the negative axis** (DLMF 9.5.2): for `x > 0`,
`Ai(−x) = (√x/π) ∫_{−1}^∞ cos(x^{3/2}(t³/3 + t² − 2/3)) dt` as an improper integral. -/
theorem airyAi_neg_cos_integral {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ t in (-1 : ℝ)..R,
      Real.cos (x ^ (3 / 2 : ℝ) * (t ^ 3 / 3 + t ^ 2 - 2 / 3))) atTop
      (𝓝 (π / √x * Real.airyAi (-x))) := by
  set c := √x
  have hc0 : 0 < c := Real.sqrt_pos.mpr hx
  have hcx : c ^ 2 = x := Real.sq_sqrt hx.le
  have hsub (R : ℝ) : ∫ t in (-1 : ℝ)..R,
      Real.cos (x ^ (3 / 2 : ℝ) * (t ^ 3 / 3 + t ^ 2 - 2 / 3)) =
      c⁻¹ * ∫ s in (0 : ℝ)..(c * R + c), Real.cos (s ^ 3 / 3 + -x * s) := by
    have h := intervalIntegral.integral_comp_mul_add
      (fun s : ℝ => Real.cos (s ^ 3 / 3 + -x * s)) hc0.ne' c (a := -1) (b := R)
    rw [show c * -1 + c = 0 by ring, smul_eq_mul] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    rw [Real.rpow_div_two_eq_sqrt _ hx.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show √x = c from rfl]
    linear_combination (-(c * (t + 1))) * hcx
  simp_rw [hsub]
  have h := ((airyAi_cos_integral (-x)).comp ((tendsto_id.const_mul_atTop hc0).atTop_add
    (tendsto_const_nhds (x := c)))).const_mul c⁻¹
  rw [show c⁻¹ * (π * Real.airyAi (-x)) = π / c * Real.airyAi (-x) by ring] at h
  exact h

end TauCeti
