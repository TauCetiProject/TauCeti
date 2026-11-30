/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Basic.Real.Sign

/-!
# Lévy inversion on intervals

The truncated inversion integral of a finite measure's characteristic function recovers its
mass on an open interval, with half of the mass at each endpoint. Symmetric integration
expresses the inversion kernel using `Real.sineIntegral`, whose bounds and limits give
dominated convergence against the measure.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.3.11.
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

/-- The truncated Lévy inversion integral over `[-T, T]`. The integrand takes the value zero
at the origin, a Lebesgue null set. -/
noncomputable def levyInversionIntegral (μ : Measure ℝ) (a b T : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t in (-T)..T, (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (t * I) * charFun μ t

/-- The characteristic equation of the truncated inversion integral. -/
theorem levyInversionIntegral_def (μ : Measure ℝ) (a b T : ℝ) :
    levyInversionIntegral μ a b T = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t in (-T)..T, (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (t * I) * charFun μ t :=
  (rfl)

private noncomputable def levyKernel (a b t x : ℝ) : ℂ :=
  (cexp (↑(t * (x - a)) * I) - cexp (↑(t * (x - b)) * I)) / (t * I)

private theorem norm_levyKernel_le (a b t x : ℝ) : ‖levyKernel a b t x‖ ≤ |b - a| := by
  by_cases ht : t = 0
  · simp [levyKernel, ht]
  have hfactor : cexp (↑(t * (x - a)) * I) - cexp (↑(t * (x - b)) * I) =
      cexp (↑(t * (x - b)) * I) * (cexp (I * ↑(t * (b - a))) - 1) := by
    conv_rhs => rw [mul_sub, mul_one, ← exp_add]
    congr 2
    push_cast
    ring
  have hbound : ‖cexp (I * ↑(t * (b - a))) - 1‖ / |t| ≤ |b - a| := by
    rw [div_le_iff₀ (abs_pos.mpr ht)]
    simpa [abs_mul, mul_comm] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (b - a)))
  rw [levyKernel, norm_div, hfactor]
  simpa [Complex.norm_exp, Complex.mul_re] using hbound

private theorem intervalIntegrable_levyKernel (a b x c d : ℝ) :
    IntervalIntegrable (fun t ↦ levyKernel a b t x) volume c d := by
  refine (intervalIntegrable_const (c := |b - a|)).mono_fun' ?_ ?_
  · exact (by unfold levyKernel; fun_prop :
      Measurable (fun t ↦ levyKernel a b t x)).aestronglyMeasurable
  · exact ae_of_all _ fun t ↦ norm_levyKernel_le a b t x

private theorem levyKernel_add_neg (a b t x : ℝ) :
    levyKernel a b t x + levyKernel a b (-t) x =
      2 * (((Real.sin (t * (x - a)) - Real.sin (t * (x - b))) / t : ℝ) : ℂ) := by
  by_cases ht : t = 0
  · simp [levyKernel, ht]
  unfold levyKernel
  simp only [exp_ofReal_mul_I]
  apply Complex.ext <;>
    simp [Complex.div_re, Complex.div_im, Complex.normSq, Real.sin_neg, Real.cos_neg] <;>
    field_simp <;> ring

private theorem integral_levyKernel (a b x T : ℝ) :
    ∫ t in (-T)..T, levyKernel a b t x =
      2 * ((Real.sineIntegral (T * (x - a)) - Real.sineIntegral (T * (x - b)) : ℝ) : ℂ) := by
  have hsin (u : ℝ) : IntervalIntegrable (fun t ↦ Real.sin (t * u) / t) volume 0 T := by
    simpa only [mul_comm] using Real.intervalIntegrable_sin_mul_div u 0 T
  have hint (u : ℝ) : (∫ t in (0 : ℝ)..T, Real.sin (t * u) / t) =
      Real.sineIntegral (T * u) := by
    simpa only [mul_comm, mul_zero, Real.sineIntegral_zero, sub_zero] using
      Real.integral_sin_mul_div_eq_sub u 0 T
  have hneg : (∫ t in (-T)..0, levyKernel a b t x) =
      ∫ t in (0 : ℝ)..T, levyKernel a b (-t) x := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg
      (fun t ↦ levyKernel a b t x) (a := 0) (b := T)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_levyKernel a b x (-T) 0) (intervalIntegrable_levyKernel a b x 0 T),
    hneg, add_comm, ← intervalIntegral.integral_add
      (intervalIntegrable_levyKernel a b x 0 T)
      (by simpa using ((intervalIntegrable_levyKernel a b x (-T) 0).comp_sub_left 0).symm)]
  simp_rw [levyKernel_add_neg, sub_div]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_sub (hsin (x - a)) (hsin (x - b)), hint, hint]

private theorem levyInversionIntegral_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b T : ℝ) :
    levyInversionIntegral μ a b T =
      ∫ x, ((Real.sineIntegral (T * (x - a)) -
        Real.sineIntegral (T * (x - b))) / Real.pi : ℝ) ∂μ := by
  have : IsFiniteMeasure (volume.restrict (uIoc (-T) T)) := by
    rw [uIoc]
    infer_instance
  have hint : Integrable (Function.uncurry fun t x ↦ levyKernel a b t x)
      ((volume.restrict (uIoc (-T) T)).prod μ) := by
    refine (integrable_const |b - a|).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact (by unfold levyKernel; fun_prop :
        Measurable (Function.uncurry fun t x ↦ levyKernel a b t x)).aestronglyMeasurable
    · exact norm_levyKernel_le a b p.1 p.2
  have hswap : (∫ t in (-T)..T,
      (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (t * I) * charFun μ t) =
      ∫ x, ∫ t in (-T)..T, levyKernel a b t x ∂volume ∂μ := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (intervalIntegral_integral_swap hint)
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1 with x
    unfold levyKernel
    rw [div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add]
    congr 3 <;> push_cast <;> ring
  rw [levyInversionIntegral_def, hswap, ← integral_const_mul]
  simp_rw [integral_levyKernel]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with x
  push_cast
  field_simp

private theorem tendsto_levyWeight {a b : ℝ} (hab : a < b) (x : ℝ) :
    Tendsto (fun T ↦ (Real.sineIntegral (T * (x - a)) -
      Real.sineIntegral (T * (x - b))) / Real.pi) atTop
      (𝓝 ((Ioo a b).indicator (1 : ℝ → ℝ) x +
        (({a} : Set ℝ).indicator (1 : ℝ → ℝ) x +
          ({b} : Set ℝ).indicator (1 : ℝ → ℝ) x) / 2)) := by
  have h := ((Real.tendsto_sineIntegral_mul_atTop (x - a)).sub
    (Real.tendsto_sineIntegral_mul_atTop (x - b))).div_const Real.pi
  convert h using 1
  congr 1
  rw [← Real.sign_sub_sub_sign_sub_div_two hab x, ← neg_sub a x, ← neg_sub b x,
    Real.sign_neg, Real.sign_neg]
  field_simp [Real.pi_ne_zero]
  ring

private theorem integral_levyWeight (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    (∫ x, (Ioo a b).indicator (1 : ℝ → ℝ) x +
      (({a} : Set ℝ).indicator (1 : ℝ → ℝ) x +
        ({b} : Set ℝ).indicator (1 : ℝ → ℝ) x) / 2 ∂μ) =
      μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2 := by
  have h1 : Integrable (1 : ℝ → ℝ) μ := integrable_const 1
  have hi := h1.indicator (s := Ioo a b) measurableSet_Ioo
  have ha := h1.indicator (measurableSet_singleton a)
  have hb := h1.indicator (measurableSet_singleton b)
  calc
    _ = (∫ x, (Ioo a b).indicator (1 : ℝ → ℝ) x ∂μ) +
        ∫ x, (({a} : Set ℝ).indicator (1 : ℝ → ℝ) x +
          ({b} : Set ℝ).indicator (1 : ℝ → ℝ) x) / 2 ∂μ :=
      integral_add hi ((ha.add hb).div_const 2)
    _ = _ := by
      rw [integral_div]
      have hs := integral_add ha hb
      rw [hs, integral_indicator_one measurableSet_Ioo,
        integral_indicator_one (measurableSet_singleton a),
        integral_indicator_one (measurableSet_singleton b)]

/-- **Lévy's inversion formula** for finite measures on the line. The truncated inversion
integrals recover the mass of the open interval, together with half of each endpoint mass. -/
theorem tendsto_levyInversionIntegral (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) :
    Tendsto (levyInversionIntegral μ a b) atTop
      (𝓝 ((μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2 : ℝ) : ℂ)) := by
  have hlim : Tendsto (fun T ↦ ∫ x, (Real.sineIntegral (T * (x - a)) -
      Real.sineIntegral (T * (x - b))) / Real.pi ∂μ) atTop
      (𝓝 (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) := by
    rw [← integral_levyWeight μ a b]
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (fun _ ↦ 2 * Real.sineIntegral Real.pi / Real.pi) ?_ ?_ (integrable_const _)
      (ae_of_all _ fun x ↦ tendsto_levyWeight hab x)
    · exact Eventually.of_forall fun T ↦ (by fun_prop : Continuous _).aestronglyMeasurable
    · refine Eventually.of_forall fun T ↦ ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos,
        div_le_div_iff_of_pos_right Real.pi_pos]
      have ha := Real.abs_sineIntegral_le (T * (x - a))
      have hb := Real.abs_sineIntegral_le (T * (x - b))
      exact (abs_sub _ _).trans (by linarith)
  simpa only [Function.comp_def, ← levyInversionIntegral_eq_integral] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlim

end TauCeti
