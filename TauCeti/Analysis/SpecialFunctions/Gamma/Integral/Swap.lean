/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.ComplexRate

/-!
# Interchanging a Gamma integral with a half-line integral

For `Re s > 0`, `Re w ≥ 0` and a function `g` on `(0, ∞)`, the double integral

```text
∫₀^∞ ∫₀^∞ t^{s-1} e^{-(w + u) t} g(u) du dt = Γ(s) ∫₀^∞ (w + u)^{-s} g(u) du
```

holds as soon as `u ↦ (Re w + u)^{-Re s} ‖g(u)‖` is integrable on `(0, ∞)`: the inner Gamma
integral with complex rate `w + u` is `Γ(s) (w + u)^{-s}`, and for a.e. strongly measurable `g`,
Tonelli identifies the weighted norm condition with integrability of the double integrand.
Indeed, the Gamma integral of the norm is `Γ(Re s) (Re w + u)^{-Re s}`.
This is the step by which Laplace and Mellin transforms of
functions given by Laplace integrals, such as Tricomi's function, are evaluated.

## Main results

* `Complex.integrable_cpow_mul_exp_neg_mul_mul_prod`: the double integrand is integrable on
  `(0, ∞) × (0, ∞)` when `g` is a.e. strongly measurable on `(0, ∞)`.
* `Complex.integral_integral_cpow_mul_exp_neg_mul_mul`: the value of the double integral, with
  the integrability of the outer integrand; it needs no measurability of `g`, since all its
  integrals vanish otherwise.

The integrability argument generalizes the double-kernel estimates of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Confluent/Integrals/Laplace.lean` and
`DLMF/Confluent/TricomiLaplace.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

/-- The double integrand `t^{s-1} e^{-(w + u) t} g(u)` is integrable on `(0, ∞) × (0, ∞)` when
`Re s > 0`, `Re w ≥ 0`, `g` is a.e. strongly measurable on `(0, ∞)`, and
`u ↦ (Re w + u)^{-Re s} ‖g(u)‖` is integrable on `(0, ∞)`. -/
theorem integrable_cpow_mul_exp_neg_mul_mul_prod {s w : ℂ} (hs : 0 < s.re) (hw : 0 ≤ w.re)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hgi : IntegrableOn (fun u : ℝ => (w.re + u) ^ (-s.re) * ‖g u‖) (Ioi 0)) :
    Integrable (Function.uncurry fun t u : ℝ => (t : ℂ) ^ (s - 1) * exp (-((w + u) * t)) * g u)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hre (u : ℝ) (hu : 0 < u) : 0 < (w + u).re := by simp only [add_re, ofReal_re]; linarith
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t u : ℝ => (t : ℂ) ^ (s - 1) * exp (-((w + u) * t)) * g u)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul hg.comp_snd
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact (integrableOn_cpow_mul_exp_neg_mul_Ioi hs (hre u hu)).mul_const (g u)
  · refine (hgi.const_mul (Real.Gamma s.re)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hwu : 0 < w.re + u := by linarith
    simp only [Function.uncurry_apply_pair, norm_mul (_ * _) (g u)]
    rw [integral_mul_const, TauCeti.integral_norm_cpow_mul_exp_neg_mul_Ioi hs (hre u hu)]
    simp only [add_re, ofReal_re, one_div, Real.inv_rpow hwu.le, Real.rpow_neg hwu.le]
    ring

/-- **Interchange of a Gamma integral and a half-line integral.** For `Re s > 0`, `Re w ≥ 0` and
`u ↦ (Re w + u)^{-Re s} ‖g(u)‖` integrable on `(0, ∞)`, the function
`t ↦ ∫₀^∞ t^{s-1} e^{-(w + u) t} g(u) du` is integrable on `(0, ∞)` and
`∫₀^∞ ∫₀^∞ t^{s-1} e^{-(w + u) t} g(u) du dt = Γ(s) ∫₀^∞ (w + u)^{-s} g(u) du`. When `g` is not
a.e. strongly measurable on `(0, ∞)`, all these integrals are `0`. -/
theorem integral_integral_cpow_mul_exp_neg_mul_mul {s w : ℂ} (hs : 0 < s.re) (hw : 0 ≤ w.re)
    {g : ℝ → ℂ} (hgi : IntegrableOn (fun u : ℝ => (w.re + u) ^ (-s.re) * ‖g u‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => ∫ u in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-((w + u) * t)) * g u)
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-((w + u) * t)) * g u =
        Gamma s * ∫ u in Ioi (0 : ℝ), (w + u) ^ (-s) * g u := by
  have hre (u : ℝ) (hu : 0 < u) : 0 < (w + u).re := by simp only [add_re, ofReal_re]; linarith
  by_cases hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))
  · have hi := integrable_cpow_mul_exp_neg_mul_mul_prod hs hw hg hgi
    refine ⟨hi.integral_prod_left, ?_⟩
    rw [integral_integral_swap hi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [integral_mul_const, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs (hre u hu), mul_assoc]
  -- Multiplying by either nonvanishing kernel preserves failure of a.e. strong measurability.
  have hK : ∀ t ∈ Ioi (0 : ℝ),
      ∫ u in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-((w + u) * t)) * g u = 0 := by
    intro t (ht : 0 < t)
    refine integral_non_aestronglyMeasurable fun hm => hg
      ((aestronglyMeasurable_fun_smul_iff₀
        (c := fun u : ℝ => (t : ℂ) ^ (s - 1) * exp (-((w + u) * t)))
        (by fun_prop) (Filter.Eventually.of_forall fun _ => ?_)).mp hm)
    exact mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 ht.ne'))) (exp_ne_zero _)
  have hR : ∫ u in Ioi (0 : ℝ), (w + u) ^ (-s) * g u = 0 := by
    refine integral_non_aestronglyMeasurable fun hm => hg
      ((aestronglyMeasurable_fun_smul_iff₀ (c := fun u : ℝ => (w + u) ^ (-s))
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_).mp hm)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact cpow_ne_zero_iff.2 (Or.inl fun h => (hre u hu).ne' (by rw [h, zero_re]))
  refine ⟨integrableOn_zero.congr_fun (fun t ht => (hK t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hK, hR, integral_zero, mul_zero]

end Complex
