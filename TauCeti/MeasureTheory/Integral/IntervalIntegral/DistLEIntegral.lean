/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Squared displacement bounded by interval energy

The squared displacement of a curve continuous on a closed interval and differentiable inside
is bounded by the interval length times the integral of its squared speed.

The line integral of a one-form along a closed curve is quadratically small. For a curve `f` with
`f a = f b` and a curve `B` of continuous linear maps, both `C¹` on `[a, b]`, the integral of `f'`
over `[a, b]` vanishes, so that `B` may be replaced by `B - B a`, and
`‖∫ t in a..b, B t (f' t)‖ ≤ (∫ t in a..b, ‖B' t‖) * ∫ t in a..b, ‖f' t‖`
(`ContDiffOn.norm_integral_clm_apply_deriv_le_of_eq`).

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open MeasureTheory Set
open scoped intervalIntegral

namespace ContinuousOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-- Squared displacement on an interval is at most its length times the integral of the
squared speed. The curve is continuous up to the endpoints and differentiable inside. -/
theorem norm_sub_sq_le_mul_integral_norm_deriv_sq (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hd : DifferentiableOn ℝ f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume a b) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖deriv f s‖ ^ 2 := by
  have hE := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hi
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖deriv f s‖) (volume.restrict (Ioo a b)) := by
    simpa only [Function.comp_def, Real.sqrt_sq, norm_nonneg] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)⁻¹) volume a b := intervalIntegrable_const
  obtain ⟨hV, hcs⟩ := TauCeti.intervalIntegrable_and_sq_integral_le_weighted
    (w := fun _ ↦ 1) hab hmeas
    (ae_of_all _ fun _ ↦ zero_lt_one) (by simpa only [one_mul] using hi)
    hconst
  have hdist := norm_sub_le_integral_of_norm_deriv_le_of_le hab hf hd
    (ae_of_all _ fun _ _ ↦ le_rfl) hV
  simp only [one_mul, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans (by rwa [mul_comm])

/-- Squared displacement on a subinterval is bounded by the length and squared-speed
integral of the larger interval. Continuity and differentiability are required only on the
closed and open subinterval, respectively. -/
theorem norm_sub_sq_le_mul_integral_norm_deriv_sq_of_le {l s t r : ℝ}
    (hf : ContinuousOn f (Icc s t)) (hls : l ≤ s) (hst : s ≤ t) (htr : t ≤ r)
    (hd : DifferentiableOn ℝ f (Ioo s t))
    (hi : IntervalIntegrable (fun u ↦ ‖deriv f u‖ ^ 2) volume l r) :
    ‖f t - f s‖ ^ 2 ≤ (r - l) * ∫ u in l..r, ‖deriv f u‖ ^ 2 := by
  have hlr := hls.trans (hst.trans htr)
  have his : IntervalIntegrable (fun u ↦ ‖deriv f u‖ ^ 2) volume s t :=
    hi.mono_set (by simpa only [uIcc_of_le hst, uIcc_of_le hlr] using
      Icc_subset_Icc hls htr)
  have hsub := intervalIntegral.integral_mono_interval hls hst htr
    (ae_of_all _ fun _ ↦ sq_nonneg _) hi
  exact (hf.norm_sub_sq_le_mul_integral_norm_deriv_sq hst hd his).trans
    (mul_le_mul (sub_le_sub htr hls) hsub
      (intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _)
      (sub_nonneg.mpr hlr))

end ContinuousOn

namespace ContDiffOn

/-- On a closed interval, the squared displacement of a continuously differentiable path is
bounded by the interval length times its squared-speed integral. -/
theorem norm_sub_sq_le_mul_integral_norm_deriv_sq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {v : ℝ → V} {a b t : ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b))
    (ht : t ∈ Icc a b) :
    ‖v t - v a‖ ^ 2 ≤ (b - a) * ∫ r in Icc a b, ‖deriv v r‖ ^ 2 := by
  have hab := ht.1.trans ht.2
  have hi : IntegrableOn (fun r ↦ ‖deriv v r‖ ^ 2) (Icc a b) :=
    hv.integrableOn_Icc_comp_deriv le_rfl (continuous_norm.pow 2)
  have hiab := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hi
  have hregular := hv.mono (Icc_subset_Icc_right ht.2)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact hregular.continuousOn.norm_sub_sq_le_mul_integral_norm_deriv_sq_of_le le_rfl ht.1 ht.2
    ((hregular.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self) hiab

end ContDiffOn

/-- **Line integrals along closed curves are quadratically small.** Let `B` be a curve of
continuous linear maps and `f` a curve with `f a = f b`, both `C¹` on `[a, b]`. Then
`‖∫ t in a..b, B t (f' t)‖ ≤ (∫ t in a..b, ‖B' t‖) * ∫ t in a..b, ‖f' t‖`. -/
theorem ContDiffOn.norm_integral_clm_apply_deriv_le_of_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ → E →L[ℝ] F} {f : ℝ → E}
    {a b : ℝ} (hB : ContDiffOn ℝ 1 B (Icc a b)) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hab : a ≤ b)
    (h : f a = f b) :
    ‖∫ t in a..b, B t (deriv f t)‖ ≤ (∫ t in a..b, ‖deriv B t‖) * ∫ t in a..b, ‖deriv f t‖ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hBu : ContDiffOn ℝ 1 B (uIcc a b) := by rwa [uIcc_of_le hab]
  have hfu : ContDiffOn ℝ 1 f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hB' : IntervalIntegrable (fun t ↦ ‖deriv B t‖) volume a b :=
    hBu.intervalIntegrable_comp_deriv le_rfl continuous_norm
  have hf' : IntervalIntegrable (fun t ↦ ‖deriv f t‖) volume a b :=
    hfu.intervalIntegrable_comp_deriv le_rfl continuous_norm
  by_cases hF : CompleteSpace F
  swap
  · rw [intervalIntegral.integral_of_le hab, integral_of_not_completeSpace hF, norm_zero]
    exact mul_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hdf (t : ℝ) (ht : t ∈ Ioo a b) : DifferentiableAt ℝ f t :=
    (hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  -- On `(a, b)` the derivative of `f` is its derivative within `[a, b]`, continuous on `[a, b]`.
  have hBf : IntervalIntegrable (fun t ↦ B t (deriv f t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine (((hB.continuousOn.clm_apply (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt)
      le_rfl)).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioo
    simp only [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hBaf : IntervalIntegrable (fun t ↦ B a (deriv f t)) volume a b :=
    hfu.intervalIntegrable_comp_deriv le_rfl (B a).continuous
  have hint : ∫ t in a..b, B a (deriv f t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (f := fun t ↦ B a (f t))
      ((B a).continuous.comp_continuousOn hf.continuousOn)
      (fun t ht ↦ (B a).hasFDerivAt.comp_hasDerivAt t (hdf t ht).hasDerivAt) hBaf, h, sub_self]
  have hsub : ∫ t in a..b, B t (deriv f t) = ∫ t in a..b, (B t - B a) (deriv f t) := by
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub hBf hBaf, hint, sub_zero]
  have hle (t : ℝ) (ht : t ∈ Icc a b) : ‖B t - B a‖ ≤ ∫ t in a..b, ‖deriv B t‖ := by
    have hIcc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    refine (norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 (hB.continuousOn.mono hIcc)
      ((hB.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hIcc))
      (ae_of_all _ fun _ _ ↦ le_rfl) (hB'.mono_set ?_)).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ ↦ norm_nonneg _) hB')
    rwa [uIcc_of_le ht.1, uIcc_of_le hab]
  rw [hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht ↦ ?_)
    (hf'.const_mul _)
  exact ((B t - B a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hle t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
