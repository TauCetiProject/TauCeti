/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mixed squared-cosecant integral

We bound the integral of a product of two squared cosecants over the two arcs left after
cutting out neighborhoods of their poles. This is the integral majorant used for the mixed
row sum in the weighted Hilbert inequality. The bound is that of Montgomery and Vaughan,
*Hilbert's inequality*, J. London Math. Soc. (2) **8** (1974), 73–82, Lemma 5. We use a
real antiderivative: the cotangent and logarithmic corrections at the cut endpoints both
have nonpositive sign.

Between consecutive poles the kernel is log-convex, hence convex
(`TauCeti.convexOn_inv_sin_sq_mul_inv_sin_sub_sq_Ioo_left` and `_right`), which is what the
midpoint comparison of a row sum with this integral needs.
-/

public section

open Real Set

namespace TauCeti

/-- The cotangent-logarithm primitive for the product of squared cosecants at `x` and `x - a`,
valid where `sin a`, `sin x`, and `sin (x - a)` are nonzero. -/
noncomputable def mixedCosecantPrimitive (a x : ℝ) : ℝ :=
  (-cot x - cot (x - a) + 2 * cot a * (log (sin x) - log (sin (x - a)))) / sin a ^ 2

/-- The explicit formula for `mixedCosecantPrimitive`. -/
theorem mixedCosecantPrimitive_def (a x : ℝ) :
    mixedCosecantPrimitive a x =
      (-cot x - cot (x - a) + 2 * cot a * (log (sin x) - log (sin (x - a)))) / sin a ^ 2 := (rfl)

/-- The mixed cosecant primitive differentiates to the product of squared cosecants where
neither sine vanishes and the shift is not a multiple of `π`. -/
theorem hasDerivAt_mixedCosecantPrimitive {a x : ℝ}
    (ha : sin a ≠ 0) (hx : sin x ≠ 0) (hxa : sin (x - a) ≠ 0) :
    HasDerivAt (mixedCosecantPrimitive a) ((sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) x := by
  unfold mixedCosecantPrimitive
  have hs := (hasDerivAt_sin (x - a)).comp_sub_const x a
  have ht := (hasDerivAt_cot hxa).comp_sub_const x a
  refine (((hasDerivAt_cot hx).fun_neg.fun_sub ht).fun_add
    ((((hasDerivAt_sin x).log hx).fun_sub (hs.log hxa)).const_mul (2 * cot a))).div_const
    (sin a ^ 2) |>.congr_deriv ?_
  simp only [neg_neg, ← cot_eq_cos_div_sin, ← div_eq_mul_inv]
  -- The cotangent subtraction identity reduces the derivative to a polynomial identity.
  have hprod := cot_mul_cot_add_one_eq_cot_sub_mul_sub hx hxa (by rwa [sub_sub_cancel])
  simp only [div_eq_mul_inv, inv_sin_sq_eq_one_add_cot_sq ha,
    inv_sin_sq_eq_one_add_cot_sq hx, inv_sin_sq_eq_one_add_cot_sq hxa]
  rw [sub_sub_cancel] at hprod
  linear_combination (2 * cot a ^ 2 + 1 - cot x * cot (x - a) -
    cot a * (cot (x - a) - cot x)) * hprod

/-- The mixed squared-cosecant kernel is continuous where neither sine vanishes. -/
theorem continuousOn_inv_sin_sq_mul_inv_sin_sub_sq (a : ℝ) :
    ContinuousOn (fun x ↦ (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹)
      {x | sin x ≠ 0 ∧ sin (x - a) ≠ 0} := by
  let s := {x : ℝ | sin x ≠ 0 ∧ sin (x - a) ≠ 0}
  have hs : Continuous (fun x : ℝ ↦ sin (x - a)) := by fun_prop
  have h₁ : ContinuousOn (fun x ↦ (sin x ^ 2)⁻¹) s :=
    (continuous_sin.pow 2).continuousOn.fun_inv₀ (fun _ hx ↦ pow_ne_zero _ hx.1)
  have h₂ : ContinuousOn (fun x ↦ (sin (x - a) ^ 2)⁻¹) s :=
    (hs.pow 2).continuousOn.fun_inv₀ (fun _ hx ↦ pow_ne_zero _ hx.2)
  exact h₁.fun_mul h₂

/-- The logarithm of the squared cosecant is convex between the poles at `0` and `π`,
because `log ∘ sin` is concave there. -/
private theorem convexOn_log_inv_sin_sq_Ioo :
    ConvexOn ℝ (Ioo 0 π) (fun x ↦ log (sin x ^ 2)⁻¹) := by
  have hsin := strictConcaveOn_sin_Icc.concaveOn.subset Ioo_subset_Icc_self (convex_Ioo 0 π)
  have himg : sin '' Ioo 0 π ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hconv : Convex ℝ (sin '' Ioo 0 π) :=
    (isPreconnected_Ioo.image sin continuous_sin.continuousOn).convex
  have hlog : ConcaveOn ℝ (Ioo 0 π) (log ∘ sin) :=
    (strictConcaveOn_log_Ioi.concaveOn.subset himg hconv).comp hsin
      (strictMonoOn_log.monotoneOn.mono himg)
  refine (hlog.neg.smul (by norm_num : (0 : ℝ) ≤ 2)).congr fun x _ ↦ ?_
  simp only [Function.comp_apply, Pi.neg_apply, smul_eq_mul, log_inv, log_pow]
  push_cast
  ring

/-- On a convex set between poles of both factors, the mixed squared-cosecant kernel is
log-convex, hence convex. The second factor is written with a shift `c` that differs from `a`
by a multiple of `π`, so that the set lies between consecutive poles of `sin (x - c)`. -/
private theorem convexOn_inv_sin_sq_mul_inv_sin_sub_sq {s : Set ℝ} {a c : ℝ}
    (hs : Convex ℝ s) (h₀ : s ⊆ Ioo 0 π) (hc : s ⊆ Ioo c (c + π))
    (hac : ∀ x, sin (x - a) ^ 2 = sin (x - c) ^ 2) :
    ConvexOn ℝ s (fun x ↦ (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) := by
  have h₁ : ConvexOn ℝ s (fun x ↦ log (sin x ^ 2)⁻¹) := convexOn_log_inv_sin_sq_Ioo.subset h₀ hs
  have h₂ : ConvexOn ℝ s (fun x ↦ log (sin (x - c) ^ 2)⁻¹) := by
    refine ((convexOn_log_inv_sin_sq_Ioo.translate_right (-c)).subset (fun x hx ↦ ?_) hs).congr
      fun x _ ↦ by simp only [Function.comp_apply, neg_add_eq_sub]
    obtain ⟨hl, hu⟩ := hc hx
    exact ⟨by linarith, by linarith⟩
  -- The exponential of a convex function is convex.
  have hexp : ConvexOn ℝ s (fun x ↦ exp (log (sin x ^ 2)⁻¹ + log (sin (x - c) ^ 2)⁻¹)) := by
    refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
    exact (exp_le_exp.mpr ((h₁.add h₂).2 hx hy hu hv huv)).trans
      (convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv)
  refine hexp.congr fun x hx ↦ ?_
  obtain ⟨hl, hu⟩ := hc hx
  have hx₁ : 0 < sin x := sin_pos_of_pos_of_lt_pi (h₀ hx).1 (h₀ hx).2
  have hx₂ : 0 < sin (x - c) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  dsimp only
  rw [exp_add, exp_log (by positivity), exp_log (by positivity), hac]

/-- The mixed squared-cosecant kernel is convex between its poles at `0` and `a`. -/
theorem convexOn_inv_sin_sq_mul_inv_sin_sub_sq_Ioo_left {a : ℝ} (ha : a ≤ π) :
    ConvexOn ℝ (Ioo 0 a) (fun x ↦ (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) :=
  convexOn_inv_sin_sq_mul_inv_sin_sub_sq (c := a - π) (convex_Ioo 0 a)
    (Ioo_subset_Ioo_right ha) (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun x ↦ by rw [show x - (a - π) = x - a + π by ring, sin_add_pi, neg_sq]

/-- The mixed squared-cosecant kernel is convex between its poles at `a` and `π`. -/
theorem convexOn_inv_sin_sq_mul_inv_sin_sub_sq_Ioo_right {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Ioo a π) (fun x ↦ (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) :=
  convexOn_inv_sin_sq_mul_inv_sin_sub_sq (c := a) (convex_Ioo a π)
    (Ioo_subset_Ioo_left ha) (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩) fun _ ↦ rfl

/-- The oriented integral of the mixed squared-cosecant kernel on a pole-free interval,
for a shift that is not a multiple of `π`, is the endpoint difference of
`mixedCosecantPrimitive`. The endpoint formula is given by `mixedCosecantPrimitive_def`. -/
theorem integral_inv_sin_sq_mul_inv_sin_sub_sq {a l u : ℝ} (ha : sin a ≠ 0)
    (h : ∀ x ∈ uIcc l u, sin x ≠ 0 ∧ sin (x - a) ≠ 0) :
    (∫ x in l..u, (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) =
      mixedCosecantPrimitive a u - mixedCosecantPrimitive a l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_mixedCosecantPrimitive ha (h x hx).1 (h x hx).2)
    ((continuousOn_inv_sin_sq_mul_inv_sin_sub_sq a).mono h).intervalIntegrable

private theorem mixed_cut_correction_nonpos {a b : ℝ} (hb : 0 < b)
    (hba : b < a) (hab : a + b < π) :
    cot (a + b) - cot (a - b) +
      2 * cot a * (log (sin (a - b)) - log (sin (a + b))) ≤ 0 := by
  have hm : 0 < sin (a - b) := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hba) (by linarith)
  have hp : 0 < sin (a + b) := sin_pos_of_pos_of_lt_pi (by linarith) hab
  have ha : 0 < sin a := sin_pos_of_pos_of_lt_pi (hb.trans hba) (by linarith)
  have hcot : cot (a + b) ≤ cot (a - b) := by
    simp only [cot_eq_cos_div_sin]
    apply (div_le_div_iff₀ hp hm).2
    have hs : 0 < sin ((a + b) - (a - b)) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub] at hs
    linarith
  have hs : sin (a + b) - sin (a - b) = 2 * cos a * sin b := by
    rw [sin_add, sin_sub]
    ring
  have hb' : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hlog : 2 * cot a * (log (sin (a - b)) - log (sin (a + b))) ≤ 0 := by
    rw [cot_eq_cos_div_sin]
    by_cases hc : 0 ≤ cos a
    · have hsin : sin (a - b) ≤ sin (a + b) := by nlinarith [mul_nonneg hc hb'.le]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (log_le_log hm hsin))
    · have hcos : cos a ≤ 0 := le_of_not_ge hc
      have hsin : sin (a + b) ≤ sin (a - b) := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hcos hb'.le]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg hcos ha.le))
        (sub_nonneg.mpr (log_le_log hp hsin))
  linarith

private theorem mixed_cut_endpoints_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hba : b < a) (hca : c < a) (hab : a + b < π) (hac : a + c < π) :
    (mixedCosecantPrimitive a (a - c) - mixedCosecantPrimitive a b) +
      (mixedCosecantPrimitive a (π - b) - mixedCosecantPrimitive a (a + c)) ≤
      (2 * cot b + 2 * cot c) / sin a ^ 2 := by
  -- Pair the two endpoints of each cut, using reflection and periodicity at the first cut.
  have hb' := mixed_cut_correction_nonpos hb hba hab
  have hc' := mixed_cut_correction_nonpos hc hca hac
  have hneg : b - a = -(a - b) := neg_sub a b |>.symm
  have hreflect : π - b - a = π - (a + b) := by ring
  simp only [mixedCosecantPrimitive_def, sub_sub_cancel_left, cot_neg, cot_pi_sub, sin_neg,
    sin_pi_sub, log_neg_eq_log, add_sub_cancel_left, hneg, hreflect]
  simp only [← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith

/-- The integral of the mixed squared-cosecant kernel over the two gaps between the cuts
of radii `b` and `c` about `0` and `a`, on a circle of circumference `π`. Each cut radius
is less than the distance between the poles. The integrals are oriented, so the estimate
also holds when the cuts overlap and a gap is reversed. -/
theorem integral_inv_sin_sq_mul_inv_sin_sub_sq_add_integral_le {a b c : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hba : b < min a (π - a)) (hca : c < min a (π - a)) :
    (∫ x in b..a - c, (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) +
      (∫ x in a + c..π - b, (sin x ^ 2)⁻¹ * (sin (x - a) ^ 2)⁻¹) ≤
      (2 * cot b + 2 * cot c) / sin a ^ 2 := by
  obtain ⟨hb1, hb2⟩ := lt_min_iff.mp hba
  obtain ⟨hc1, hc2⟩ := lt_min_iff.mp hca
  have ha : 0 < a := hb.trans hb1
  have haπ : a < π := by linarith
  have hsin := (sin_pos_of_pos_of_lt_pi ha haπ).ne'
  have h₁ : ∀ x ∈ uIcc b (a - c), sin x ≠ 0 ∧ sin (x - a) ≠ 0 := by
    have hgap : uIcc b (a - c) ⊆ Ioo 0 a :=
      ordConnected_Ioo.uIcc_subset ⟨hb, hb1⟩ ⟨sub_pos.mpr hc1, sub_lt_self _ hc⟩
    intro x hx
    have h := hgap hx
    exact ⟨(sin_pos_of_pos_of_lt_pi h.1 (h.2.trans haπ)).ne',
      (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h.2) (by linarith [h.1])).ne⟩
  have h₂ : ∀ x ∈ uIcc (a + c) (π - b), sin x ≠ 0 ∧ sin (x - a) ≠ 0 := by
    have hgap : uIcc (a + c) (π - b) ⊆ Ioo a π :=
      ordConnected_Ioo.uIcc_subset ⟨by linarith, by linarith⟩ ⟨by linarith, sub_lt_self _ hb⟩
    intro x hx
    have h := hgap hx
    exact ⟨(sin_pos_of_pos_of_lt_pi (ha.trans h.1) h.2).ne',
      (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.1) (by linarith [h.2])).ne'⟩
  calc
    _ = (mixedCosecantPrimitive a (a - c) - mixedCosecantPrimitive a b) +
        (mixedCosecantPrimitive a (π - b) - mixedCosecantPrimitive a (a + c)) :=
      congrArg₂ (· + ·) (integral_inv_sin_sq_mul_inv_sin_sub_sq hsin h₁)
        (integral_inv_sin_sq_mul_inv_sin_sub_sq hsin h₂)
    _ ≤ _ := mixed_cut_endpoints_le hb hc hb1 hc1 (by linarith) (by linarith)

/-- The mixed squared-cosecant integral on the unit circle, with angular cut radii
`π * b` and `π * c`. The right-hand side has inverse-linear dependence on each radius. -/
theorem integral_inv_sin_pi_mul_sq_mul_inv_sin_pi_mul_sub_sq_add_integral_le {a b c : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hba : b < min a (1 - a)) (hca : c < min a (1 - a)) :
    (∫ x in b..a - c, (sin (π * x) ^ 2)⁻¹ * (sin (π * (x - a)) ^ 2)⁻¹) +
      (∫ x in a + c..1 - b, (sin (π * x) ^ 2)⁻¹ * (sin (π * (x - a)) ^ 2)⁻¹) ≤
      (2 / (π ^ 2 * b) + 2 / (π ^ 2 * c)) / sin (π * a) ^ 2 := by
  have hscale {r : ℝ} (hr : r < min a (1 - a)) : π * r < min (π * a) (π - π * a) := by
    rw [lt_min_iff] at hr ⊢
    exact ⟨mul_lt_mul_of_pos_left hr.1 pi_pos,
      by simpa only [mul_sub, mul_one] using mul_lt_mul_of_pos_left hr.2 pi_pos⟩
  have hcot {r : ℝ} (hr : 0 < r) (hr' : r < min a (1 - a)) : cot (π * r) ≤ (π * r)⁻¹ := by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hr'
    have hpos : 0 < π * r := mul_pos pi_pos hr
    have hhalf : π * r < π / 2 := calc
      π * r < π * (1 / 2) := mul_lt_mul_of_pos_left (by linarith) pi_pos
      _ = π / 2 := by ring
    rw [← tan_inv_eq_cot]
    exact inv_anti₀ hpos (le_tan hpos.le hhalf)
  let f (x : ℝ) := (sin x ^ 2)⁻¹ * (sin (x - π * a) ^ 2)⁻¹
  have hsubst (l u : ℝ) :
      (∫ x in l..u, (sin (π * x) ^ 2)⁻¹ * (sin (π * (x - a)) ^ 2)⁻¹) =
        π⁻¹ * ∫ x in π * l..π * u, f x := by
    simpa only [f, mul_sub, smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left (a := l) (b := u) f pi_ne_zero)
  rw [hsubst b (a - c), hsubst (a + c) (1 - b), ← mul_add,
    mul_sub π a c, mul_add π a c, mul_sub π 1 b, mul_one]
  dsimp only [f]
  calc
    _ ≤ π⁻¹ * ((2 * cot (π * b) + 2 * cot (π * c)) / sin (π * a) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (integral_inv_sin_sq_mul_inv_sin_sub_sq_add_integral_le
          (by positivity) (by positivity) (hscale hba) (hscale hca)) (by positivity)
    _ ≤ π⁻¹ * ((2 * (π * b)⁻¹ + 2 * (π * c)⁻¹) / sin (π * a) ^ 2) := by
      gcongr
      · exact hcot hb hba
      · exact hcot hc hca
    _ = _ := by ring

end TauCeti
