/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.MeanInequalities.Pow

/-!
# Weighted integrals of Osękowski's radial kernels

The two piecewise quadratic kernels used in Hilbert-space martingale subordination have
explicit Mellin integrals. The scalar function `osekKernel`, its rescaling formulas and
the explicit integrands below can be used independently of any Hilbert-space construction.
For `1 < p < 2`, the weighted tail is proportional to `t ^ (p - 3)`; for `2 < p`, the
kernel vanishes beyond the sum of the radii. Both weighted integrals are absolutely
convergent for nonnegative radii. The exact evaluations also hold for signed inputs
with `0 ≤ x + y`, and upper-range integrability holds for all real inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 349–353.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

open Set MeasureTheory
open scoped NNReal

namespace TauCeti

/-- Osękowski's radial kernel, with the first branch used below exponent two and the second
at and above two. Its intended arguments are nonnegative radii. -/
noncomputable def osekKernel (p x y : ℝ) : ℝ :=
  if p < 2 then (if x + y < 1 then y ^ 2 - x ^ 2 else 1 - 2 * x)
  else if x + y ≤ 1 then 0 else (y - 1) ^ 2 - x ^ 2

/-- The piecewise formula for the radial kernel. -/
theorem osekKernel_def (p x y : ℝ) :
    osekKernel p x y =
      if p < 2 then (if x + y < 1 then y ^ 2 - x ^ 2 else 1 - 2 * x)
      else if x + y ≤ 1 then 0 else (y - 1) ^ 2 - x ^ 2 := (rfl)

/-- Both kernels vanish at the origin. -/
@[simp]
theorem osekKernel_zero_zero (p : ℝ) : osekKernel p 0 0 = 0 := by
  simp [osekKernel_def]

/-- A kernel is nonpositive when its second radius is bounded by the first. -/
theorem osekKernel_nonpos (p : ℝ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    osekKernel p x y ≤ 0 := by
  rw [osekKernel_def]
  split_ifs <;> nlinarith

/-- The rescaled lower kernel for `p < 2` and positive scale `t`. -/
theorem osekKernel_div_of_lt_two {p x y t : ℝ} (hp : p < 2) (ht : 0 < t) :
    osekKernel p (x / t) (y / t) =
      if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t) := by
  simp only [osekKernel_def, ite_eq_left hp, ← add_div, div_lt_one ht]

/-- The rescaled upper kernel for `2 ≤ p` and positive scale `t`, including its zero interface. -/
theorem osekKernel_div_of_two_le {p x y t : ℝ} (hp : 2 ≤ p) (ht : 0 < t) :
    osekKernel p (x / t) (y / t) =
      if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0 := by
  simp only [osekKernel_def, ite_eq_right (not_lt.mpr hp), ← add_div, div_le_one ht]
  by_cases he : x + y = t
  · have hzero : (y / t - 1) ^ 2 - (x / t) ^ 2 = 0 := by
      have hy : y - t = -x := by linarith
      field_simp
      rw [hy]
      ring
    simp [he, hzero]
  · split_ifs <;> first | rfl | (exfalso; apply he; linarith)

private lemma osekowski_low_near {p x y t : ℝ} (ht : 0 < t) (hs : t ≤ x + y) :
    t ^ (p - 1) * (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t)) =
      t ^ (p - 1) - 2 * x * t ^ (p - 2) := by
  rw [ite_eq_right (not_lt.mpr hs)]
  rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one ht.ne' (p - 1)]
  field_simp

private lemma osekowski_low_far {p x y t : ℝ} (ht : 0 < t) (hs : x + y < t) :
    t ^ (p - 1) * (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t)) =
      (y ^ 2 - x ^ 2) * t ^ (p - 3) := by
  rw [ite_eq_left hs]
  rw [show p - 1 = (p - 3) + (2 : ℕ) by norm_num; ring,
    Real.rpow_add_natCast ht.ne']
  field_simp

private lemma osekowski_high_near {p x y t : ℝ} (ht : 0 < t) (hs : t ≤ x + y) :
    t ^ (p - 1) * (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0) =
      (y ^ 2 - x ^ 2) * t ^ (p - 3) - 2 * y * t ^ (p - 2) + t ^ (p - 1) := by
  rw [ite_eq_left hs]
  rw [show p - 2 = (p - 1) - 1 by ring, show p - 3 = (p - 1) - (2 : ℕ) by norm_num; ring,
    Real.rpow_sub_one ht.ne' (p - 1), Real.rpow_sub_natCast ht.ne' (p - 1) 2]
  field_simp
  ring

/-- For `1 < p < 2`, the rescaled kernel multiplied by `t ^ (p - 1)` is absolutely
integrable over `t > 0`, provided `0 ≤ x + y`. -/
theorem integrableOn_osekowski_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hsum : 0 ≤ x + y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))) (Ioi 0) := by
  by_cases hs : x + y = 0
  · have hy : y = -x := by linarith
    apply IntegrableOn.congr_fun (f := fun _ ↦ (0 : ℝ)) integrableOn_zero
      (fun t ht ↦ by simp [ht.out, hy, neg_div]) measurableSet_Ioi
  have hs : 0 < x + y := lt_of_le_of_ne hsum (Ne.symm hs)
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 1)).1
  have h₀ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 2)).1
  have hnear := (h₁.sub (h₀.const_mul (2 * x))).congr_fun
    (fun t ht ↦ (osekowski_low_near ht.1 ht.2).symm) measurableSet_Ioc
  have hfar := IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hs).const_mul (y ^ 2 - x ^ 2))
    (fun t ht ↦ (osekowski_low_far (hs.trans ht) ht).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hs.le]
  exact hnear.union hfar

/-- The Mellin integral of the radial kernel for `1 < p < 2` and `0 ≤ x + y`. -/
theorem integral_osekowski_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hsum : 0 ≤ x + y) :
    (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))) =
      2 * ((p - 1) * y - x) * (x + y) ^ (p - 1) / (p * (p - 1) * (2 - p)) := by
  by_cases hs : x + y = 0
  · have hy : y = -x := by linarith
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by simp [ht.out, hy, neg_div])]
    simp [hs, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hs : 0 < x + y := lt_of_le_of_ne hsum (Ne.symm hs)
  have hi := integrableOn_osekowski_lt_two hp h₂ hsum
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs.le)),
    intervalIntegral.integral_of_le hs.le]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ osekowski_low_near ht.1 ht.2),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ osekowski_low_far (hs.trans ht) ht)]
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 1)
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 2)
  rw [integral_sub h₁.1 (h₀.1.const_mul _)]
  simp only [integral_const_mul]
  simp only [← intervalIntegral.integral_of_le hs.le,
    integral_rpow (r := p - 1) (Or.inl (by linarith)),
    integral_rpow (r := p - 2) (Or.inl (by linarith)),
    integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hs]
  have e₁ : p - 2 + 1 = p - 1 := by ring
  have e₂ : p - 3 + 1 = p - 2 := by ring
  simp only [sub_add_cancel, e₁, e₂, Real.zero_rpow (by linarith : p ≠ 0),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
  simp only [show p - 2 = (p - 1) - 1 by ring,
    Real.rpow_sub_one hs.ne' (p - 1), Real.rpow_sub_one hs.ne' p]
  field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1),
    hs.ne', ne_of_lt (by linarith : p - 1 - 1 < 0), ne_of_gt (by linarith : 0 < 2 - p)]
  ring

/-- For `2 < p`, the rescaled kernel multiplied by `t ^ (p - 1)` is absolutely
integrable over `t > 0` for all real inputs. -/
theorem integrableOn_osekowski_gt_two {p x y : ℝ} (hp : 2 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)) (Ioi 0) := by
  have h₀ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 3)).1
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 2)).1
  have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 1)).1
  have hpoly : IntegrableOn (fun t : ℝ ↦ (y ^ 2 - x ^ 2) * t ^ (p - 3) -
      2 * y * t ^ (p - 2) + t ^ (p - 1)) (Ioc 0 (x + y)) :=
    ((h₀.const_mul _).sub (h₁.const_mul _)).add h₂
  have hnear := hpoly.congr_fun
    (fun t ht ↦ (osekowski_high_near ht.1 ht.2).symm) measurableSet_Ioc
  apply hnear.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro t ht
  have h : ¬ t ≤ x + y := fun h ↦ ht.2 ⟨ht.1, h⟩
  simp [h]

/-- The Mellin integral of the compactly supported radial kernel above exponent two. -/
theorem integral_osekowski_gt_two {p x y : ℝ} (hp : 2 < p)
    (hsum : 0 ≤ x + y) :
    (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)) =
      2 * (y - (p - 1) * x) * (x + y) ^ (p - 1) / (p * (p - 1) * (p - 2)) := by
  by_cases hs : x + y = 0
  · rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by simp [hs, not_le.mpr ht.out])]
    simp [hs, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hs : 0 < x + y := lt_of_le_of_ne hsum (Ne.symm hs)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun t ht ↦ by
      have h : ¬ t ≤ x + y := fun h ↦ ht.2 ⟨ht.1, h⟩
      simp [h])]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ osekowski_high_near ht.1 ht.2)]
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 3)
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 2)
  have h₂ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 1)
  rw [integral_add (f := fun t : ℝ ↦ (y ^ 2 - x ^ 2) * t ^ (p - 3) -
      2 * y * t ^ (p - 2)) (g := fun t : ℝ ↦ t ^ (p - 1))
      ((h₀.1.const_mul _).sub (h₁.1.const_mul _)) h₂.1,
    integral_sub (h₀.1.const_mul _) (h₁.1.const_mul _)]
  simp only [integral_const_mul]
  simp only [← intervalIntegral.integral_of_le hs.le,
    integral_rpow (r := p - 1) (Or.inl (by linarith)),
    integral_rpow (r := p - 2) (Or.inl (by linarith)),
    integral_rpow (r := p - 3) (Or.inl (by linarith))]
  have e₁ : p - 2 + 1 = p - 1 := by ring
  have e₂ : p - 3 + 1 = p - 2 := by ring
  simp only [sub_add_cancel, e₁, e₂, Real.zero_rpow (by linarith : p ≠ 0),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0),
    sub_zero]
  simp only [show p - 2 = (p - 1) - 1 by ring,
    Real.rpow_sub_one hs.ne' (p - 1), Real.rpow_sub_one hs.ne' p]
  field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1),
    hs.ne', ne_of_gt (by linarith : 0 < p - 1 - 1)]
  ring

private lemma osekowski_low_abs_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    |if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t)| ≤
      -(if x + y < t then -((x + y) / t) ^ 2 else 1 - 2 * ((x + y) / t)) := by
  have hu := div_nonneg hx ht.le
  have hv := div_nonneg hy ht.le
  rw [add_div]
  split_ifs with hs
  · rw [neg_neg, abs_le]
    constructor <;> nlinarith [mul_nonneg hu hv, sq_nonneg (x / t), sq_nonneg (y / t)]
  · have hs' : 1 ≤ x / t + y / t := by
      rw [← add_div, le_div_iff₀ ht]
      linarith
    rw [abs_le]
    constructor <;> linarith

/-- For `1 < p < 2`, the absolute kernel integral is bounded by the `p`th power of the sum of
the radii. The constant is explicit and independent of the radii. -/
theorem integral_abs_osekowski_le_of_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))|) ≤
      2 * (x + y) ^ p / (p * (p - 1) * (2 - p)) := by
  have hi := integrableOn_osekowski_lt_two hp h₂ (add_nonneg hx hy)
  have hj := integrableOn_osekowski_lt_two (x := x + y) (y := 0) hp h₂ (by positivity)
  have hle : (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))|) ≤
      -(∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
        (if (x + y) + 0 < t then (0 / t) ^ 2 - ((x + y) / t) ^ 2
          else 1 - 2 * ((x + y) / t))) := by
    rw [← integral_neg]
    apply setIntegral_mono_on hi.abs hj.neg measurableSet_Ioi
    intro t ht
    simp only [Pi.neg_apply]
    rw [← mul_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    simpa using osekowski_low_abs_le hx hy ht
  refine hle.trans_eq ?_
  rw [integral_osekowski_lt_two hp h₂ (by positivity)]
  simp only [add_zero, mul_zero, zero_sub]
  have hpow := Real.rpow_add_one' (add_nonneg hx hy) (by linarith : p - 1 + 1 ≠ 0)
  simp only [sub_add_cancel] at hpow
  rw [hpow]
  ring

private lemma osekowski_high_abs_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 1 ≤ u + v) :
    |(v - 1) ^ 2 - u ^ 2| ≤ (2 * (u + v) - 1) ^ 2 := by
  have hM : 0 ≤ 2 * (u + v) - 1 := by linarith
  have hu' : u ^ 2 ≤ (2 * (u + v) - 1) ^ 2 :=
    (sq_le_sq₀ hu hM).mpr (by linarith)
  have hv' : (v - 1) ^ 2 ≤ (2 * (u + v) - 1) ^ 2 := by
    rw [← sq_abs (v - 1)]
    exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg (v - 1)]

/-- The absolute kernel integral above two is bounded by the `p`th power of twice the
sum of the radii, with an explicit constant. -/
theorem integral_abs_osekowski_le_of_gt_two {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)|) ≤
      2 * (2 * (x + y)) ^ p / (p * (p - 1) * (p - 2)) := by
  have hi := integrableOn_osekowski_gt_two (x := x) (y := y) hp
  have hj := integrableOn_osekowski_gt_two (x := 0) (y := 2 * (x + y)) hp
  have hle : (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)|) ≤
      (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
        (if t ≤ 0 + 2 * (x + y) then (2 * (x + y) / t - 1) ^ 2 - (0 / t) ^ 2 else 0)) := by
    apply setIntegral_mono_on hi.abs hj measurableSet_Ioi
    intro t ht
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    by_cases hs : t ≤ x + y
    · have hst : t ≤ 0 + 2 * (x + y) := by linarith
      simp only [ite_eq_left hs, ite_eq_left hst, zero_div]
      have hs' : 1 ≤ x / t + y / t := by
        rw [← add_div, le_div_iff₀ ht.out]
        simpa using hs
      simpa [add_div, mul_div_assoc] using
        osekowski_high_abs_le (div_nonneg hx ht.le) (div_nonneg hy ht.le) hs'
    · simp only [ite_eq_right hs, abs_zero, zero_div]
      split_ifs <;> nlinarith [sq_nonneg (2 * (x + y) / t - 1)]
  refine hle.trans_eq ?_
  rw [integral_osekowski_gt_two hp (by positivity)]
  simp only [zero_add, mul_zero, sub_zero]
  have hpow := Real.rpow_add_one' (by positivity : 0 ≤ 2 * (x + y))
    (by linarith : p - 1 + 1 ≠ 0)
  simp only [sub_add_cancel] at hpow
  rw [hpow]
  ring

/-- A radius-independent `p`th-moment bound for the absolute kernel integral for `1 < p < 2`. -/
theorem exists_integral_abs_osekowski_le_of_lt_two {p : ℝ} (hp : 1 < p) (h₂ : p < 2) :
    ∃ C : ℝ≥0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
        (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))|) ≤
        C * (x ^ p + y ^ p) := by
  have : 0 < p := by linarith
  have : 0 < p - 1 := by linarith
  have : 0 < 2 - p := by linarith
  refine ⟨Real.toNNReal (2 * 2 ^ (p - 1) / (p * (p - 1) * (2 - p))), ?_⟩
  intro x y hx hy
  rw [Real.coe_toNNReal _ (by positivity)]
  have hadd : (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
    exact Real.rpow_add_le_mul_rpow_add_rpow hx hy hp.le
  refine (integral_abs_osekowski_le_of_lt_two hp h₂ hx hy).trans ?_
  calc
    2 * (x + y) ^ p / (p * (p - 1) * (2 - p)) ≤
        2 * (2 ^ (p - 1) * (x ^ p + y ^ p)) / (p * (p - 1) * (2 - p)) := by gcongr
    _ = _ := by ring

/-- A radius-independent `p`th-moment bound for the absolute kernel integral above two. -/
theorem exists_integral_abs_osekowski_le_of_gt_two {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
        (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)|) ≤
        C * (x ^ p + y ^ p) := by
  have : 0 < p := by linarith
  have : 0 < p - 1 := by linarith
  have : 0 < p - 2 := by linarith
  refine ⟨Real.toNNReal (2 * 2 ^ p * 2 ^ (p - 1) / (p * (p - 1) * (p - 2))), ?_⟩
  intro x y hx hy
  rw [Real.coe_toNNReal _ (by positivity)]
  have hadd : (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
    exact Real.rpow_add_le_mul_rpow_add_rpow hx hy (by linarith)
  refine (integral_abs_osekowski_le_of_gt_two hp hx hy).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hx hy)]
  calc
    2 * (2 ^ p * (x + y) ^ p) / (p * (p - 1) * (p - 2)) ≤
        2 * (2 ^ p * (2 ^ (p - 1) * (x ^ p + y ^ p))) / (p * (p - 1) * (p - 2)) := by gcongr
    _ = _ := by ring

/-- For `1 < p` and `p ≠ 2`, the Mellin integral of the radial kernel is absolutely
convergent. The condition `0 ≤ x + y` is required only when `p < 2`. -/
theorem integrableOn_rpow_mul_osekKernel_div {p x y : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2)
    (hxy : p < 2 → 0 ≤ x + y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (x / t) (y / t)) (Ioi 0) := by
  rcases lt_or_gt_of_ne hp₂ with h₂ | h₂
  · exact (integrableOn_osekowski_lt_two hp h₂ (hxy h₂)).congr_fun
      (fun t ht ↦ by rw [osekKernel_div_of_lt_two h₂ ht]) measurableSet_Ioi
  · exact (integrableOn_osekowski_gt_two h₂).congr_fun
      (fun t ht ↦ by rw [osekKernel_div_of_two_le h₂.le ht]) measurableSet_Ioi

end TauCeti
