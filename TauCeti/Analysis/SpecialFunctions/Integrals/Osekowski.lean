/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Weighted integrals of Osękowski's radial kernels

The two piecewise quadratic kernels used in Hilbert-space martingale subordination have
explicit Mellin integrals. The formulas below use nonnegative radii and write the kernels
out explicitly, so they can be used independently of any Hilbert-space construction.
The integral below exponent two has a quadratic tail; above two the kernel is supported
in the interval from zero to the sum of the radii. Both integrals are absolutely convergent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 349–353.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

open Set MeasureTheory
open scoped NNReal

namespace TauCeti

private lemma osekowski_low_near {p x y t : ℝ} (ht : 0 < t) (hs : t ≤ x + y) :
    t ^ (p - 1) * (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t)) =
      t ^ (p - 1) - 2 * x * t ^ (p - 2) := by
  rw [ite_eq_right (not_lt.mpr hs)]
  have hr : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1; ring
  rw [hr]
  field_simp

private lemma osekowski_low_far {p x y t : ℝ} (ht : 0 < t) (hs : x + y < t) :
    t ^ (p - 1) * (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t)) =
      (y ^ 2 - x ^ 2) * t ^ (p - 3) := by
  rw [ite_eq_left hs]
  have hr : t ^ (p - 1) = t ^ (p - 3) * t ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast t 2]
    rw [← Real.rpow_add ht]
    congr 1; ring
  rw [hr]
  field_simp

private lemma osekowski_high_near {p x y t : ℝ} (ht : 0 < t) (hs : t ≤ x + y) :
    t ^ (p - 1) * (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0) =
      (y ^ 2 - x ^ 2) * t ^ (p - 3) - 2 * y * t ^ (p - 2) + t ^ (p - 1) := by
  rw [ite_eq_left hs]
  have h₁ : t ^ (p - 2) = t ^ (p - 3) * t := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1; ring
  have h₂ : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1; ring
  rw [h₂, h₁]
  field_simp
  ring

/-- Absolute convergence of the rescaled radial kernel for `1 < p < 2`. -/
theorem integrableOn_osekowski_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))) (Ioi 0) := by
  by_cases hs : x + y = 0
  · have : x = 0 ∧ y = 0 := by constructor <;> linarith
    apply IntegrableOn.congr_fun (f := fun _ ↦ (0 : ℝ)) integrableOn_zero
      (fun t ht ↦ by simp [this.1, this.2, ht.out]) measurableSet_Ioi
  have hs : 0 < x + y := lt_of_le_of_ne (by positivity) (Ne.symm hs)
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

/-- The Mellin integral of the radial kernel below exponent two. -/
theorem integral_osekowski_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))) =
      2 * ((p - 1) * y - x) * (x + y) ^ (p - 1) / (p * (p - 1) * (2 - p)) := by
  by_cases hs : x + y = 0
  · have : x = 0 ∧ y = 0 := by constructor <;> linarith
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by simp [this.1, this.2, ht.out])]
    simp [this.1, this.2]
  have hs : 0 < x + y := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  have hi := integrableOn_osekowski_lt_two hp h₂ hx hy
  rw [← Ioc_union_Ioi_eq_Ioi hs.le, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hs.le))]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ osekowski_low_near ht.1 ht.2),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ osekowski_low_far (hs.trans ht) ht)]
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 1)
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 2)
  rw [integral_sub h₁.1 (h₀.1.const_mul _), integral_const_mul, integral_const_mul,
    ← intervalIntegral.integral_of_le hs.le, ← intervalIntegral.integral_of_le hs.le,
    integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)),
    integral_Ioi_rpow_of_lt (by linarith) hs]
  have hr : (x + y) ^ (p - 2) * (x + y) = (x + y) ^ (p - 1) := by
    rw [← Real.rpow_add_one hs.ne']
    congr 1; ring
  have hr' : (x + y) ^ (p - 1) * (x + y) = (x + y) ^ p := by
    rw [← Real.rpow_add_one hs.ne']
    congr 1; ring
  have e₁ : p - 2 + 1 = p - 1 := by ring
  have e₂ : p - 3 + 1 = p - 2 := by ring
  simp only [sub_add_cancel, e₁, e₂, Real.zero_rpow (by linarith : p ≠ 0),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
  rw [← hr', ← hr]
  field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1),
    ne_of_lt (by linarith : p - 2 < 0), ne_of_gt (by linarith : 0 < 2 - p)]
  ring

/-- Absolute convergence of the rescaled radial kernel for `2 < p`. -/
theorem integrableOn_osekowski_gt_two {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)) (Ioi 0) := by
  have hs : 0 ≤ x + y := add_nonneg hx hy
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
  have hfar := IntegrableOn.congr_fun (f := fun _ ↦ (0 : ℝ)) integrableOn_zero
    (μ := volume) (s := Ioi (x + y)) (g := fun t : ℝ ↦ t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0))
    (fun t ht ↦ by simp [not_le.mpr ht.out]) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hs]
  exact hnear.union hfar

/-- The Mellin integral of the compactly supported radial kernel above exponent two. -/
theorem integral_osekowski_gt_two {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)) =
      2 * (y - (p - 1) * x) * (x + y) ^ (p - 1) / (p * (p - 1) * (p - 2)) := by
  by_cases hs : x + y = 0
  · have : x = 0 ∧ y = 0 := by constructor <;> linarith
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by simp [this.1, this.2, not_le.mpr ht.out])]
    simp [this.1, this.2]
  have hs : 0 < x + y := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  have hi := integrableOn_osekowski_gt_two hp hx hy
  rw [← Ioc_union_Ioi_eq_Ioi hs.le, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hs.le))]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ osekowski_high_near ht.1 ht.2),
    setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ))
      (fun t ht ↦ by simp [not_le.mpr ht.out])]
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 3)
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 2)
  have h₂ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
    (by linarith : -1 < p - 1)
  rw [integral_add (f := fun t : ℝ ↦ (y ^ 2 - x ^ 2) * t ^ (p - 3) -
      2 * y * t ^ (p - 2)) (g := fun t : ℝ ↦ t ^ (p - 1))
      ((h₀.1.const_mul _).sub (h₁.1.const_mul _)) h₂.1,
    integral_sub (h₀.1.const_mul _) (h₁.1.const_mul _), integral_const_mul, integral_const_mul,
    ← intervalIntegral.integral_of_le hs.le, ← intervalIntegral.integral_of_le hs.le,
    ← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  have hr : (x + y) ^ (p - 2) * (x + y) = (x + y) ^ (p - 1) := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  have hr' : (x + y) ^ (p - 1) * (x + y) = (x + y) ^ p := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  have e₁ : p - 2 + 1 = p - 1 := by ring
  have e₂ : p - 3 + 1 = p - 2 := by ring
  simp only [sub_add_cancel, e₁, e₂, Real.zero_rpow (by linarith : p ≠ 0),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0),
    sub_zero, integral_zero, add_zero]
  rw [← hr', ← hr]
  field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1),
    ne_of_gt (by linarith : 0 < p - 2)]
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

/-- The absolute kernel integral below two is bounded by the `p`th power of the sum of
the radii. The constant is explicit and independent of the radii. -/
theorem integral_abs_osekowski_lt_two_le {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))|) ≤
      2 * (x + y) ^ p / (p * (p - 1) * (2 - p)) := by
  have hi := integrableOn_osekowski_lt_two hp h₂ hx hy
  have hj := integrableOn_osekowski_lt_two hp h₂ (add_nonneg hx hy) (le_refl 0)
  have hle : (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t))|) ≤
      -(∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
        (if (x + y) + 0 < t then (0 / t) ^ 2 - ((x + y) / t) ^ 2
          else 1 - 2 * ((x + y) / t))) := by
    rw [← integral_neg]
    apply integral_mono_ae hi.abs hj.neg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.neg_apply]
    rw [← mul_neg, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    simpa using osekowski_low_abs_le hx hy ht
  refine hle.trans_eq ?_
  rw [integral_osekowski_lt_two hp h₂ (add_nonneg hx hy) (le_refl 0)]
  simp only [add_zero, mul_zero, zero_sub]
  have hr : (x + y) ^ p = (x + y) ^ (p - 1) * (x + y) := by
    convert Real.rpow_add_one' (add_nonneg hx hy) (by linarith : p - 1 + 1 ≠ 0) using 1
    congr 1; ring
  rw [hr]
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
theorem integral_abs_osekowski_gt_two_le {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)|) ≤
      2 * (2 * (x + y)) ^ p / (p * (p - 1) * (p - 2)) := by
  have hi := integrableOn_osekowski_gt_two hp hx hy
  have hj := integrableOn_osekowski_gt_two hp (le_refl 0) (by positivity : 0 ≤ 2 * (x + y))
  have hle : (∫ t in Ioi (0 : ℝ), |t ^ (p - 1) *
      (if t ≤ x + y then (y / t - 1) ^ 2 - (x / t) ^ 2 else 0)|) ≤
      (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
        (if t ≤ 0 + 2 * (x + y) then (2 * (x + y) / t - 1) ^ 2 - (0 / t) ^ 2 else 0)) := by
    apply integral_mono_ae hi.abs hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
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
  rw [integral_osekowski_gt_two hp (le_refl 0) (by positivity)]
  simp only [zero_add, mul_zero, sub_zero]
  have hr : (2 * (x + y)) ^ p = (2 * (x + y)) ^ (p - 1) * (2 * (x + y)) := by
    convert Real.rpow_add_one' (by positivity : 0 ≤ 2 * (x + y))
      (by linarith : p - 1 + 1 ≠ 0) using 1
    congr 1; ring
  rw [hr]
  ring

/-- A radius-independent `p`th-moment bound for the absolute kernel integral below two. -/
theorem exists_integral_abs_osekowski_lt_two_le {p : ℝ} (hp : 1 < p) (h₂ : p < 2) :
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
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x, hx⟩ : ℝ≥0) (⟨y, hy⟩ : ℝ≥0) hp.le
  refine (integral_abs_osekowski_lt_two_le hp h₂ hx hy).trans ?_
  calc
    2 * (x + y) ^ p / (p * (p - 1) * (2 - p)) ≤
        2 * (2 ^ (p - 1) * (x ^ p + y ^ p)) / (p * (p - 1) * (2 - p)) := by gcongr
    _ = _ := by ring

/-- A radius-independent `p`th-moment bound for the absolute kernel integral above two. -/
theorem exists_integral_abs_osekowski_gt_two_le {p : ℝ} (hp : 2 < p) :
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
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨x, hx⟩ : ℝ≥0) (⟨y, hy⟩ : ℝ≥0)
      (by linarith : 1 ≤ p)
  refine (integral_abs_osekowski_gt_two_le hp hx hy).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hx hy)]
  calc
    2 * (2 ^ p * (x + y) ^ p) / (p * (p - 1) * (p - 2)) ≤
        2 * (2 ^ p * (2 ^ (p - 1) * (x ^ p + y ^ p))) / (p * (p - 1) * (p - 2)) := by gcongr
    _ = _ := by ring

end TauCeti
