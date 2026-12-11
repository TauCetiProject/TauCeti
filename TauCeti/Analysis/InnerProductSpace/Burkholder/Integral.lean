/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Kernel
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Majorization
import TauCeti.Analysis.MeanInequalities.Pow
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral representation of the radial Burkholder function

Integrating Osękowski's rescaled kernels against `t ^ (p - 1)` recovers the radial
Burkholder function, with different positive normalization factors below and above
exponent two. For `1 < p` and `p ≠ 2`, the integrands are absolutely integrable
for nonnegative radii, with an absolute integral bounded by `Cₚ (x ^ p + y ^ p)`.
These identities allow the supporting inequalities for the kernels to be passed to
the Burkholder function by integration.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

namespace TauCeti

open Set MeasureTheory

private theorem kernel_near {p x y t : ℝ} (ht : 0 < t) (hs : t ≤ x + y) :
    t ^ (p - 1) * osekKernel p (x / t) (y / t) =
      if p < 2 then t ^ (p - 1) - 2 * x * t ^ (p - 2)
      else (y ^ 2 - x ^ 2) * t ^ (p - 3) - 2 * y * t ^ (p - 2) + t ^ (p - 1) := by
  have hsum : ¬ x / t + y / t < 1 := by rw [← add_div, div_lt_one ht]; linarith
  have h₁ : t ^ (p - 2) = t ^ (p - 1) / t := by
    convert Real.rpow_sub_one ht.ne' (p - 1) using 1
    congr 1
    ring
  have h₂ : t ^ (p - 3) = t ^ (p - 1) / t ^ 2 := by
    convert Real.rpow_sub_natCast ht.ne' (p - 1) 2 using 1
    congr 1
    ring
  rw [osekKernel_def]
  split_ifs with hp h
  · rw [h₁]; ring
  · have he : x + y = t := by rw [← add_div, div_le_one ht] at h; linarith
    rw [h₁, h₂]
    rw [← he]
    field_simp [ne_of_gt (by linarith : 0 < x + y)]
    ring
  · rw [h₁, h₂]; ring

private theorem kernel_far {p x y t : ℝ} (ht : 0 < t) (hs : x + y < t) :
    t ^ (p - 1) * osekKernel p (x / t) (y / t) =
      if p < 2 then (y ^ 2 - x ^ 2) * t ^ (p - 3) else 0 := by
  have hsum : x / t + y / t < 1 := by rwa [← add_div, div_lt_one ht]
  have h₂ : t ^ (p - 3) = t ^ (p - 1) / t ^ 2 := by
    convert Real.rpow_sub_natCast ht.ne' (p - 1) 2 using 1
    congr 1
    ring
  rw [osekKernel_def]
  split_ifs with hp h
  · rw [h₂]; ring
  · simp
  · exact (h hsum.le).elim

private theorem integrable_kernel_near {p x y : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2) (hs : 0 < x + y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (x / t) (y / t))
      (Ioc 0 (x + y)) := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y) (by linarith : -1 < p - 1))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y) (by linarith : -1 < p - 2))
  by_cases h : p < 2
  · exact IntegrableOn.congr_fun (h₁.sub (h₂.const_mul (2 * x)))
      (fun t ht ↦ ((kernel_near ht.1 ht.2).trans (ite_eq_left h)).symm) measurableSet_Ioc
  · have hpgt : 2 < p := lt_of_le_of_ne (le_of_not_gt h) hp₂.symm
    have h₃ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y)
        (by linarith : -1 < p - 3))
    exact IntegrableOn.congr_fun
      (((h₃.const_mul (y ^ 2 - x ^ 2)).sub (h₂.const_mul (2 * y))).add h₁)
      (fun t ht ↦ ((kernel_near ht.1 ht.2).trans (ite_eq_right h)).symm) measurableSet_Ioc

private theorem integrable_kernel_far {p x y : ℝ} (hs : 0 < x + y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (x / t) (y / t))
      (Ioi (x + y)) := by
  by_cases h : p < 2
  · exact IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hs).const_mul (y ^ 2 - x ^ 2))
      (fun t ht ↦ ((kernel_far (hs.trans ht) ht).trans (ite_eq_left h)).symm) measurableSet_Ioi
  · exact (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi (x + y))).congr_fun
      (fun t ht ↦ ((kernel_far (hs.trans ht) ht).trans (ite_eq_right h)).symm) measurableSet_Ioi

/-- The weighted rescaled kernel is absolutely integrable for nonnegative radii and
`1 < p`, except at the transition exponent two. -/
theorem integrableOn_rpow_mul_osekKernel {p x y : ℝ} (hp : 1 < p) (h₂ : p ≠ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (x / t) (y / t)) (Ioi 0) := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    simp
  · rw [← Ioc_union_Ioi_eq_Ioi hs.le]
    exact (integrable_kernel_near hp h₂ hs).union (integrable_kernel_far hs)

private theorem integral_kernel_low {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hs : 0 < x + y) :
    (∫ t : ℝ in Ioi 0, t ^ (p - 1) * osekKernel p (x / t) (y / t)) =
      2 / (p * (2 - p)) * (y - x / (p - 1)) * (x + y) ^ (p - 1) := by
  have hi (a : ℝ) (ha : -1 < a) :
      (∫ t : ℝ in Ioc 0 (x + y), t ^ a) = (x + y) ^ (a + 1) / (a + 1) := by
    rw [← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl ha),
      Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y) (by linarith : -1 < p - 1))
  have h₂' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x + y) (by linarith : -1 < p - 2))
  rw [← Ioc_union_Ioi_eq_Ioi hs.le, setIntegral_union (by grind)
    measurableSet_Ioi (integrable_kernel_near hp h₂.ne hs) (integrable_kernel_far hs),
    setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦
      (kernel_near ht.1 ht.2).trans (ite_eq_left h₂)),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦
      (kernel_far (hs.trans ht) ht).trans (ite_eq_left h₂)),
    integral_sub h₁ (h₂'.const_mul (2 * x)), integral_const_mul, integral_const_mul,
    hi (p - 1) (by linarith), hi (p - 2) (by linarith),
    integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hs]
  have he₁ : p - 1 + 1 = p := by ring
  have he₂ : p - 2 + 1 = p - 1 := by ring
  have he₃ : p - 3 + 1 = p - 2 := by ring
  rw [he₁, he₂, he₃]
  have he₄ : (x + y) ^ (p - 2) = (x + y) ^ (p - 1) / (x + y) := by
    convert Real.rpow_sub_one hs.ne' (p - 1) using 1
    congr 1
    ring
  rw [he₄]
  have he : (x + y) ^ p = (x + y) ^ (p - 1) * (x + y) := by
    simpa using Real.rpow_add_one hs.ne' (p - 1)
  rw [he]
  field_simp [hs.ne', ne_of_gt (by linarith : 0 < p),
    ne_of_gt (by linarith : 0 < p - 1), ne_of_lt (by linarith : p - 2 < 0),
    ne_of_gt (by linarith : 0 < 2 - p)]
  ring

private theorem integral_kernel_high {p x y : ℝ} (hp : 2 < p) (hs : 0 < x + y) :
    (∫ t : ℝ in Ioi 0, t ^ (p - 1) * osekKernel p (x / t) (y / t)) =
      2 / (p * (p - 1) * (p - 2)) * (y - (p - 1) * x) * (x + y) ^ (p - 1) := by
  have hi (a : ℝ) (ha : -1 < a) :
      (∫ t : ℝ in Ioc 0 (x + y), t ^ a) = (x + y) ^ (a + 1) / (a + 1) := by
    rw [← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl ha),
      Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
  have hint (a : ℝ) (ha : -1 < a) : IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioc 0 (x + y)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
      (intervalIntegral.intervalIntegrable_rpow' ha)
  have h₁ := hint (p - 1) (by linarith)
  have h₂ := hint (p - 2) (by linarith)
  have h₃ := hint (p - 3) (by linarith)
  rw [← Ioc_union_Ioi_eq_Ioi hs.le, setIntegral_union (by grind)
    measurableSet_Ioi (integrable_kernel_near (by linarith) hp.ne' hs) (integrable_kernel_far hs),
    setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦
      (kernel_near ht.1 ht.2).trans (ite_eq_right (not_lt.mpr hp.le))),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦
      (kernel_far (hs.trans ht) ht).trans (ite_eq_right (not_lt.mpr hp.le))),
    integral_zero, add_zero,
    integral_add (f := fun t : ℝ ↦
      (y ^ 2 - x ^ 2) * t ^ (p - 3) - 2 * y * t ^ (p - 2))
      ((h₃.const_mul (y ^ 2 - x ^ 2)).sub (h₂.const_mul (2 * y))) h₁,
    integral_sub (f := fun t : ℝ ↦ (y ^ 2 - x ^ 2) * t ^ (p - 3))
      (h₃.const_mul (y ^ 2 - x ^ 2)) (h₂.const_mul (2 * y)),
    integral_const_mul, integral_const_mul,
    hi (p - 3) (by linarith), hi (p - 2) (by linarith), hi (p - 1) (by linarith)]
  have he₁ : p - 1 + 1 = p := by ring
  have he₂ : p - 2 + 1 = p - 1 := by ring
  have he₃ : p - 3 + 1 = p - 2 := by ring
  rw [he₁, he₂, he₃]
  have he₄ : (x + y) ^ (p - 2) = (x + y) ^ (p - 1) / (x + y) := by
    convert Real.rpow_sub_one hs.ne' (p - 1) using 1
    congr 1
    ring
  rw [he₄]
  have he : (x + y) ^ p = (x + y) ^ (p - 1) * (x + y) := by
    simpa using Real.rpow_add_one hs.ne' (p - 1)
  rw [he]
  field_simp [hs.ne', ne_of_gt (by linarith : 0 < p),
    ne_of_gt (by linarith : 0 < p - 1), ne_of_gt (by linarith : 0 < p - 2)]
  ring

/-- Below exponent two, integrating the rescaled kernel gives the radial Burkholder
function with normalization `p ^ (3 - p) * (2 - p) / 2`. -/
theorem burkholderU_eq_integral_of_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    burkholderU p x y = p ^ (3 - p) * (2 - p) / 2 *
      ∫ t : ℝ in Ioi 0, t ^ (p - 1) * osekKernel p (x / t) (y / t) := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    simp
  · rw [integral_kernel_low hp h₂ hs, burkholderU_of_le_two hp h₂.le]
    have he : p ^ (3 - p) = p ^ (2 - p) * p := by
      convert Real.rpow_add_one (ne_of_gt (by linarith : 0 < p)) (2 - p) using 1
      congr 1
      ring
    rw [he, div_eq_mul_inv x]
    field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < 2 - p)]

/-- Above exponent two, integrating the rescaled kernel gives the radial Burkholder
function with normalization `p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2`. -/
theorem burkholderU_eq_integral_of_two_lt {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    burkholderU p x y = p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2 *
      ∫ t : ℝ in Ioi 0, t ^ (p - 1) * osekKernel p (x / t) (y / t) := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    simp
  · rw [integral_kernel_high hp hs, burkholderU_of_two_le hp.le, burkholderPhi_def]
    have he : p ^ (3 - p) = p / p ^ (p - 2) := by
      calc
        _ = p ^ (1 - (p - 2)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_sub (by linarith : 0 < p), Real.rpow_one]
    have hf : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
      simpa using Real.rpow_add_one (ne_of_gt (by linarith : 0 < p - 1)) (p - 1)
    rw [he, hf]
    field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1),
      ne_of_gt (by linarith : 0 < p - 2)]
    ring

/-- The absolute integral is controlled by the negative integral on the first coordinate
axis, at the sum of the two radii. -/
theorem integral_abs_rpow_mul_osekKernel_le {p x y : ℝ} (hp : 1 < p) (h₂ : p ≠ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t : ℝ in Ioi 0, |t ^ (p - 1) * osekKernel p (x / t) (y / t)|) ≤
      -(∫ t : ℝ in Ioi 0, t ^ (p - 1) * osekKernel p ((x + y) / t) 0) := by
  have hxy := integrableOn_rpow_mul_osekKernel hp h₂ hx hy
  have hs := integrableOn_rpow_mul_osekKernel hp h₂ (add_nonneg hx hy) (le_refl 0)
  simp only [zero_div] at hs
  rw [← integral_neg]
  refine integral_mono_ae hxy.abs hs.neg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  have h := mul_le_mul_of_nonneg_left
    (abs_osekKernel_le_neg_osekKernel_add p (div_nonneg hx ht.le) (div_nonneg hy ht.le))
    (Real.rpow_nonneg ht.le (p - 1))
  simpa only [← add_div, mul_neg] using h

/-- Below exponent two, an explicit absolute-integral bound in terms of the sum of radii. -/
theorem integral_abs_rpow_mul_osekKernel_le_of_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t : ℝ in Ioi 0, |t ^ (p - 1) * osekKernel p (x / t) (y / t)|) ≤
      2 / (p * (p - 1) * (2 - p)) * (x + y) ^ p := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · refine (integral_abs_rpow_mul_osekKernel_le hp h₂.ne hx hy).trans_eq ?_
    have h := integral_kernel_low (x := x + y) (y := 0) hp h₂ (by simpa using hs)
    simp only [add_zero, zero_div] at h
    rw [h]
    have he : (x + y) ^ p = (x + y) ^ (p - 1) * (x + y) := by
      simpa using Real.rpow_add_one hs.ne' (p - 1)
    rw [he]
    field_simp
    ring

/-- Above exponent two, an explicit absolute-integral bound in terms of the sum of radii. -/
theorem integral_abs_rpow_mul_osekKernel_le_of_two_lt {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t : ℝ in Ioi 0, |t ^ (p - 1) * osekKernel p (x / t) (y / t)|) ≤
      2 / (p * (p - 2)) * (x + y) ^ p := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · refine (integral_abs_rpow_mul_osekKernel_le (by linarith) hp.ne' hx hy).trans_eq ?_
    have h := integral_kernel_high (x := x + y) (y := 0) hp (by simpa using hs)
    simp only [add_zero, zero_div] at h
    rw [h]
    have he : (x + y) ^ p = (x + y) ^ (p - 1) * (x + y) := by
      simpa using Real.rpow_add_one hs.ne' (p - 1)
    rw [he]
    field_simp [ne_of_gt (by linarith : 0 < p - 1)]
    ring

/-- For each exponent away from two, the absolute integral of the rescaled kernel
is bounded by a constant times `x ^ p + y ^ p`, uniformly in nonnegative radii.
This estimate permits Fubini when the radii themselves are `Lᵖ` functions. -/
theorem exists_integral_abs_rpow_mul_osekKernel_le (p : ℝ) (hp : 1 < p) (h₂ : p ≠ 2) :
    ∃ C > 0, ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
      (∫ t : ℝ in Ioi 0, |t ^ (p - 1) * osekKernel p (x / t) (y / t)|) ≤
        C * (x ^ p + y ^ p) := by
  suffices ∃ K > 0, ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
      (∫ t : ℝ in Ioi 0, |t ^ (p - 1) * osekKernel p (x / t) (y / t)|) ≤
        K * (x + y) ^ p by
    obtain ⟨K, hK, h⟩ := this
    refine ⟨K * 2 ^ (p - 1), mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
    intro x y hx hy
    calc
      _ ≤ K * (x + y) ^ p := h x y hx hy
      _ ≤ K * (2 ^ (p - 1) * (x ^ p + y ^ p)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_add_le_mul_rpow_add_rpow hx hy hp.le) hK.le
      _ = _ := by ring
  rcases lt_or_gt_of_ne h₂ with h | h
  · refine ⟨2 / (p * (p - 1) * (2 - p)), ?_, ?_⟩
    · exact div_pos (by norm_num)
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    · exact fun x y hx hy ↦ integral_abs_rpow_mul_osekKernel_le_of_lt_two hp h hx hy
  · refine ⟨2 / (p * (p - 2)), ?_, ?_⟩
    · exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
    · exact fun x y hx hy ↦ integral_abs_rpow_mul_osekKernel_le_of_two_lt h hx hy

end TauCeti
