/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.InnerProductSpace.Burkholder.Kernel
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Majorization
import TauCeti.Analysis.SpecialFunctions.Integrals.Osekowski
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Affine supports for the Hilbert-space Burkholder function

Integrating Osękowski's supporting vectors gives an affine upper support for the radial
Burkholder function along every differentially subordinate increment. The two variables
may belong to different real Hilbert spaces. The support includes zero radii; at exponent
two it is the usual support for the difference of squared norms.

The affine estimate can be integrated conditionally against a mean-zero increment. Unlike
concavity on individual lines, it uses a single pair of supporting vectors for all subordinate
directions at a given base point. The construction uses `osekKernel_add_le` and the
scalar evaluations `integral_osekowski_lt_two` and `integral_osekowski_gt_two`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- The extra inverse scaling accounts for rescaling the increment as well as the base point.
private def osekWeightedSlope (p t : ℝ) (x : H) (y : K) : H × K :=
  t ^ (p - 2) • osekSlope p (t⁻¹ • x) (t⁻¹ • y)

@[simp]
private theorem osekWeightedSlope_zero_zero (p t : ℝ) :
    osekWeightedSlope p t (0 : H) (0 : K) = 0 := by
  simp [osekWeightedSlope, osekSlope_def]

private theorem osekWeightedSlope_low {p t : ℝ} (hp : p < 2) (ht : 0 < t)
    (x : H) (y : K) :
    osekWeightedSlope p t x y =
      if ‖x‖ + ‖y‖ < t then t ^ (p - 3) • ((-2 : ℝ) • x, (2 : ℝ) • y)
      else t ^ (p - 2) • ((-2 / ‖x‖ : ℝ) • x, (0 : K)) := by
  have hnorm (z : H) : ‖t⁻¹ • z‖ = t⁻¹ * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hnorm' : ‖t⁻¹ • y‖ = t⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have he : t⁻¹ * ‖x‖ + t⁻¹ * ‖y‖ < 1 ↔ ‖x‖ + ‖y‖ < t := by
    rw [← mul_add, inv_mul_lt_iff₀ ht, mul_one]
  have hpow : t ^ (p - 2) * t⁻¹ = t ^ (p - 3) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht.ne']; congr 1; ring
  simp only [osekWeightedSlope, osekSlope_def, ite_eq_left hp, hnorm, hnorm', he]
  split_ifs
  · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_smul, ← hpow] <;>
      congr 1 <;> ring
  · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, smul_smul]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    congr 1
    field_simp

private theorem osekWeightedSlope_high {p t : ℝ} (hp : 2 ≤ p) (ht : 0 < t)
    (x : H) (y : K) :
    osekWeightedSlope p t x y =
      if t < ‖x‖ + ‖y‖ then
        t ^ (p - 3) • ((-2 : ℝ) • x, (2 : ℝ) • y) -
          t ^ (p - 2) • ((0 : H), (2 / ‖y‖ : ℝ) • y)
      else 0 := by
  have hn : ‖t⁻¹ • x‖ + ‖t⁻¹ • y‖ ≤ 1 ↔ ‖x‖ + ‖y‖ ≤ t := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    rw [← mul_add, inv_mul_le_iff₀ ht, mul_one]
  have hpow : t ^ (p - 2) * t⁻¹ = t ^ (p - 3) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht.ne']; congr 1; ring
  simp only [osekWeightedSlope, osekSlope_def, ite_eq_right (not_lt.mpr hp), hn]
  by_cases h : ‖x‖ + ‖y‖ ≤ t
  · simp [h, not_lt.mpr h]
  · simp only [ite_eq_right h, ite_eq_left (lt_of_not_ge h), Prod.smul_mk,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht, abs_inv, smul_smul, Prod.mk_sub_mk,
      smul_zero]
    apply Prod.ext
    · simp only [sub_zero, ← hpow]; congr 1; ring
    · rw [← sub_smul, ← hpow]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      field_simp
      simp

-- Split at the sum of the radii: low exponents have an integrable tail, high exponents
-- have compact support. At the origin the vector integrand vanishes identically.
private theorem integrableOn_osekWeightedSlope {p : ℝ} (hp : 1 < p) (h₂ : p ≠ 2)
    (x : H) (y : K) : IntegrableOn (fun t ↦ osekWeightedSlope p t x y) (Ioi 0) := by
  by_cases hs : ‖x‖ + ‖y‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    simp [hx, hy]
  have hs : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  rcases lt_or_gt_of_ne h₂ with hlow | hhigh
  · have hnear : IntegrableOn (fun t ↦ osekWeightedSlope p t x y) (Ioc 0 (‖x‖ + ‖y‖)) :=
      IntegrableOn.congr_fun ((intervalIntegral.intervalIntegrable_rpow' (a := 0)
        (b := ‖x‖ + ‖y‖) (by linarith : -1 < p - 2)).1.smul_const
        ((-2 / ‖x‖ : ℝ) • x, (0 : K)))
        (fun t ht ↦ by rw [osekWeightedSlope_low hlow ht.1, ite_eq_right (not_lt.mpr ht.2)])
        measurableSet_Ioc
    have hfar : IntegrableOn (fun t ↦ osekWeightedSlope p t x y) (Ioi (‖x‖ + ‖y‖)) :=
      IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hs).smul_const
        ((-2 : ℝ) • x, (2 : ℝ) • y))
        (fun t ht ↦ by rw [osekWeightedSlope_low hlow (hs.trans ht), ite_eq_left ht.out])
        measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hs.le]
    exact hnear.union hfar
  · have hnear : IntegrableOn (fun t : ℝ ↦ t ^ (p - 3) • ((-2 : ℝ) • x, (2 : ℝ) • y) -
        t ^ (p - 2) • ((0 : H), (2 / ‖y‖ : ℝ) • y)) (Ioc 0 (‖x‖ + ‖y‖)) :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0)
        (b := ‖x‖ + ‖y‖) (by linarith : -1 < p - 3)).1.smul_const
        ((-2 : ℝ) • x, (2 : ℝ) • y)).sub
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0)
        (b := ‖x‖ + ‖y‖) (by linarith : -1 < p - 2)).1.smul_const
        ((0 : H), (2 / ‖y‖ : ℝ) • y)))
    have hnear' : IntegrableOn (fun t ↦ osekWeightedSlope p t x y) (Ioo 0 (‖x‖ + ‖y‖)) :=
      IntegrableOn.congr_fun (hnear.mono_set Ioo_subset_Ioc_self)
        (fun t ht ↦ by rw [osekWeightedSlope_high hhigh.le ht.1, ite_eq_left ht.2])
        measurableSet_Ioo
    apply hnear'.of_forall_sdiff_eq_zero measurableSet_Ioi
    intro t ht
    rw [osekWeightedSlope_high hhigh.le ht.1, ite_eq_right]
    exact fun h ↦ ht.2 ⟨ht.1, h⟩

-- Normalization of the scalar Mellin identities; the quadratic value is handled separately.
private def burkholderMellinFactor (p : ℝ) : ℝ :=
  if p < 2 then p ^ (3 - p) * (2 - p) / 2
  else p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2

/-- The supporting vectors for the radial Burkholder function, obtained by integrating the
rescaled kernel supports. At exponent two they are the quadratic supporting vectors. -/
def burkholderSlope (p : ℝ) (x : H) (y : K) : H × K :=
  if p = 2 then ((-2 : ℝ) • x, (2 : ℝ) • y)
  else burkholderMellinFactor p • ∫ t in Ioi (0 : ℝ), osekWeightedSlope p t x y

/-- The integral formula for the affine supporting vectors, with the appropriate
normalization on each side of exponent two. -/
theorem burkholderSlope_def (p : ℝ) (x : H) (y : K) :
    burkholderSlope p x y = if p = 2 then ((-2 : ℝ) • x, (2 : ℝ) • y)
      else (if p < 2 then p ^ (3 - p) * (2 - p) / 2
        else p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2) •
          ∫ t in Ioi (0 : ℝ), t ^ (p - 2) • osekSlope p (t⁻¹ • x) (t⁻¹ • y) := (rfl)

@[simp]
theorem burkholderSlope_two (x : H) (y : K) :
    burkholderSlope 2 x y = ((-2 : ℝ) • x, (2 : ℝ) • y) := by simp [burkholderSlope]

@[simp]
theorem burkholderSlope_zero_zero (p : ℝ) :
    burkholderSlope p (0 : H) (0 : K) = 0 := by simp [burkholderSlope]

/-- Below exponent two, the supporting vectors have an explicit radial formula.
The inverse radius is interpreted as zero at the origin. -/
theorem burkholderSlope_of_lt_two [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 1 < p) (h₂ : p < 2) (x : H) (y : K) :
    burkholderSlope p x y = (p ^ (3 - p) * (2 - p) / 2) •
      (((‖x‖ + ‖y‖) ^ (p - 1) / (p - 1)) • ((-2 / ‖x‖ : ℝ) • x, (0 : K)) +
        (-(‖x‖ + ‖y‖) ^ (p - 2) / (p - 2)) • ((-2 : ℝ) • x, (2 : ℝ) • y)) := by
  by_cases hs : ‖x‖ + ‖y‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    ext <;> simp [hx, hy]
  have hs : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  rw [burkholderSlope, ite_eq_right h₂.ne, burkholderMellinFactor, ite_eq_left h₂]
  congr 1
  have hi := integrableOn_osekWeightedSlope hp h₂.ne x y
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs.le)),
    intervalIntegral.integral_of_le hs.le]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by
    rw [osekWeightedSlope_low h₂ ht.1, ite_eq_right (not_lt.mpr ht.2)]),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
      rw [osekWeightedSlope_low h₂ (hs.trans ht), ite_eq_left ht.out])]
  rw [integral_smul_const, integral_smul_const, ← intervalIntegral.integral_of_le hs.le,
    integral_rpow (Or.inl (by linarith : -1 < p - 2)),
    integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hs]
  simp [show p - 2 + 1 = p - 1 by ring, show p - 3 + 1 = p - 2 by ring,
    Real.zero_rpow (by linarith : p - 1 ≠ 0)]

/-- Above exponent two, the supporting vectors have an explicit radial formula.
Division by the second radius is interpreted as zero when that radius vanishes. -/
theorem burkholderSlope_of_two_lt [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 2 < p) (x : H) (y : K) :
    burkholderSlope p x y = (p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2) •
      (((‖x‖ + ‖y‖) ^ (p - 2) / (p - 2)) • ((-2 : ℝ) • x, (2 : ℝ) • y) -
        ((‖x‖ + ‖y‖) ^ (p - 1) / (p - 1)) • ((0 : H), (2 / ‖y‖ : ℝ) • y)) := by
  by_cases hs : ‖x‖ + ‖y‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    ext <;> simp [hx, hy]
  have hs : 0 < ‖x‖ + ‖y‖ := lt_of_le_of_ne (by positivity) (Ne.symm hs)
  rw [burkholderSlope, ite_eq_right hp.ne', burkholderMellinFactor, ite_eq_right (not_lt.mpr hp.le)]
  congr 1
  have hi := integrableOn_osekWeightedSlope (by linarith) hp.ne' x y
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs.le)),
    intervalIntegral.integral_of_le hs.le]
  have hfar : (∫ t in Ioi (‖x‖ + ‖y‖), osekWeightedSlope p t x y) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [osekWeightedSlope_high hp.le (hs.trans ht), ite_eq_right (not_lt.mpr ht.out.le)]
    rfl
  rw [hfar, add_zero, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
    rw [osekWeightedSlope_high hp.le ht.1, ite_eq_left ht.2])]
  have h₀ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ‖x‖ + ‖y‖)
    (by linarith : -1 < p - 3)).1.mono_set Ioo_subset_Ioc_self
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ‖x‖ + ‖y‖)
    (by linarith : -1 < p - 2)).1.mono_set Ioo_subset_Ioc_self
  rw [integral_sub (h₀.smul_const _) (h₁.smul_const _), integral_smul_const,
    integral_smul_const, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.le, ← intervalIntegral.integral_of_le hs.le,
    integral_rpow (Or.inl (by linarith : -1 < p - 3)),
    integral_rpow (Or.inl (by linarith : -1 < p - 2))]
  simp [show p - 3 + 1 = p - 2 by ring, show p - 2 + 1 = p - 1 by ring,
    Real.zero_rpow (by linarith : p - 2 ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]

private theorem integral_kernel_support [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 1 < p) (h₂ : p ≠ 2) (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖)
    (hbase : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) *
      osekKernel p (‖x‖ / t) (‖y‖ / t)) (Ioi 0))
    (hnext : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) *
      osekKernel p (‖x + v‖ / t) (‖y + w‖ / t)) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (‖x + v‖ / t) (‖y + w‖ / t)) ≤
      (∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (‖x‖ / t) (‖y‖ / t)) +
        ⟪(∫ t in Ioi (0 : ℝ), osekWeightedSlope p t x y).1, v⟫ +
        ⟪(∫ t in Ioi (0 : ℝ), osekWeightedSlope p t x y).2, w⟫ := by
  let L : H × K →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ H K) +
      (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ H K)
  have hS := integrableOn_osekWeightedSlope hp h₂ x y
  have hbound : (∫ t in Ioi (0 : ℝ), t ^ (p - 1) *
      osekKernel p (‖x + v‖ / t) (‖y + w‖ / t)) ≤
      ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (‖x‖ / t) (‖y‖ / t) +
        L (osekWeightedSlope p t x y) := by
    apply setIntegral_mono_on hnext (hbase.add (L.integrable_comp hS)) measurableSet_Ioi
    intro t ht
    have hw' : ‖t⁻¹ • w‖ ≤ ‖t⁻¹ • v‖ := by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left hw (norm_nonneg (t⁻¹))
    have h := mul_le_mul_of_nonneg_left
      (osekKernel_add_le p (t⁻¹ • x) (t⁻¹ • v) (t⁻¹ • y) (t⁻¹ • w) hw')
      (Real.rpow_nonneg ht.le (p - 1))
    have he : t ^ (p - 1) * t⁻¹ = t ^ (p - 2) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht.ne']; congr 1; ring
    have hn (z : H) : ‖t⁻¹ • z‖ = ‖z‖ / t := by
      simp [norm_smul, abs_of_pos ht.out, inv_mul_eq_div]
    have hn' (z : K) : ‖t⁻¹ • z‖ = ‖z‖ / t := by
      simp [norm_smul, abs_of_pos ht.out, inv_mul_eq_div]
    simpa only [← smul_add, hn, hn', real_inner_smul_right, mul_add,
      osekWeightedSlope, L, Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_comm,
      ← mul_assoc, he, add_assoc] using h
  rw [integral_add hbase (L.integrable_comp hS), L.integral_comp_comm hS] at hbound
  simpa only [L, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    real_inner_comm, add_assoc] using hbound

private theorem burkholderU_support_low [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 1 < p) (h₂ : p < 2) (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    burkholderU p ‖x + v‖ ‖y + w‖ ≤ burkholderU p ‖x‖ ‖y‖ +
      ⟪(burkholderSlope p x y).1, v⟫ + ⟪(burkholderSlope p x y).2, w⟫ := by
  have hF (a b : ℝ) (hs : 0 ≤ a + b) :
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (a / t) (b / t)) (Ioi 0) ∧
      burkholderU p a b = burkholderMellinFactor p *
        ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (a / t) (b / t) := by
    have he : EqOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (a / t) (b / t))
        (fun t ↦ t ^ (p - 1) * (if a + b < t then
          (b / t) ^ 2 - (a / t) ^ 2 else 1 - 2 * (a / t))) (Ioi 0) := by
      intro t ht
      simp only [osekKernel_def, ite_eq_left h₂, ← add_div, div_lt_one ht.out]
    refine ⟨IntegrableOn.congr_fun (integrableOn_osekowski_lt_two hp h₂ hs)
      (fun t ht ↦ (he ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_osekowski_lt_two hp h₂ hs,
      burkholderU_of_le_two hp h₂.le, burkholderMellinFactor, ite_eq_left h₂]
    have hp₀ : 0 < p := by linarith
    have he : 3 - p = (2 - p) + 1 := by ring
    rw [he, Real.rpow_add_one hp₀.ne']
    field_simp
  have hC : 0 ≤ burkholderMellinFactor p := by
    simp only [burkholderMellinFactor, ite_eq_left h₂]
    positivity
  have h := mul_le_mul_of_nonneg_left (integral_kernel_support hp h₂.ne x v y w hw
    (hF ‖x‖ ‖y‖ (by positivity)).1 (hF ‖x + v‖ ‖y + w‖ (by positivity)).1) hC
  rw [mul_add, mul_add, ← (hF ‖x + v‖ ‖y + w‖ (by positivity)).2,
    ← (hF ‖x‖ ‖y‖ (by positivity)).2] at h
  simpa only [burkholderSlope, ite_eq_right h₂.ne, Prod.smul_fst, Prod.smul_snd,
    real_inner_smul_left] using h

private theorem burkholderU_support_high [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 2 < p) (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    burkholderU p ‖x + v‖ ‖y + w‖ ≤ burkholderU p ‖x‖ ‖y‖ +
      ⟪(burkholderSlope p x y).1, v⟫ + ⟪(burkholderSlope p x y).2, w⟫ := by
  have hF (a b : ℝ) (hs : 0 ≤ a + b) :
      IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (a / t) (b / t)) (Ioi 0) ∧
      burkholderU p a b = burkholderMellinFactor p *
        ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (a / t) (b / t) := by
    have he : (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (a / t) (b / t)) =ᵐ[volume.restrict (Ioi 0)]
        (fun t ↦ t ^ (p - 1) * (if t ≤ a + b then
          (b / t - 1) ^ 2 - (a / t) ^ 2 else 0)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (volume.ae_ne (a + b))] with t ht hne
      simp only [osekKernel_def, ite_eq_right (not_lt.mpr hp.le), ← add_div, div_le_one ht.out]
      by_cases h : t ≤ a + b
      · rw [ite_eq_left h, ite_eq_right (by grind)]
      · rw [ite_eq_right h, ite_eq_left (by grind)]
    refine ⟨(integrableOn_osekowski_gt_two hp).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_osekowski_gt_two hp hs,
      burkholderU_of_two_le hp.le, burkholderPhi_def, burkholderMellinFactor,
      ite_eq_right (not_lt.mpr hp.le)]
    have hp₀ : 0 < p := by linarith
    have hp₁ : 0 < p - 1 := by linarith
    have hepow : p ^ (3 - p) = p / p ^ (p - 2) := by
      have he : 3 - p = 1 - (p - 2) := by ring
      rw [he, Real.rpow_sub hp₀, Real.rpow_one]
    have hepow' : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
      rw [← Real.rpow_add_one hp₁.ne', sub_add_cancel]
    rw [hepow, hepow']
    field_simp [hp₀.ne', hp₁.ne', (by linarith : p - 2 ≠ 0), Real.rpow_ne_zero hp₀.le hp₀.ne']
    ring
  have hC : 0 ≤ burkholderMellinFactor p := by
    simp only [burkholderMellinFactor, ite_eq_right (not_lt.mpr hp.le)]
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  have h := mul_le_mul_of_nonneg_left (integral_kernel_support (by linarith) hp.ne' x v y w hw
    (hF ‖x‖ ‖y‖ (by positivity)).1 (hF ‖x + v‖ ‖y + w‖ (by positivity)).1) hC
  rw [mul_add, mul_add, ← (hF ‖x + v‖ ‖y + w‖ (by positivity)).2,
    ← (hF ‖x‖ ‖y‖ (by positivity)).2] at h
  simpa only [burkholderSlope, ite_eq_right hp.ne', Prod.smul_fst, Prod.smul_snd,
    real_inner_smul_left] using h

/-- The radial Burkholder function admits a supporting affine upper bound for every
subordinate increment, with one support working simultaneously for all such increments.
The two variables may take values in different real Hilbert spaces. -/
theorem burkholderU_add_le [CompleteSpace H] [CompleteSpace K]
    {p : ℝ} (hp : 1 < p) (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    burkholderU p ‖x + v‖ ‖y + w‖ ≤ burkholderU p ‖x‖ ‖y‖ +
      ⟪(burkholderSlope p x y).1, v⟫ + ⟪(burkholderSlope p x y).2, w⟫ := by
  rcases lt_trichotomy p 2 with hlow | rfl | hhigh
  · exact burkholderU_support_low hp hlow x v y w hw
  · simp only [burkholderU_two, burkholderSlope_two, real_inner_smul_left]
    have := norm_add_sq_real x v
    have := norm_add_sq_real y w
    have := (sq_le_sq₀ (norm_nonneg w) (norm_nonneg v)).2 hw
    nlinarith
  · exact burkholderU_support_high hhigh x v y w hw

end TauCeti
