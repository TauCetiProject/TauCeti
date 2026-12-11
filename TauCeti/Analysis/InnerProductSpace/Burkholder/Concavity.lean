/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.Analysis.InnerProductSpace.Burkholder.Kernel
public import TauCeti.Analysis.SpecialFunctions.Integrals.Osekowski
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Majorization

/-!
# Concavity of the radial Burkholder function

For `1 < p`, the radial Burkholder function is concave on every Hilbert-space line
`(x + t • v, y + t • w)` with `‖w‖ ≤ ‖v‖`. The two Hilbert spaces may differ.
This concavity is the geometric input to sharp differential subordination estimates.

Away from exponent two, the function is a positive multiple of a Mellin integral of
Osękowski's radial kernel. The integral representations below include their exact
normalizing factors and absolute integrability. At exponent two the function is the
difference of squared norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

namespace TauCeti

open Set MeasureTheory
open scoped RealInnerProductSpace

private theorem osekKernel_div_of_lt_two {p x y t : ℝ} (hp : p < 2) (ht : 0 < t) :
    osekKernel p (x / t) (y / t) =
      if x + y < t then (y / t) ^ 2 - (x / t) ^ 2 else 1 - 2 * (x / t) := by
  simp only [osekKernel_def, ite_eq_left hp, ← add_div, div_lt_one ht]

private theorem osekKernel_div_of_two_le {p x y t : ℝ} (hp : 2 ≤ p) (ht : 0 < t) :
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

/-- The Mellin integral of the radial kernel is absolutely convergent when the sum of
the radii is nonnegative, at every interior exponent except two. -/
theorem integrableOn_rpow_mul_osekKernel_div {p x y : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2)
    (hxy : 0 ≤ x + y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * osekKernel p (x / t) (y / t)) (Ioi 0) := by
  rcases lt_or_gt_of_ne hp₂ with h₂ | h₂
  · exact (integrableOn_osekowski_lt_two hp h₂ hxy).congr_fun
      (fun t ht ↦ by rw [osekKernel_div_of_lt_two h₂ ht]) measurableSet_Ioi
  · exact (integrableOn_osekowski_gt_two h₂).congr_fun
      (fun t ht ↦ by rw [osekKernel_div_of_two_le h₂.le ht]) measurableSet_Ioi

/-- Below exponent two the radial Burkholder function is a positive multiple of the
Mellin integral of the lower kernel. -/
theorem burkholderU_eq_integral_of_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hxy : 0 ≤ x + y) :
    burkholderU p x y = p ^ (3 - p) * (2 - p) / 2 *
      ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (x / t) (y / t) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ congrArg (t ^ (p - 1) * ·) (osekKernel_div_of_lt_two h₂ ht)),
    integral_osekowski_lt_two hp h₂ hxy, burkholderU_of_le_two hp h₂.le]
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hp₂ : 0 < 2 - p := by linarith
  have hshift : 3 - p = (2 - p) + 1 := by ring
  rw [hshift, Real.rpow_add_one hp₀.ne']
  field_simp [hp₀.ne', hp₁.ne', hp₂.ne']

/-- Above exponent two the radial Burkholder function is a positive multiple of the
Mellin integral of the upper kernel. -/
theorem burkholderU_eq_integral_of_gt_two {p x y : ℝ} (hp : 2 < p) (hxy : 0 ≤ x + y) :
    burkholderU p x y = p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2 *
      ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (x / t) (y / t) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ congrArg (t ^ (p - 1) * ·) (osekKernel_div_of_two_le hp.le ht)),
    integral_osekowski_gt_two hp hxy, burkholderU_of_two_le hp.le, burkholderPhi_def]
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hp₂ : 0 < p - 2 := by linarith
  have hpow : p ^ (3 - p) = p / p ^ (p - 2) := by
    have hshift : 3 - p = 1 - (p - 2) := by ring
    rw [hshift, Real.rpow_sub hp₀, Real.rpow_one]
  have hpow' : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
    rw [← Real.rpow_add_one hp₁.ne', sub_add_cancel]
  rw [hpow, hpow']
  field_simp [hp₀.ne', hp₁.ne', hp₂.ne',
    Real.rpow_ne_zero hp₀.le hp₀.ne']
  ring

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem concaveOn_integral_osekKernel (p : ℝ) (hp : 1 < p) (hp₂ : p ≠ 2)
    (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    ConcaveOn ℝ univ (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ),
      t ^ (p - 1) * osekKernel p (‖x + s • v‖ / t) (‖y + s • w‖ / t)) := by
  apply integral_concaveOn_of_integrand_ae convex_univ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm : ‖t⁻¹ • w‖ ≤ ‖t⁻¹ • v‖ := by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left hw (norm_nonneg t⁻¹)
    have hc := (concaveOn_osekKernel_norm_add_smul p (t⁻¹ • x) (t⁻¹ • v)
      (t⁻¹ • y) (t⁻¹ • w) hnorm).smul (Real.rpow_nonneg ht.le (p - 1))
    have hx (s : ℝ) : ‖t⁻¹ • x + s • t⁻¹ • v‖ = ‖x + s • v‖ / t := by
      rw [smul_comm s t⁻¹, ← smul_add, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le), div_eq_mul_inv, mul_comm]
    have hy (s : ℝ) : ‖t⁻¹ • y + s • t⁻¹ • w‖ = ‖y + s • w‖ / t := by
      rw [smul_comm s t⁻¹, ← smul_add, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le), div_eq_mul_inv, mul_comm]
    simpa only [hx, hy, smul_eq_mul] using hc
  · intro s _
    exact integrableOn_rpow_mul_osekKernel_div hp hp₂ (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem concaveOn_burkholderU_two_norm_add_smul (x v : H) (y w : K)
    (hw : ‖w‖ ≤ ‖v‖) :
    ConcaveOn ℝ univ (fun t : ℝ ↦ burkholderU 2 ‖x + t • v‖ ‖y + t • w‖) := by
  have hform (t : ℝ) : burkholderU 2 ‖x + t • v‖ ‖y + t • w‖ =
      ‖y‖ ^ 2 - ‖x‖ ^ 2 + 2 * t * (⟪y, w⟫ - ⟪x, v⟫) +
        t ^ 2 * (‖w‖ ^ 2 - ‖v‖ ^ 2) := by
    simp only [burkholderU_two, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hcoeff : ‖w‖ ^ 2 - ‖v‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hw)
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  simp only [hform, smul_eq_mul]
  have hsq := (Even.convexOn_pow (𝕜 := ℝ) even_two).2
    (mem_univ s) (mem_univ t) ha hb hab
  simp only [smul_eq_mul] at hsq
  have hconst := congrArg (· * (‖y‖ ^ 2 - ‖x‖ ^ 2)) hab
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsq) hcoeff]

/-- **Hilbert-space Burkholder concavity.** At every `1 < p`, the radial function is
concave along any line whose second direction is subordinate to its first. Neither
completeness nor finite dimension is required, and the two spaces may differ. -/
theorem concaveOn_burkholderU_norm_add_smul {p : ℝ} (hp : 1 < p)
    (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    ConcaveOn ℝ univ (fun t : ℝ ↦ burkholderU p ‖x + t • v‖ ‖y + t • w‖) := by
  rcases lt_trichotomy p 2 with h₂ | rfl | h₂
  · have hC : 0 ≤ p ^ (3 - p) * (2 - p) / 2 := by positivity
    have hc := (concaveOn_integral_osekKernel p hp h₂.ne x v y w hw).smul hC
    simpa only [smul_eq_mul, ← burkholderU_eq_integral_of_lt_two hp h₂
      (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hc
  · exact concaveOn_burkholderU_two_norm_add_smul x v y w hw
  · have hC : 0 ≤ p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2 := by positivity
    have hc := (concaveOn_integral_osekKernel p hp h₂.ne' x v y w hw).smul hC
    simpa only [smul_eq_mul, ← burkholderU_eq_integral_of_gt_two h₂
      (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hc

/-- The radial Burkholder function on a real or complex inner product space is
zigzag-concave. Thus its affine phase slices satisfy finite mean-zero Jensen inequalities
through `ZigzagConcave.sum_le`. The real inner product uses the underlying real space. -/
theorem zigzagConcave_burkholderU_norm (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 H]
    [IsScalarTower ℝ 𝕜 H] {p : ℝ} (hp : 1 < p) :
    ZigzagConcave 𝕜 (fun x y : H ↦ burkholderU p ‖x‖ ‖y‖) := by
  rw [zigzagConcave_iff]
  intro x y c hc
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖c • (z₂ - z₁)‖ ≤ ‖z₂ - z₁‖ := by simp [norm_smul, hc]
  have h := (concaveOn_burkholderU_norm_add_smul hp (x + z₁) (z₂ - z₁)
    (y + c • z₁) (c • (z₂ - z₁)) hnorm).2 (mem_univ 0) (mem_univ 1) ha hb hab
  have hm : z₁ + b • (z₂ - z₁) = a • z₁ + b • z₂ := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    module
  have hx : x + z₁ + b • (z₂ - z₁) = x + (a • z₁ + b • z₂) := by
    rw [add_assoc, hm]
  have hy : y + c • z₁ + b • c • (z₂ - z₁) = y + c • (a • z₁ + b • z₂) := by
    rw [smul_comm b c, add_assoc, ← smul_add, hm]
  have hx₁ : x + z₁ + (z₂ - z₁) = x + z₂ := by abel
  have hy₁ : y + c • z₁ + c • (z₂ - z₁) = y + c • z₂ := by
    rw [smul_sub]
    abel
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, one_smul,
    add_zero, hx, hy, hx₁, hy₁] using h

end TauCeti
