/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Zigzag
public import TauCeti.Analysis.InnerProductSpace.Burkholder.Kernel
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Integral

/-!
# Concavity of the radial Burkholder function

For `1 < p`, the radial Burkholder function is concave on every Hilbert-space line
`(x + t • v, y + t • w)` with `‖w‖ ≤ ‖v‖`. The two Hilbert spaces may differ.
This concavity is the geometric input to sharp differential subordination estimates.

Away from exponent two, the function is a positive multiple of a Mellin integral of
Osękowski's radial kernel. The representations `burkholderU_eq_mul_integral_of_lt_two`
and `burkholderU_eq_mul_integral_of_gt_two` in
`TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Integral` and the integrability lemma
`integrableOn_rpow_mul_osekKernel_div` in
`TauCeti.Analysis.SpecialFunctions.Integrals.Osekowski` supply the scalar input.
At exponent two the function is the difference of squared norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

namespace TauCeti

open Set MeasureTheory
open scoped RealInnerProductSpace

section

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
    simp_rw [smul_comm _ t⁻¹, ← smul_add,
      norm_smul_of_nonneg (inv_nonneg.mpr ht.le), mul_comm t⁻¹, ← div_eq_mul_inv] at hc
    simpa only [smul_eq_mul] using hc
  · intro s _
    exact integrableOn_rpow_mul_osekKernel_div hp hp₂
      (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))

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
    simpa only [smul_eq_mul, ← burkholderU_eq_mul_integral_of_lt_two hp h₂
      (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hc
  · exact concaveOn_burkholderU_two_norm_add_smul x v y w hw
  · have hC : 0 ≤ p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2 := by positivity
    have hc := (concaveOn_integral_osekKernel p hp h₂.ne' x v y w hw).smul hC
    simpa only [smul_eq_mul, ← burkholderU_eq_mul_integral_of_gt_two h₂
      (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hc

end

/-- For `1 < p`, the radial Burkholder function on a real inner product space with a
commuting normed scalar action is zigzag-concave. Thus its affine phase slices satisfy
finite mean-zero Jensen inequalities through `ZigzagConcave.sum_le`, using the given
real action. For a complex inner product space, the real inner product structure can
be supplied by `InnerProductSpace.complexToReal`. -/
theorem zigzagConcave_burkholderU_norm (𝕜 : Type*) [NormedField 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedSpace 𝕜 H]
    [SMulCommClass ℝ 𝕜 H] {p : ℝ} (hp : 1 < p) :
    ZigzagConcave 𝕜 (fun x y : H ↦ burkholderU p ‖x‖ ‖y‖) := by
  rw [zigzagConcave_iff]
  intro x y c hc
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖c • (z₂ - z₁)‖ ≤ ‖z₂ - z₁‖ := by simp [norm_smul, hc]
  have h := (concaveOn_burkholderU_norm_add_smul hp (x + z₁) (z₂ - z₁)
    (y + c • z₁) (c • (z₂ - z₁)) hnorm).2 (mem_univ 0) (mem_univ 1) ha hb hab
  have hline (s : ℝ) : z₁ + s • (z₂ - z₁) = AffineMap.lineMap z₁ z₂ s := by
    rw [AffineMap.lineMap_apply_module', add_comm]
  have hx (s : ℝ) : x + z₁ + s • (z₂ - z₁) = x + AffineMap.lineMap z₁ z₂ s := by
    rw [add_assoc, hline]
  have hy (s : ℝ) : y + c • z₁ + s • c • (z₂ - z₁) =
      y + c • AffineMap.lineMap z₁ z₂ s := by
    rw [smul_comm s c, add_assoc, ← smul_add, hline]
  have ha' : 1 - b = a := by linarith
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hx, hy,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h
  simpa only [AffineMap.lineMap_apply_module, ha', smul_eq_mul] using h

end TauCeti
