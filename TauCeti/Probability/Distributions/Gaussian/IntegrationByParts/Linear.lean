/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Gaussian integration by parts along two linear maps

For a centred Gaussian vector `w ~ N(0, B)`, matrices `L` and `D`, and a `C²` function `f` with
bounded second derivative,
`E[f'(L w) (D w)] = ∑ᵢ ∑ⱼ (L B Dᵀ) i j E[∂ᵢ∂ⱼ f (L w)]`,
the right side being written as an integral against the law `N(0, L B Lᵀ)` of `L w`
(`TauCeti.Probability.integral_fderiv_toEuclideanLin_multivariateGaussian`). The covariance `B`
may be singular. This is the step of the Gaussian interpolation formula that turns the derivative
of an interpolated expectation into second derivatives of `f`.

## Implementation notes

The vector `D w` is expanded in the coordinates of `w`, and each coordinate `w k` is integrated by
parts against `w ↦ f'(L w) (D eₖ)` with
`TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian`. The
bounded second derivative makes `f'` grow at most linearly, which gives every integrability
needed.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- Integration by parts in the coordinate `w k` of `w ~ N(0, B)`, against the test function
`w ↦ f'(M w) v`. -/
private lemma integral_mul_fderiv_toEuclideanLin {B : Matrix κ κ ℝ} (hB : B.PosSemidef)
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (k : κ) :
    Integrable (fun w ↦ w k * fderiv ℝ f (M.toEuclideanLin w) v) (multivariateGaussian 0 B) ∧
      ∫ w, w k * fderiv ℝ f (M.toEuclideanLin w) v ∂multivariateGaussian 0 B =
        ∑ l, B k l * ∫ w, fderiv ℝ (fderiv ℝ f) (M.toEuclideanLin w)
          (M.toEuclideanLin (EuclideanSpace.single l 1)) v ∂multivariateGaussian 0 B := by
  let L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf₂ 0)
  set g : EuclideanSpace ℝ κ → ℝ := fun w ↦ fderiv ℝ f (L w) v
  have hg_deriv (w : EuclideanSpace ℝ κ) :
      HasFDerivAt g ((fderiv ℝ (fderiv ℝ f) (L w)).flip v ∘L L) w :=
    (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl v).comp w L.hasFDerivAt
  have hg_fderiv (u w : EuclideanSpace ℝ κ) :
      fderiv ℝ g w u = fderiv ℝ (fderiv ℝ f) (L w) (L u) v := by
    rw [(hg_deriv w).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hint₁ : Integrable (fun w ↦ (w k - (0 : EuclideanSpace ℝ κ) k) • g w)
      (multivariateGaussian 0 B) := by
    have : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    refine IsGaussian.integrable_of_norm_le_quadratic (by fun_prop) 0
      (‖v‖ * ‖fderiv ℝ f 0‖) (‖v‖ * C * ‖L‖) fun w ↦ ?_
    have h₁ : ‖w k‖ ≤ ‖w‖ := PiLp.norm_apply_le w k
    have h₂ : ‖g w‖ ≤ (‖fderiv ℝ f 0‖ + C * (‖L‖ * ‖w‖)) * ‖v‖ :=
      ((fderiv ℝ f (L w)).le_opNorm _).trans (by
        gcongr
        exact (hf.norm_fderiv_le_of_norm_iteratedFDeriv_two_le hf₂ _).trans
          (by gcongr; exact L.le_opNorm w))
    rw [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, norm_smul]
    have := mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg w, norm_nonneg v, norm_nonneg L]
  have hint₂ (l : κ) : Integrable (fun w ↦ fderiv ℝ g w (EuclideanSpace.single l 1))
      (multivariateGaussian 0 B) := by
    simp_rw [hg_fderiv]
    refine IsGaussian.integrable_of_norm_le_quadratic
      ((hf.continuous_fderiv_fderiv_apply le_rfl _ v).comp L.continuous).aestronglyMeasurable
      (C * ‖L (EuclideanSpace.single l 1)‖ * ‖v‖) 0 0 fun w ↦ ?_
    simp only [zero_mul, add_zero]
    refine ((fderiv ℝ (fderiv ℝ f) (L w)).le_opNorm₂ _ _).trans ?_
    gcongr
    exact (norm_fderiv_fderiv f _).trans_le (hf₂ _)
  have h := integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian 0 hB g
    (fun w ↦ (hg_deriv w).differentiableAt) k hint₁ hint₂
  simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, smul_eq_mul, hg_fderiv] at h hint₁
  simp only [g, L, LinearMap.coe_toContinuousLinearMap'] at h hint₁
  exact ⟨hint₁, h⟩

/-- A continuous bilinear form evaluated on a column of `L` and a column of `D`, expanded in
coordinates. -/
private lemma bilinear_toEuclideanLin_single (L D : Matrix ι κ ℝ)
    (Q : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) (k l : κ) :
    Q (L.toEuclideanLin (EuclideanSpace.single l 1))
        (D.toEuclideanLin (EuclideanSpace.single k 1)) =
      ∑ i, ∑ j, L i l * D j k * Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hcol (M : Matrix ι κ ℝ) (l : κ) :
      M.toEuclideanLin (EuclideanSpace.single l 1) = ∑ i, M i l • EuclideanSpace.single i 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr
      (M.toEuclideanLin (EuclideanSpace.single l 1))]
    simp
  rw [hcol L l, hcol D k]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reordering of the sums produced by expanding both arguments of a bilinear form in
coordinates. -/
private lemma sum_sum_mul_sum_sum_mul_eq {B : Matrix κ κ ℝ} (hB : ∀ k l, B l k = B k l)
    (L D : Matrix ι κ ℝ) (I : ι → ι → ℝ) :
    ∑ k, ∑ l, B k l * ∑ i, ∑ j, L i l * D j k * I i j =
      ∑ i, ∑ j, (L * B * D.transpose) i j * I i j := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hB]
  ring

/-- **Gaussian integration by parts along two linear maps.** For `w ~ N(0, B)`, matrices `L` and
`D`, and a `C²` function `f` with bounded second derivative,
`E[f'(L w) (D w)] = ∑ᵢ ∑ⱼ (L B Dᵀ) i j E[∂ᵢ∂ⱼ f (L w)]`, where `L w ~ N(0, L B Lᵀ)`.
The covariance `B` may be singular. -/
theorem integral_fderiv_toEuclideanLin_multivariateGaussian {B : Matrix κ κ ℝ}
    (hB : B.PosSemidef) (L D : Matrix ι κ ℝ) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) :
    ∫ w, fderiv ℝ f (L.toEuclideanLin w) (D.toEuclideanLin w) ∂multivariateGaussian 0 B =
      ∑ i, ∑ j, (L * B * D.transpose) i j *
        ∫ x, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
          ∂multivariateGaussian 0 (L * B * L.transpose) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) B
  have hL : Continuous fun w ↦ L.toEuclideanLin w := LinearMap.continuous_of_finiteDimensional _
  have hibp (k : κ) := integral_mul_fderiv_toEuclideanLin hB L
    (D.toEuclideanLin (EuclideanSpace.single k 1)) hf hf₂ k
  -- Expand `D w` in the coordinates of `w`.
  have hexp (w : EuclideanSpace ℝ κ) :
      fderiv ℝ f (L.toEuclideanLin w) (D.toEuclideanLin w) = ∑ k, w k *
        fderiv ℝ f (L.toEuclideanLin w) (D.toEuclideanLin (EuclideanSpace.single k 1)) := by
    have hw : D.toEuclideanLin w = ∑ k, w k • D.toEuclideanLin (EuclideanSpace.single k 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun κ ℝ).sum_repr w]
      simp
    rw [hw, map_sum]
    simp
  have hintQ (u v : EuclideanSpace ℝ ι) :
      Integrable (fun w ↦ fderiv ℝ (fderiv ℝ f) (L.toEuclideanLin w) u v) μ :=
    IsGaussian.integrable_of_norm_le_quadratic
      ((hf.continuous_fderiv_fderiv_apply le_rfl u v).comp hL).aestronglyMeasurable
      (C * ‖u‖ * ‖v‖) 0 0 fun w ↦ by
        simpa using ((fderiv ℝ (fderiv ℝ f) (L.toEuclideanLin w)).le_opNorm₂ u v).trans
          (by gcongr; exact (norm_fderiv_fderiv f _).trans_le (hf₂ _))
  have hmap : μ.map (fun w ↦ L.toEuclideanLin w) =
      multivariateGaussian 0 (L * B * L.transpose) := by
    simpa using map_affine_multivariateGaussian 0 hB L 0
  have hpush (u v : EuclideanSpace ℝ ι) :
      ∫ x, iteratedFDeriv ℝ 2 f x ![u, v] ∂multivariateGaussian 0 (L * B * L.transpose) =
        ∫ w, fderiv ℝ (fderiv ℝ f) (L.toEuclideanLin w) u v ∂μ := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hmap, integral_map hL.aemeasurable
      (hf.continuous_fderiv_fderiv_apply le_rfl u v).aestronglyMeasurable]
  have hBs (k l : κ) : B l k = B k l := by simpa using hB.isHermitian.apply k l
  calc ∫ w, fderiv ℝ f (L.toEuclideanLin w) (D.toEuclideanLin w) ∂μ
      = ∑ k, ∑ l, B k l * ∑ i, ∑ j, L i l * D j k *
          ∫ w, fderiv ℝ (fderiv ℝ f) (L.toEuclideanLin w) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) ∂μ := by
        simp_rw [hexp]
        rw [integral_finsetSum _ fun k _ ↦ (hibp k).1]
        refine Finset.sum_congr rfl fun k _ ↦ (hibp k).2.trans ?_
        refine Finset.sum_congr rfl fun l _ ↦ congrArg (B k l * ·) ?_
        simp_rw [bilinear_toEuclideanLin_single L D]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hintQ _ _).const_mul _]
        simp_rw [integral_finsetSum _ fun _ _ ↦ (hintQ _ _).const_mul _, integral_const_mul]
    _ = _ := by
        simp_rw [hpush]
        exact sum_sum_mul_sum_sum_mul_eq hBs L D _

end TauCeti.Probability
