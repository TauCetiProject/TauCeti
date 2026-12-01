/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Gaussian interpolation

For positive semidefinite matrices `S` and `T`, the centred Gaussian laws
`N(0, s S + (1 - s) T)`, `s ∈ [0, 1]`, interpolate between `N(0, T)` and `N(0, S)`. For a `C²`
function `f` with bounded second derivative, the expectation `Φ(s) = ∫ f dN(0, s S + (1 - s) T)`
is differentiable on `(0, 1)` with
`Φ'(t) = (1/2) ∑ᵢ ∑ⱼ (S i j - T i j) ∫ ∂ᵢ∂ⱼ f dN(0, t S + (1 - t) T)`.
The covariances may be singular. This interpolation formula is the source of the Gaussian
comparison inequalities of Slepian, Sudakov–Fernique, Gordon and Kahane: when the sum on the right
has a sign for every point, `Φ` is monotone.

## Main results

* `TauCeti.Probability.integral_fderiv_toEuclideanLin_multivariateGaussian`: for `w ~ N(0, B)` and
  matrices `L`, `D`, the integration by parts identity
  `E[f'(L w) (D w)] = ∑ᵢ ∑ⱼ (L B Dᵀ) i j E[∂ᵢ∂ⱼ f (L w)]`, the right side being written as an
  integral against the law `N(0, L B Lᵀ)` of `L w`.
* `TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`: the interpolation
  formula.

## Implementation notes

Both laws are realised on one Gaussian vector `w ~ N(0, B)` indexed by `ι ⊕ ι`, with
`B = Uᵀ S U + Vᵀ T V` for the two block projections `U` and `V`. The interpolating vector is
`√s U w + √(1 - s) V w`, of law `N(0, s S + (1 - s) T)`, so that `Φ` is a single integral against
`N(0, B)`. It is differentiated under the integral sign, and the derivative
`f'(√t U w + √(1 - t) V w) ((2√t)⁻¹ U w - (2√(1 - t))⁻¹ V w)` is integrated by parts coordinate
by coordinate of `w`, using
`TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian`.
The bounded second derivative makes `f'` grow at most linearly and `f` at most quadratically,
which gives every integrability needed, and the domination of the derivative near `t`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Lemma 7.2.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {C : ℝ}

private lemma norm_fderiv_fderiv_le (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hf₂ x

/-- A bounded second derivative makes the first derivative grow at most linearly. -/
private lemma norm_fderiv_le (hf : ContDiff ℝ 2 f) (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C)
    (x : E) : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + C * ‖x‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hd y)
    (fun y _ ↦ norm_fderiv_fderiv_le hf₂ y) (Set.mem_univ 0) (Set.mem_univ x)
  calc ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + ‖fderiv ℝ f x - fderiv ℝ f 0‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := by simpa using h

/-- A bounded second derivative makes the function grow at most quadratically. -/
private lemma norm_le_of_iteratedFDeriv_le (hf : ContDiff ℝ 2 f)
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (x : E) :
    ‖f x‖ ≤ ‖f 0‖ + ‖fderiv ℝ f 0‖ * ‖x‖ + C * ‖x‖ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf₂ 0)
  have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.differentiable (by norm_num)) y) (C := ‖fderiv ℝ f 0‖ + C * ‖x‖)
    (fun y hy ↦ (norm_fderiv_le hf hf₂ y).trans (by gcongr; simpa using hy))
    (x := 0) (y := x) (Metric.mem_closedBall_self (norm_nonneg x)) (by simp)
  simp only [sub_zero] at h
  calc ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := by nlinarith [h]

end Growth

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A continuous function of at most quadratic growth is integrable for a Gaussian law. -/
private lemma integrable_of_norm_le_quadratic {μ : Measure (EuclideanSpace ℝ κ)} [IsGaussian μ]
    {g : EuclideanSpace ℝ κ → ℝ} (hg : Continuous g) (a b c : ℝ)
    (h : ∀ w, ‖g w‖ ≤ a + b * ‖w‖ + c * ‖w‖ ^ 2) : Integrable g μ := by
  have h₁ : Integrable (fun w : EuclideanSpace ℝ κ ↦ ‖w‖) μ := IsGaussian.integrable_id.norm
  have h₂ : Integrable (fun w : EuclideanSpace ℝ κ ↦ ‖w‖ ^ 2) μ := by
    simpa using (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (p := 2) (by norm_num)
  exact Integrable.mono' (((integrable_const a).add (h₁.const_mul b)).add (h₂.const_mul c))
    hg.aestronglyMeasurable (ae_of_all _ h)

variable [DecidableEq κ]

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
  -- The continuous linear map `L` is `M.toEuclideanLin`, so the statement is read up to defeq.
  let L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) := hf'.differentiable (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf'.continuous
  have : Continuous (fderiv ℝ (fderiv ℝ f)) := hf'.continuous_fderiv (by norm_num)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf₂ 0)
  set g : EuclideanSpace ℝ κ → ℝ := fun w ↦ fderiv ℝ f (L w) v
  have hg_diff : Differentiable ℝ g := fun w ↦
    ((hd2 _).comp w L.differentiableAt).clm_apply (differentiableAt_const _)
  have hg_deriv (u w : EuclideanSpace ℝ κ) :
      fderiv ℝ g w u = fderiv ℝ (fderiv ℝ f) (L w) (L u) v := by
    have h : HasFDerivAt (fun w ↦ fderiv ℝ f (L w)) ((fderiv ℝ (fderiv ℝ f) (L w)).comp L) w :=
      (hd2 _).hasFDerivAt.comp w L.hasFDerivAt
    rw [(h.clm_apply (hasFDerivAt_const v w)).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply]
  have hint₁ : Integrable (fun w ↦ (w k - (0 : EuclideanSpace ℝ κ) k) • g w)
      (multivariateGaussian 0 B) := by
    refine integrable_of_norm_le_quadratic (by fun_prop) 0 (‖v‖ * ‖fderiv ℝ f 0‖)
      (‖v‖ * C * ‖L‖) fun w ↦ ?_
    have h₁ : ‖w k‖ ≤ ‖w‖ := PiLp.norm_apply_le w k
    have h₂ : ‖g w‖ ≤ (‖fderiv ℝ f 0‖ + C * (‖L‖ * ‖w‖)) * ‖v‖ :=
      ((fderiv ℝ f (L w)).le_opNorm _).trans (by
        gcongr
        exact (norm_fderiv_le hf hf₂ _).trans (by gcongr; exact L.le_opNorm w))
    rw [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, norm_smul]
    have := mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg w, norm_nonneg v, norm_nonneg L]
  have hint₂ (l : κ) : Integrable (fun w ↦ fderiv ℝ g w (EuclideanSpace.single l 1))
      (multivariateGaussian 0 B) := by
    simp_rw [hg_deriv]
    refine integrable_of_norm_le_quadratic (by fun_prop)
      (C * ‖L (EuclideanSpace.single l 1)‖ * ‖v‖) 0 0 fun w ↦ ?_
    simp only [zero_mul, add_zero]
    refine ((fderiv ℝ (fderiv ℝ f) (L w)).le_opNorm₂ _ _).trans ?_
    gcongr
    exact norm_fderiv_fderiv_le hf₂ _
  have h := integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian 0 hB g hg_diff k
    hint₁ hint₂
  simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, smul_eq_mul, hg_deriv] at h hint₁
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
  have : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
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
    integrable_of_norm_le_quadratic (by fun_prop) (C * ‖u‖ * ‖v‖) 0 0 fun w ↦ by
      simpa using ((fderiv ℝ (fderiv ℝ f) (L.toEuclideanLin w)).le_opNorm₂ u v).trans
        (by gcongr; exact norm_fderiv_fderiv_le hf₂ _)
  have hmap : μ.map (fun w ↦ L.toEuclideanLin w) =
      multivariateGaussian 0 (L * B * L.transpose) := by
    simpa using map_affine_multivariateGaussian 0 hB L 0
  have hpush (u v : EuclideanSpace ℝ ι) :
      ∫ x, iteratedFDeriv ℝ 2 f x ![u, v] ∂multivariateGaussian 0 (L * B * L.transpose) =
        ∫ w, fderiv ℝ (fderiv ℝ f) (L.toEuclideanLin w) u v ∂μ := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hmap, integral_map hL.aemeasurable (by fun_prop)]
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

omit [DecidableEq κ] in
/-- The covariance computation behind the coupling of `N(0, S)` and `N(0, T)`: if the rows of
`U` and of `V` are orthonormal and those of `U` are orthogonal to those of `V`, then
`(a U + b V) (Uᵀ S U + Vᵀ T V) (c U + d V)ᵀ = a c S + b d T`. -/
private lemma smul_add_smul_mul_mul_transpose {U V : Matrix ι κ ℝ} (hUU : U * U.transpose = 1)
    (hUV : U * V.transpose = 0) (hVV : V * V.transpose = 1) (S T : Matrix ι ι ℝ)
    (a b c d : ℝ) :
    (a • U + b • V) * (U.transpose * S * U + V.transpose * T * V) * (c • U + d • V).transpose =
      (a * c) • S + (b * d) • T := by
  have hVU : V * U.transpose = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hUV
  have h₁ : (a • U + b • V) * U.transpose = a • 1 := by simp [Matrix.add_mul, hUU, hVU]
  have h₂ : (a • U + b • V) * V.transpose = b • 1 := by simp [Matrix.add_mul, hUV, hVV]
  have h₃ : U * (c • U + d • V).transpose = c • 1 := by simp [Matrix.mul_add, hUU, hUV]
  have h₄ : V * (c • U + d • V).transpose = d • 1 := by simp [Matrix.mul_add, hVU, hVV]
  calc (a • U + b • V) * (U.transpose * S * U + V.transpose * T * V) * (c • U + d • V).transpose
      = ((a • U + b • V) * U.transpose) * S * (U * (c • U + d • V).transpose) +
          ((a • U + b • V) * V.transpose) * T * (V * (c • U + d • V).transpose) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (a * c) • S + (b * d) • T := by
        rw [h₁, h₂, h₃, h₄]
        simp [smul_smul, mul_comm]

/-- The coefficients of the derivative of `s ↦ √s • x + √(1 - s) • y` stay bounded on
`[t / 2, (1 + t) / 2]`. -/
private lemma max_abs_inv_two_mul_sqrt_le {t s : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs : s ∈ Set.Icc (t / 2) ((1 + t) / 2)) :
    max |(2 * √s)⁻¹| |-(2 * √(1 - s))⁻¹| ≤ (2 * √(t / 2))⁻¹ + (2 * √((1 - t) / 2))⁻¹ := by
  have hs₀ : t / 2 ≤ s := hs.1
  have hs₁ : (1 - t) / 2 ≤ 1 - s := by linarith [hs.2]
  have := Real.sqrt_pos.2 (show 0 < s by linarith)
  have := Real.sqrt_pos.2 (show 0 < 1 - s by linarith)
  refine max_le ?_ ?_
  · rw [abs_of_pos (by positivity)]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
  · rw [abs_neg, abs_of_pos (by positivity)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr

omit [DecidableEq ι] [DecidableEq κ] in
private lemma norm_smul_add_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : E →L[ℝ] EuclideanSpace ℝ ι) (c₁ c₂ : ℝ) (w : E) :
    ‖c₁ • P w + c₂ • Q w‖ ≤ max |c₁| |c₂| * ((‖P‖ + ‖Q‖) * ‖w‖) := by
  calc ‖c₁ • P w + c₂ • Q w‖ ≤ |c₁| * (‖P‖ * ‖w‖) + |c₂| * (‖Q‖ * ‖w‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        · exact P.le_opNorm w
        · exact Q.le_opNorm w
    _ ≤ max |c₁| |c₂| * (‖P‖ * ‖w‖) + max |c₁| |c₂| * (‖Q‖ * ‖w‖) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max |c₁| |c₂| * ((‖P‖ + ‖Q‖) * ‖w‖) := by ring

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Differentiation under the integral sign of `s ↦ E f(√s P w + √(1 - s) Q w)` for a Gaussian `w`:
on `[t / 2, (1 + t) / 2]` the derivative is dominated by a quadratic in `‖w‖`. -/
private lemma hasDerivAt_integral_sqrt_smul_add_sqrt_smul [Finite κ]
    {μ : Measure (EuclideanSpace ℝ κ)} [IsGaussian μ]
    (P Q : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun s ↦ ∫ w, f (√s • P w + √(1 - s) • Q w) ∂μ)
      (∫ w, fderiv ℝ f (√t • P w + √(1 - t) • Q w)
        ((2 * √t)⁻¹ • P w + (-(2 * √(1 - t))⁻¹) • Q w) ∂μ) t := by
  have := Fintype.ofFinite κ
  set N := Set.Icc (t / 2) ((1 + t) / 2)
  have hN : N ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have ht : t ∈ N := ⟨by linarith, by linarith⟩
  set a := ‖P‖ + ‖Q‖
  set K := (2 * √(t / 2))⁻¹ + (2 * √((1 - t) / 2))⁻¹
  set A := ‖fderiv ℝ f 0‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf₂ 0)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  -- On `N`, the path has norm at most `a ‖w‖` and its derivative at most `K a ‖w‖`.
  have hpath (s : ℝ) (hs : s ∈ N) (w : EuclideanSpace ℝ κ) :
      ‖√s • P w + √(1 - s) • Q w‖ ≤ a * ‖w‖ := by
    refine (norm_smul_add_smul_le P Q _ _ w).trans
      (mul_le_of_le_one_left (by positivity) (max_le ?_ ?_)) <;>
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] <;>
      exact (Real.sqrt_le_sqrt (by linarith [hs.1, hs.2])).trans_eq Real.sqrt_one
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s w ↦ fderiv ℝ f (√s • P w + √(1 - s) • Q w)
      ((2 * √s)⁻¹ • P w + (-(2 * √(1 - s))⁻¹) • Q w))
    (bound := fun w ↦ (A + C * (a * ‖w‖)) * (K * (a * ‖w‖))) hN
    (Eventually.of_forall fun s ↦ by fun_prop) ?_ (by fun_prop)
    (ae_of_all _ fun w s hs ↦ ?_) ?_ (ae_of_all _ fun w s hs ↦ ?_)).2
  · refine integrable_of_norm_le_quadratic (by fun_prop) ‖f 0‖ (A * a) (C * a ^ 2) fun w ↦ ?_
    have h := norm_le_of_iteratedFDeriv_le hf hf₂ (√t • P w + √(1 - t) • Q w)
    have hp := hpath t ht w
    calc _ ≤ ‖f 0‖ + A * (a * ‖w‖) + C * (a * ‖w‖) ^ 2 := h.trans (by gcongr)
      _ = _ := by ring
  · refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    gcongr
    · exact (norm_fderiv_le hf hf₂ _).trans (by gcongr; exact hpath s hs w)
    · exact (norm_smul_add_smul_le P Q _ _ w).trans (by
        gcongr
        exact max_abs_inv_two_mul_sqrt_le ht₀ ht₁ hs)
  · refine integrable_of_norm_le_quadratic (by fun_prop) 0 (A * K * a) (C * K * a ^ 2)
      fun w ↦ le_of_eq ?_
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  · have hs₀ : 0 < s := by linarith [hs.1]
    have hs₁ : 0 < 1 - s := by linarith [hs.2]
    have hP := (Real.hasDerivAt_sqrt hs₀.ne').smul_const (P w)
    have hQ := ((Real.hasDerivAt_sqrt hs₁.ne').comp s
      ((hasDerivAt_id s).const_sub 1)).smul_const (Q w)
    have hpath' : HasDerivAt (fun x ↦ √x • P w + √(1 - x) • Q w)
        ((2 * √s)⁻¹ • P w + (-(2 * √(1 - s))⁻¹) • Q w) s := by
      convert hP.add hQ using 2
      all_goals simp [one_div]
    exact (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hpath'

/-- **Gaussian interpolation.** For positive semidefinite `S` and `T` and a `C²` function `f`
with bounded second derivative, the map `s ↦ ∫ f dN(0, s S + (1 - s) T)` has, at every
`t ∈ (0, 1)`, the derivative
`(1/2) ∑ᵢ ∑ⱼ (S i j - T i j) ∫ ∂ᵢ∂ⱼ f dN(0, t S + (1 - t) T)`.
The covariances may be singular (Vershynin, *High-Dimensional Probability*, Lemma 7.2.7). -/
theorem hasDerivAt_integral_multivariateGaussian_interpolate {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T))
      ((1 / 2) * ∑ i, ∑ j, (S i j - T i j) *
        ∫ x, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
          ∂multivariateGaussian 0 (t • S + (1 - t) • T)) t := by
  obtain ⟨C, hC₂⟩ := hf₂
  obtain ⟨ht₀, ht₁⟩ := ht
  -- Couple `N(0, S)` and `N(0, T)` as the two blocks `U w`, `V w` of one Gaussian `w ~ N(0, B)`.
  let U : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 1 0
  let V : Matrix ι (ι ⊕ ι) ℝ := Matrix.fromCols 0 1
  have hUU : U * U.transpose = 1 := by
    simp [U, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hUV : U * V.transpose = 0 := by
    simp [U, V, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hVV : V * V.transpose = 1 := by
    simp [V, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := U.transpose * S * U + V.transpose * T * V
  have hB : B.PosSemidef := by
    have h₁ := hS.conjTranspose_mul_mul_same U
    have h₂ := hT.conjTranspose_mul_mul_same V
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h₁ h₂
    exact h₁.add h₂
  let L (s : ℝ) : Matrix ι (ι ⊕ ι) ℝ := √s • U + √(1 - s) • V
  let D (s : ℝ) : Matrix ι (ι ⊕ ι) ℝ := (2 * √s)⁻¹ • U + (-(2 * √(1 - s))⁻¹) • V
  have hLBL (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
      L s * B * (L s).transpose = s • S + (1 - s) • T := by
    rw [smul_add_smul_mul_mul_transpose hUU hUV hVV, Real.mul_self_sqrt hs₀,
      Real.mul_self_sqrt (by linarith)]
  have hLBD : L t * B * (D t).transpose = (1 / 2 : ℝ) • (S - T) := by
    have h₀ : √t ≠ 0 := (Real.sqrt_pos.2 ht₀).ne'
    have h₁ : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [smul_add_smul_mul_mul_transpose hUU hUV hVV, smul_sub,
      show √t * (2 * √t)⁻¹ = 1 / 2 by field_simp,
      show √(1 - t) * -(2 * √(1 - t))⁻¹ = -(1 / 2) by field_simp, neg_smul, sub_eq_add_neg]
  -- Near `t`, the interpolating law is the image of `N(0, B)` under `L s`.
  have hΦ : (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T)) =ᶠ[𝓝 t]
      fun s ↦ ∫ w, f ((L s).toEuclideanLin w) ∂multivariateGaussian 0 B := by
    filter_upwards [Ioo_mem_nhds ht₀ ht₁] with s hs
    have h := map_affine_multivariateGaussian 0 hB (L s) 0
    simp only [map_zero, add_zero] at h
    rw [← hLBL s hs.1.le hs.2.le, ← h,
      integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
  rw [show (1 / 2) * ∑ i, ∑ j, (S i j - T i j) *
      ∫ x, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        ∂multivariateGaussian 0 (t • S + (1 - t) • T) =
      ∫ w, fderiv ℝ f ((L t).toEuclideanLin w) ((D t).toEuclideanLin w)
        ∂multivariateGaussian 0 B by
    rw [integral_fderiv_toEuclideanLin_multivariateGaussian hB (L t) (D t) hf hC₂, hLBD,
      hLBL t ht₀.le ht₁.le]
    simp [Finset.mul_sum, mul_assoc]]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hΦ
  simpa [L, D] using hasDerivAt_integral_sqrt_smul_add_sqrt_smul
    (μ := multivariateGaussian 0 B) (LinearMap.toContinuousLinearMap U.toEuclideanLin)
    (LinearMap.toContinuousLinearMap V.toEuclideanLin) hf hC₂ ht₀ ht₁

end TauCeti.Probability
