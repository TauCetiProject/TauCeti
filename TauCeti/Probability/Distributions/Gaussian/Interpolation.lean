/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Integral.SqrtInterpolation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear

/-!
# Gaussian interpolation

For positive semidefinite matrices `S` and `T`, the centred Gaussian laws
`N(0, s S + (1 - s) T)`, `s ∈ [0, 1]`, interpolate between `N(0, T)` and `N(0, S)`. For a `C²`
function `f` with bounded second derivative, the expectation `Φ(s) = ∫ f dN(0, s S + (1 - s) T)`
is differentiable on `(0, 1)` with
`Φ'(t) = (1/2) ∑ᵢ ∑ⱼ (S i j - T i j) ∫ ∂ᵢ∂ⱼ f dN(0, t S + (1 - t) T)`.
The covariances may be singular. This interpolation formula is the source of the Gaussian
comparison inequalities of Slepian, Sudakov–Fernique, Gordon and Kahane: when the sum on the right
has a sign for every point, `Φ` is monotone on `[0, 1]`, which compares the expectations of `f`
under `N(0, T)` and `N(0, S)`. When instead that sum is bounded in absolute value by `M` at every
point, `Φ` is `M / 2`-Lipschitz on `[0, 1]`, so the two expectations differ by at most `M / 2`;
this quantitative form holds for any common mean `m` in place of `0`.
The quantitative form applies when the sum is small through cancellation rather than of one sign,
as for a function of complex Gaussian entries whose pseudo-variances `E g²` change along the
interpolation.

## Main results

* `TauCeti.Probability.map_toEuclideanLin_multivariateGaussian_fromBlocks`: for `s ∈ [0, 1]`,
  `N(0, s S + (1 - s) T)` is the image of the block-diagonal Gaussian `N(0, diag(S, T))` under
  `w ↦ √s w₁ + √(1 - s) w₂`.
* `TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`: the interpolation
  formula.
* `TauCeti.Probability.continuousOn_integral_multivariateGaussian_interpolate`: `Φ` is continuous
  on `[0, 1]` for continuous `f` of at most quadratic growth.
* `TauCeti.Probability.monotoneOn_integral_multivariateGaussian_interpolate`: if
  `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f ≥ 0` everywhere, then `Φ` is monotone on `[0, 1]`.
* `TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`: the comparison
  principle `∫ f dN(0, T) ≤ ∫ f dN(0, S)` under the same hypothesis.
* `TauCeti.Probability.lipschitzOnWith_integral_multivariateGaussian_interpolate`: if
  `|∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f| ≤ M` everywhere, then `s ↦ ∫ f dN(m, s S + (1 - s) T)` is
  `M / 2`-Lipschitz on `[0, 1]`, for any common mean `m`.
* `TauCeti.Probability.abs_integral_sub_integral_multivariateGaussian_le`: under the same
  hypothesis, `|∫ f dN(m, S) - ∫ f dN(m, T)| ≤ M / 2`.

## Implementation notes

Both laws are realised on one Gaussian vector `w ~ N(0, B)` indexed by `ι ⊕ ι`, with the
block-diagonal covariance `B = diag(S, T) = Uᵀ S U + Vᵀ T V` for the two block projections `U` and
`V`. The interpolating vector is `√s U w + √(1 - s) V w`, of law `N(0, s S + (1 - s) T)`, so that
`Φ` is a single integral against `N(0, B)`. It is differentiated under the integral sign, and the
derivative `f'(√t U w + √(1 - t) V w) ((2√t)⁻¹ U w - (2√(1 - t))⁻¹ V w)` is integrated by parts
with `TauCeti.Probability.integral_fderiv_toEuclideanLin_multivariateGaussian`.
The differentiation and the continuity of `Φ` on the closed interval are those of
`TauCeti.hasDerivAt_integral_sqrt_smul_add_sqrt_smul` and
`TauCeti.continuousOn_integral_sqrt_smul_add_sqrt_smul`, which hold for square-integrable `U w` and
`V w` of any law; the quadratic growth of `f` is
`ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`. The comparison principle follows from the mean
value theorem. For the quantitative form, Mathlib's Lipschitz form of the mean value theorem on
`(0, 1)` (`Convex.lipschitzOnWith_of_nnNorm_deriv_le`) extends to `[0, 1]` by this continuity
(`LipschitzOnWith.closure`), and a common mean `m` is removed by translating `f` by `m`
(`TauCeti.Probability.integral_multivariateGaussian_eq_integral_add`).

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Lemmas 7.2.7
  and 7.2.8.
* J.-P. Kahane, *Une inégalité du type de Slepian et Gordon sur les processus gaussiens*, Israel
  J. Math. 55 (1986), 109–110.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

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

omit [Fintype ι] [DecidableEq ι] in
/-- `Matrix.toEuclideanLin` of a linear combination of two matrices, applied to a vector. -/
private lemma toEuclideanLin_smul_add_smul_apply (a b : ℝ) (U V : Matrix ι κ ℝ)
    (w : EuclideanSpace ℝ κ) :
    (a • U + b • V).toEuclideanLin w = a • U.toEuclideanLin w + b • V.toEuclideanLin w := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]

/-- The block-diagonal matrix `diag(S, T)` is `Uᵀ S U + Vᵀ T V` for the two block projections
`U = [1 0]` and `V = [0 1]`. -/
private lemma fromBlocks_eq_transpose_mul_mul_add (S T : Matrix ι ι ℝ) :
    Matrix.fromBlocks S 0 0 T =
      (Matrix.fromCols (1 : Matrix ι ι ℝ) 0).transpose * S * Matrix.fromCols 1 0 +
        (Matrix.fromCols (0 : Matrix ι ι ℝ) 1).transpose * T * Matrix.fromCols 0 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.transpose_fromCols, Matrix.fromRows_mul]

/-- The covariance computation for the block-diagonal covariance `diag(S, T)` and the two block
projections `U = [1 0]` and `V = [0 1]`: `(a U + b V) diag(S, T) (c U + d V)ᵀ = a c S + b d T`. -/
private lemma smul_add_smul_mul_fromBlocks_mul_transpose (S T : Matrix ι ι ℝ) (a b c d : ℝ) :
    (a • Matrix.fromCols (1 : Matrix ι ι ℝ) 0 + b • Matrix.fromCols (0 : Matrix ι ι ℝ) 1) *
        Matrix.fromBlocks S 0 0 T *
        (c • Matrix.fromCols (1 : Matrix ι ι ℝ) 0 +
          d • Matrix.fromCols (0 : Matrix ι ι ℝ) 1).transpose =
      (a * c) • S + (b * d) • T := by
  rw [fromBlocks_eq_transpose_mul_mul_add]
  exact smul_add_smul_mul_mul_transpose
    (by simp [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows])
    (by simp [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows])
    (by simp [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]) S T a b c d

/-- **Coupling of `N(0, S)` and `N(0, T)`.** For `s ∈ [0, 1]`, the law `N(0, s S + (1 - s) T)` is
the image of the block-diagonal Gaussian `N(0, diag(S, T))` on `EuclideanSpace ℝ (ι ⊕ ι)` under
`w ↦ √s w₁ + √(1 - s) w₂`, where `w₁` and `w₂` are the two blocks of `w`. -/
theorem map_toEuclideanLin_multivariateGaussian_fromBlocks {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (multivariateGaussian 0 (Matrix.fromBlocks S 0 0 T)).map
        (√s • Matrix.fromCols (1 : Matrix ι ι ℝ) 0 +
          √(1 - s) • Matrix.fromCols (0 : Matrix ι ι ℝ) 1).toEuclideanLin =
      multivariateGaussian 0 (s • S + (1 - s) • T) := by
  have h := map_affine_multivariateGaussian 0 (hS.fromBlocks_zero_zero hT)
    (√s • Matrix.fromCols (1 : Matrix ι ι ℝ) 0 + √(1 - s) • Matrix.fromCols (0 : Matrix ι ι ℝ) 1) 0
  simp only [map_zero, add_zero] at h
  rw [h, smul_add_smul_mul_fromBlocks_mul_transpose, Real.mul_self_sqrt hs.1,
    Real.mul_self_sqrt (by linarith [hs.2])]

omit [DecidableEq ι] in
/-- The image of a Gaussian vector under a matrix is square-integrable. -/
private lemma memLp_two_toEuclideanLin (μ : Measure (EuclideanSpace ℝ κ)) [IsGaussian μ]
    (U : Matrix ι κ ℝ) : MemLp (fun w ↦ U.toEuclideanLin w) 2 μ :=
  (LinearMap.toContinuousLinearMap U.toEuclideanLin).comp_memLp' IsGaussian.memLp_two_id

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
  let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks S 0 0 T
  let L (s : ℝ) : Matrix ι (ι ⊕ ι) ℝ := √s • U + √(1 - s) • V
  let D (s : ℝ) : Matrix ι (ι ⊕ ι) ℝ := (2 * √s)⁻¹ • U + (-(2 * √(1 - s))⁻¹) • V
  have hLBL : L t * B * (L t).transpose = t • S + (1 - t) • T := by
    rw [smul_add_smul_mul_fromBlocks_mul_transpose, Real.mul_self_sqrt ht₀.le,
      Real.mul_self_sqrt (by linarith)]
  have hLBD : L t * B * (D t).transpose = (1 / 2 : ℝ) • (S - T) := by
    have h₀ : √t ≠ 0 := (Real.sqrt_pos.2 ht₀).ne'
    have h₁ : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [smul_add_smul_mul_fromBlocks_mul_transpose, smul_sub,
      show √t * (2 * √t)⁻¹ = 1 / 2 by field_simp,
      show √(1 - t) * -(2 * √(1 - t))⁻¹ = -(1 / 2) by field_simp, neg_smul, sub_eq_add_neg]
  -- Near `t`, the interpolating law is the image of `N(0, B)` under `L s`.
  have hΦ : (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T)) =ᶠ[𝓝 t]
      fun s ↦ ∫ w, f ((L s).toEuclideanLin w) ∂multivariateGaussian 0 B := by
    filter_upwards [Ioo_mem_nhds ht₀ ht₁] with s hs
    rw [← map_toEuclideanLin_multivariateGaussian_fromBlocks hS hT ⟨hs.1.le, hs.2.le⟩,
      integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
  rw [show (1 / 2) * ∑ i, ∑ j, (S i j - T i j) *
      ∫ x, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        ∂multivariateGaussian 0 (t • S + (1 - t) • T) =
      ∫ w, fderiv ℝ f ((L t).toEuclideanLin w) ((D t).toEuclideanLin w)
        ∂multivariateGaussian 0 B by
    rw [integral_fderiv_toEuclideanLin_multivariateGaussian
      (hS.fromBlocks_zero_zero hT) (L t) (D t) hf hC₂, hLBD, hLBL]
    simp [Finset.mul_sum, mul_assoc]]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hΦ
  simpa only [L, D, toEuclideanLin_smul_add_smul_apply] using
    hasDerivAt_integral_sqrt_smul_add_sqrt_smul hf ⟨C, hC₂⟩ (memLp_two_toEuclideanLin _ U)
      (memLp_two_toEuclideanLin _ V) ⟨ht₀, ht₁⟩

/-- The interpolated expectation `s ↦ ∫ f dN(0, s S + (1 - s) T)` is continuous on `[0, 1]` for
every continuous `f` of at most quadratic growth. -/
theorem continuousOn_integral_multivariateGaussian_interpolate {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    {a b c : ℝ} (hfq : ∀ x, ‖f x‖ ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) :
    ContinuousOn (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T))
      (Set.Icc 0 1) := by
  refine (continuousOn_integral_sqrt_smul_add_sqrt_smul
    (μ := multivariateGaussian 0 (Matrix.fromBlocks S 0 0 T)) hf hfq
    (memLp_two_toEuclideanLin _ (Matrix.fromCols 1 0))
    (memLp_two_toEuclideanLin _ (Matrix.fromCols 0 1))).congr fun s hs ↦ ?_
  -- The interpolating law is the image of `N(0, diag(S, T))` under `√s [1 0] + √(1 - s) [0 1]`.
  dsimp only
  rw [← map_toEuclideanLin_multivariateGaussian_fromBlocks hS hT hs,
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [toEuclideanLin_smul_add_smul_apply]

/-- The interpolation formula with the derivative written as the integral of the pointwise sum
`∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f`, the form used by the comparison principles. -/
private lemma hasDerivAt_integral_multivariateGaussian_interpolate_integral_sum
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T))
      ((1 / 2) * ∫ x, ∑ i, ∑ j, (S i j - T i j) *
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
          ∂multivariateGaussian 0 (t • S + (1 - t) • T)) t := by
  have := hf.continuous_iteratedFDeriv (m := 2) le_rfl
  -- Each term is continuous and bounded, so integrable against the Gaussian law.
  have hint (i j : ι) : Integrable (fun x ↦ (S i j - T i j) *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
      (multivariateGaussian 0 (t • S + (1 - t) • T)) := by
    refine (Integrable.of_bound (by fun_prop) C (ae_of_all _ fun x ↦ ?_)).const_mul _
    refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
    simpa [Fin.prod_univ_two] using hf₂ x
  convert hasDerivAt_integral_multivariateGaussian_interpolate hS hT hf ⟨C, hf₂⟩ ht using 2
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_const_mul]

/-- **Monotonicity of Gaussian interpolation.** For positive semidefinite `S` and `T` and a `C²`
function `f` with bounded second derivative, if `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f(x) ≥ 0` for every
`x`, then `s ↦ ∫ f dN(0, s S + (1 - s) T)` is monotone on `[0, 1]`. -/
theorem monotoneOn_integral_multivariateGaussian_interpolate {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C)
    (hsum : ∀ x, 0 ≤ ∑ i, ∑ j, (S i j - T i j) *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) :
    MonotoneOn (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T))
      (Set.Icc 0 1) := by
  obtain ⟨C, hC⟩ := hf₂
  have hd (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :=
    hasDerivAt_integral_multivariateGaussian_interpolate_integral_sum hS hT hf hC
      (by rwa [interior_Icc] at ht)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuousOn_integral_multivariateGaussian_interpolate hS hT hf.continuous
      (hf.norm_le_of_norm_iteratedFDeriv_two_le hC))
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hd t ht).deriv]
  exact mul_nonneg (by norm_num) (integral_nonneg hsum)

/-- **Gaussian comparison principle.** For positive semidefinite `S` and `T` and a `C²` function
`f` with bounded second derivative, if `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f(x) ≥ 0` for every `x`, then
`∫ f dN(0, T) ≤ ∫ f dN(0, S)`. The covariances may be singular. This is the form of the comparison
principle due to Kahane (Vershynin, *High-Dimensional Probability*, Lemma 7.2.8, under the
stronger hypotheses `S i i = T i i`, `S i j ≥ T i j` and `∂ᵢ∂ⱼ f ≥ 0` for `i ≠ j`). -/
theorem integral_le_integral_multivariateGaussian_of_sum_nonneg {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C)
    (hsum : ∀ x, 0 ≤ ∑ i, ∑ j, (S i j - T i j) *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) :
    ∫ x, f x ∂multivariateGaussian 0 T ≤ ∫ x, f x ∂multivariateGaussian 0 S := by
  simpa using monotoneOn_integral_multivariateGaussian_interpolate hS hT hf hf₂ hsum
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one

/-- **Quantitative Gaussian interpolation.** For positive semidefinite `S` and `T`, a common mean
`m` and a `C²` function `f` with bounded second derivative, if
`|∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f(x)| ≤ M` for every `x`, then `s ↦ ∫ f dN(m, s S + (1 - s) T)` is
`M / 2`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_integral_multivariateGaussian_interpolate (m : EuclideanSpace ℝ ι)
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {M : ℝ}
    (hM : ∀ x, |∑ i, ∑ j, (S i j - T i j) *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ M) :
    LipschitzOnWith (M / 2).toNNReal
      (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian m (s • S + (1 - s) • T)) (Set.Icc 0 1) := by
  -- Translating by `m` reduces to the centred laws and the function `f (m + ·)`.
  simp_rw [integral_multivariateGaussian_eq_integral_add m _ f]
  obtain ⟨C, hC⟩ := hf₂
  have hg : ContDiff ℝ 2 fun x ↦ f (m + x) := hf.comp (contDiff_const.add contDiff_id)
  have hgC (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (fun x ↦ f (m + x)) x‖ ≤ C := by
    rw [iteratedFDeriv_comp_add_left]
    exact hC _
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    hasDerivAt_integral_multivariateGaussian_interpolate_integral_sum hS hT hg hgC ht
  -- The mean value theorem on `(0, 1)`, extended to `[0, 1]` by continuity.
  rw [← closure_Ioo (zero_ne_one' ℝ)]
  refine LipschitzOnWith.closure ?_ ((convex_Ioo 0 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun t ht ↦ (hd t ht).differentiableAt) fun t ht ↦ ?_)
  · rw [closure_Ioo (zero_ne_one' ℝ)]
    exact continuousOn_integral_multivariateGaussian_interpolate hS hT hg.continuous
      (hg.norm_le_of_norm_iteratedFDeriv_two_le hgC)
  -- The derivative is half the integral, against a probability measure, of a function bounded
  -- by `M` in absolute value.
  rw [(hd t ht).deriv, ← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ?_
  rw [norm_mul, Real.norm_of_nonneg (by norm_num), one_div_mul_eq_div]
  gcongr
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun x ↦ ?_)).trans_eq
    (by simp)
  simpa only [Real.norm_eq_abs, iteratedFDeriv_comp_add_left] using hM (m + x)

/-- **Quantitative Gaussian comparison.** For positive semidefinite `S` and `T`, a common mean `m`
and a `C²` function `f` with bounded second derivative, if
`|∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f(x)| ≤ M` for every `x`, then
`|∫ f dN(m, S) - ∫ f dN(m, T)| ≤ M / 2`. The covariances may be singular. -/
theorem abs_integral_sub_integral_multivariateGaussian_le (m : EuclideanSpace ℝ ι)
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {M : ℝ}
    (hM : ∀ x, |∑ i, ∑ j, (S i j - T i j) *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ M) :
    |∫ x, f x ∂multivariateGaussian m S - ∫ x, f x ∂multivariateGaussian m T| ≤ M / 2 := by
  have hM₀ : 0 ≤ M / 2 := div_nonneg ((abs_nonneg _).trans (hM 0)) zero_le_two
  simpa [Real.dist_eq, Real.coe_toNNReal _ hM₀] using
    (lipschitzOnWith_integral_multivariateGaussian_interpolate m hS hT hf hf₂ hM).dist_le_mul
      1 (Set.right_mem_Icc.2 zero_le_one) 0 (Set.left_mem_Icc.2 zero_le_one)

end TauCeti.Probability
