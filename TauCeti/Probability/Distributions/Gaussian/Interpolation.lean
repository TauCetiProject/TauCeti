/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.LinearAlgebra.Matrix.PosSemidef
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
The bounded second derivative makes `f'` grow at most linearly and `f` at most quadratically
(`ContDiff.norm_fderiv_le_of_norm_iteratedFDeriv_two_le`,
`ContDiff.norm_le_of_norm_iteratedFDeriv_two_le`), which gives the integrability of `f` and the
domination of the derivative near `t`. The same coupling, with dominated convergence, gives the
continuity of `Φ` on the closed interval, and the comparison principle follows from the mean value
theorem. For the quantitative form, Mathlib's Lipschitz form of the mean value theorem on `(0, 1)`
(`Convex.lipschitzOnWith_of_nnNorm_deriv_le`) extends to `[0, 1]` by this continuity
(`LipschitzOnWith.closure`), and a common mean `m` is removed by translating `f` by `m`.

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

omit [DecidableEq ι] [DecidableEq κ] in
/-- For `s ∈ [0, 1]`, the interpolating path `√s P w + √(1 - s) Q w` has norm at most
`(‖P‖ + ‖Q‖) ‖w‖`. -/
private lemma norm_sqrt_smul_add_sqrt_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P Q : E →L[ℝ] EuclideanSpace ℝ ι) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (w : E) : ‖√s • P w + √(1 - s) • Q w‖ ≤ (‖P‖ + ‖Q‖) * ‖w‖ := by
  refine (norm_smul_add_smul_le P Q _ _ w).trans
    (mul_le_of_le_one_left (by positivity) (max_le ?_ ?_)) <;>
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] <;>
    exact (Real.sqrt_le_sqrt (by linarith [hs.1, hs.2])).trans_eq Real.sqrt_one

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
  have : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  -- On `N`, the path has norm at most `a ‖w‖` and its derivative at most `K a ‖w‖`.
  have hpath (s : ℝ) (hs : s ∈ N) (w : EuclideanSpace ℝ κ) :
      ‖√s • P w + √(1 - s) • Q w‖ ≤ a * ‖w‖ :=
    norm_sqrt_smul_add_sqrt_smul_le P Q ⟨by linarith [hs.1], by linarith [hs.2]⟩ w
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s w ↦ fderiv ℝ f (√s • P w + √(1 - s) • Q w)
      ((2 * √s)⁻¹ • P w + (-(2 * √(1 - s))⁻¹) • Q w))
    (bound := fun w ↦ (A + C * (a * ‖w‖)) * (K * (a * ‖w‖))) hN
    (Eventually.of_forall fun s ↦ by fun_prop) ?_ (by fun_prop)
    (ae_of_all _ fun w s hs ↦ ?_) ?_ (ae_of_all _ fun w s hs ↦ ?_)).2
  · refine IsGaussian.integrable_of_norm_le_quadratic (by fun_prop) ‖f 0‖ (A * a) (C * a ^ 2)
      fun w ↦ ?_
    have h := hf.norm_le_of_norm_iteratedFDeriv_two_le hf₂ (√t • P w + √(1 - t) • Q w)
    have hp := hpath t ht w
    calc _ ≤ ‖f 0‖ + A * (a * ‖w‖) + C * (a * ‖w‖) ^ 2 := h.trans (by gcongr)
      _ = _ := by ring
  · refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    gcongr
    · exact (hf.norm_fderiv_le_of_norm_iteratedFDeriv_two_le hf₂ _).trans
        (by gcongr; exact hpath s hs w)
    · exact (norm_smul_add_smul_le P Q _ _ w).trans (by
        gcongr
        exact max_abs_inv_two_mul_sqrt_le ht₀ ht₁ hs)
  · refine IsGaussian.integrable_of_norm_le_quadratic (by fun_prop) 0 (A * K * a)
      (C * K * a ^ 2) fun w ↦ le_of_eq ?_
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
  simpa only [L, D, toEuclideanLin_smul_add_smul_apply, LinearMap.coe_toContinuousLinearMap'] using
    hasDerivAt_integral_sqrt_smul_add_sqrt_smul (μ := multivariateGaussian 0 B)
      (LinearMap.toContinuousLinearMap U.toEuclideanLin)
      (LinearMap.toContinuousLinearMap V.toEuclideanLin) hf hC₂ ht₀ ht₁

/-- The interpolated expectation `s ↦ ∫ f dN(0, s S + (1 - s) T)` is continuous on `[0, 1]` for
every continuous `f` of at most quadratic growth. -/
theorem continuousOn_integral_multivariateGaussian_interpolate {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    {a b c : ℝ} (hfq : ∀ x, ‖f x‖ ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) :
    ContinuousOn (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T))
      (Set.Icc 0 1) := by
  -- On `[0, 1]`, the interpolating law is the image of `N(0, diag(S, T))` under
  -- `√s P + √(1 - s) Q`.
  let P := LinearMap.toContinuousLinearMap
    (Matrix.fromCols (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)).toEuclideanLin
  let Q := LinearMap.toContinuousLinearMap
    (Matrix.fromCols (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)).toEuclideanLin
  set k := ‖P‖ + ‖Q‖
  have hΦ : Set.EqOn (fun s : ℝ ↦ ∫ w, f (√s • P w + √(1 - s) • Q w)
        ∂multivariateGaussian 0 (Matrix.fromBlocks S 0 0 T))
      (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (s • S + (1 - s) • T)) (Set.Icc 0 1) := by
    intro s hs
    dsimp only
    rw [← map_toEuclideanLin_multivariateGaussian_fromBlocks hS hT hs,
      integral_map (by fun_prop) hf.aestronglyMeasurable]
    simp only [toEuclideanLin_smul_add_smul_apply, P, Q, LinearMap.coe_toContinuousLinearMap']
  refine ContinuousOn.congr ?_ hΦ.symm
  refine continuousOn_of_dominated
    (bound := fun w ↦ |a| + |b| * (k * ‖w‖) + |c| * (k * ‖w‖) ^ 2)
    (fun s _ ↦ by fun_prop) (fun s hs ↦ ae_of_all _ fun w ↦ ?_) ?_
    (ae_of_all _ fun w ↦ by fun_prop)
  · have hp := norm_sqrt_smul_add_sqrt_smul_le P Q hs w
    refine (hfq _).trans (add_le_add (add_le_add (le_abs_self a) ?_) ?_)
    · exact (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _)).trans (by gcongr)
    · exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans (by gcongr)
  · refine IsGaussian.integrable_of_norm_le_quadratic (by fun_prop) |a| (|b| * k) (|c| * k ^ 2)
      fun w ↦ le_of_eq ?_
    rw [Real.norm_of_nonneg (by positivity)]
    ring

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
  have hΦ : (fun s : ℝ ↦ ∫ x, f x ∂multivariateGaussian m (s • S + (1 - s) • T)) =
      fun s ↦ ∫ x, f (m + x) ∂multivariateGaussian 0 (s • S + (1 - s) • T) := by
    funext s
    by_cases hV : (s • S + (1 - s) • T).PosSemidef
    · have h := map_add_smul_multivariateGaussian 0 hV m 1
      simp only [one_smul, smul_zero, add_zero, one_pow] at h
      rw [← h, integral_map (by fun_prop) hf.continuous.aestronglyMeasurable]
    · simp [multivariateGaussian_of_not_posSemidef _ hV]
  obtain ⟨C, hC⟩ := hf₂
  have hg : ContDiff ℝ 2 fun x ↦ f (m + x) := hf.comp (contDiff_const.add contDiff_id)
  have hgC (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (fun x ↦ f (m + x)) x‖ ≤ C := by
    rw [iteratedFDeriv_comp_add_left]
    exact hC _
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    hasDerivAt_integral_multivariateGaussian_interpolate_integral_sum hS hT hg hgC ht
  -- The mean value theorem on `(0, 1)`, extended to `[0, 1]` by continuity.
  rw [hΦ, ← closure_Ioo (zero_ne_one' ℝ)]
  refine LipschitzOnWith.closure ?_ ((convex_Ioo 0 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun t ht ↦ (hd t ht).differentiableAt) fun t ht ↦ ?_)
  · rw [closure_Ioo (zero_ne_one' ℝ)]
    exact continuousOn_integral_multivariateGaussian_interpolate hS hT hg.continuous
      (hg.norm_le_of_norm_iteratedFDeriv_two_le hgC)
  -- The derivative is half the integral, against a probability measure, of a function bounded
  -- by `M` in absolute value.
  rw [(hd t ht).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal', norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_eq_div]
  refine le_max_of_le_left (div_le_div_of_nonneg_right ?_ zero_le_two)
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
