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
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Function.L1Space.Integrable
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
* `TauCeti.Probability.sudakov_fernique`: comparison of expected maxima by increment variances,
  using the comparison principle on smooth approximations of the maximum.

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

section
omit [DecidableEq ι]

private noncomputable def expPartition (β : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, Real.exp (β * x i)

private noncomputable def softWeight (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  Real.exp (β * x i) / expPartition β x

/-- Smooth approximation of the coordinate maximum. -/
private noncomputable def softMaximum (β : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (expPartition β x) / β

private lemma expPartition_pos [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    0 < expPartition β x := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma contDiff_softMaximum [Nonempty ι] (β : ℝ) :
    ContDiff ℝ 2 (softMaximum (ι := ι) β) := by
  have h : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ expPartition β x) := by
    refine ContDiff.sum fun i _ ↦ ?_
    have hi : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ x i) :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i).contDiff
    exact (contDiff_const.mul hi).exp
  exact (h.log fun x ↦ (expPartition_pos β x).ne').div_const β

private lemma iteratedFDeriv_two_softMaximum [Nonempty ι] {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ ι) (v : Fin 2 → EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 2 (softMaximum β) x v =
      β * ((∑ i, softWeight β x i * v 0 i * v 1 i) -
        (∑ i, softWeight β x i * v 0 i) * (∑ i, softWeight β x i * v 1 i)) := by
  let L (i : ι) := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i
  let D (a : ι → ℝ) (y : EuclideanSpace ℝ ι) := ∑ i, (a i * Real.exp (β * y i) * β) • L i
  have hd (a : ι → ℝ) (y : EuclideanSpace ℝ ι) :
      HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i, a i * Real.exp (β * z i)) (D a y) y := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
    simpa only [L, PiLp.proj_apply, smul_smul, mul_assoc] using
      (((L i).hasFDerivAt.const_mul β).exp.const_mul (a i))
  have hz (y : EuclideanSpace ℝ ι) :
      HasFDerivAt (fun z ↦ expPartition β z) (D 1 y) y := by
    simpa only [expPartition.eq_def, Pi.one_apply, one_mul] using hd 1 y
  have hD (a : ι → ℝ) (y w : EuclideanSpace ℝ ι) :
      D a y w = β * ∑ i, a i * Real.exp (β * y i) * w i := by
    simp only [D, sum_apply, smul_apply, smul_eq_mul, L, PiLp.proj_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad (y : EuclideanSpace ℝ ι) :
      fderiv ℝ (softMaximum β) y (v 1) =
        (∑ i, v 1 i * Real.exp (β * y i)) * (expPartition β y)⁻¹ := by
    have hh := ((hz y).log (expPartition_pos β y).ne').const_mul β⁻¹
    have he : fderiv ℝ (fun z ↦ softMaximum β z) y =
        β⁻¹ • ((expPartition β y)⁻¹ • D 1 y) := by
      simpa only [softMaximum.eq_def, div_eq_inv_mul] using hh.fderiv
    rw [he]
    simp only [smul_apply, smul_eq_mul, hD, Pi.one_apply, one_mul, mul_comm]
    field_simp [hβ]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (softMaximum β)) x :=
    ((contDiff_softMaximum β).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have heval := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (v 1) x)
  have hquot := (hd (v 1) x).mul
    ((hasDerivAt_inv (expPartition_pos β x).ne').comp_hasFDerivAt x (hz x))
  have hh := congrArg (fun A : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ A (v 0))
    (heval.fderiv.symm.trans ((congrArg (fun f ↦ fderiv ℝ f x) (funext hgrad)).trans hquot.fderiv))
  rw [iteratedFDeriv_two_apply]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    add_apply, smul_apply, smul_eq_mul, hD, Pi.one_apply, one_mul, Function.comp_apply] at hh
  rw [hh]
  simp only [softWeight.eq_def, div_mul_eq_mul_div, ← Finset.sum_div, ← mul_assoc]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

private lemma softMaximum_bounds [Nonempty ι] {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    Finset.univ.sup' Finset.univ_nonempty x ≤ softMaximum β x ∧
      softMaximum β x ≤ Finset.univ.sup' Finset.univ_nonempty x +
        Real.log (Fintype.card ι) / β := by
  let m := Finset.univ.sup' Finset.univ_nonempty x
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm (i : ι) : x i ≤ m := Finset.le_sup' x (Finset.mem_univ i)
  have hhi : expPartition β x ≤ (Fintype.card ι : ℝ) * Real.exp (β * m) := by
    calc
      _ ≤ ∑ _i : ι, Real.exp (β * m) :=
        Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm i) hβ.le)
      _ = _ := by simp
  constructor
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [softMaximum.eq_def, le_div_iff₀ hβ, mul_comm]
    exact (Real.le_log_iff_exp_le (expPartition_pos β x)).2
      (Finset.single_le_sum (f := fun j ↦ Real.exp (β * x j)) (fun _ _ ↦ (Real.exp_pos _).le) hi)
  · have hb := Real.log_le_log (expPartition_pos β x) hhi
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hb
    rw [softMaximum.eq_def, div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
    linarith

private lemma softWeight_nonneg (β : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) : 0 ≤ softWeight β x i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma sum_softWeight [Nonempty ι] (β : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i, softWeight β x i = 1 := by
  simpa only [softWeight.eq_def, ← Finset.sum_div, ← expPartition.eq_def] using
    div_self (expPartition_pos β x).ne'

private lemma norm_iteratedFDeriv_two_softMaximum_le [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (softMaximum β) x‖ ≤ 2 * β := by
  have hw (a : ι → ℝ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C) :
      ‖∑ i, softWeight β x i * a i‖ ≤ C := calc
    _ ≤ ∑ i, ‖softWeight β x i * a i‖ := norm_sum_le _ _
    _ ≤ ∑ i, softWeight β x i * C := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul, Real.norm_of_nonneg (softWeight_nonneg β x i)]
      exact mul_le_mul_of_nonneg_left (ha i) (softWeight_nonneg β x i)
    _ = _ := by rw [← Finset.sum_mul, sum_softWeight, one_mul]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_two_softMaximum hβ.ne', Fin.prod_univ_two, norm_mul,
    Real.norm_of_nonneg hβ.le]
  have hv (k : Fin 2) (i : ι) : ‖v k i‖ ≤ ‖v k‖ := PiLp.norm_apply_le (v k) i
  simp only [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ.le).trans ?_
  rw [norm_mul]
  have hd := hw (fun i ↦ v 0 i * v 1 i) (‖v 0‖ * ‖v 1‖) fun i ↦ by
    rw [norm_mul]
    gcongr <;> apply hv
  have hp := mul_le_mul (hw _ _ (hv 0)) (hw _ _ (hv 1)) (norm_nonneg _) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hd hp) hβ.le]

end
private lemma softMaximum_hessian_sum_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i i + A j j - 2 * A i j)
    {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 (softMaximum β) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  let p := softWeight β x
  have hp : ∑ i, p i = 1 := sum_softWeight β x
  have he (i j : ι) :
      iteratedFDeriv ℝ 2 (softMaximum β) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        β * ((if i = j then p i else 0) - p i * p j) := by
    rw [iteratedFDeriv_two_softMaximum hβ.ne']
    by_cases hij : i = j <;> simp [p, PiLp.single_apply, mul_ite, hij, eq_comm]
  simp only [he, mul_left_comm _ β, ← Finset.mul_sum]
  refine mul_nonneg hβ.le ?_
  have hdiag : (∑ i, ∑ j, A i i * (p i * p j)) = ∑ i, A i i * p i := by
    simp only [← mul_assoc, ← Finset.mul_sum, hp, mul_one]
  have hdiag' : (∑ i, ∑ j, A j j * (p i * p j)) = ∑ i, A i i * p i := by
    rw [Finset.sum_comm, ← hdiag]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (p j)]
  have hh : 0 ≤ ∑ i, ∑ j, (A i i + A j j - 2 * A i j) * (p i * p j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hA i j) (mul_nonneg (softWeight_nonneg β x i) (softWeight_nonneg β x j))
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, hdiag'] at hh
  simp only [mul_assoc, ← Finset.mul_sum] at hh
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  linarith

/-- **Sudakov–Fernique inequality** (Vershynin, Theorem 7.2.11). If the increment variances
`S i i + S j j - 2 * S i j` are bounded by those of a positive semidefinite `T`,
the expected coordinate maximum under `multivariateGaussian 0 S` is at most that under
`multivariateGaussian 0 T`. If `S` is not positive semidefinite, its law is Dirac at zero. -/
theorem sudakov_fernique [Nonempty ι] {S T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    (h : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) :
    (∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S) ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 T := by
  let m (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
  let L (i : ι) := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : ι ↦ ℝ) i
  have hL (A : Matrix ι ι ℝ) (i : ι) : Integrable (L i) (multivariateGaussian 0 A) :=
    (L i).integrable_comp IsGaussian.integrable_id
  have hm (A : Matrix ι ι ℝ) : Integrable m (multivariateGaussian 0 A) :=
    integrable_finset_sup' Finset.univ_nonempty fun i _ ↦ hL A i
  by_cases hS : S.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef 0 hS, integral_dirac]
    let i : ι := Classical.arbitrary ι
    have hz : (∫ x, L i x ∂multivariateGaussian 0 T) = 0 := by
      simpa only [id_eq, integral_id_multivariateGaussian, map_zero] using
        (L i).integral_comp_comm (μ := multivariateGaussian 0 T) IsGaussian.integrable_id
    simpa using hz ▸ integral_mono (hL T i) (hm T) fun x ↦ Finset.le_sup' x (Finset.mem_univ i)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlog : 0 ≤ Real.log (Fintype.card ι : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  let β := (Real.log (Fintype.card ι : ℝ) + 1) / ε
  have hβ : 0 < β := div_pos (add_pos_of_nonneg_of_pos hlog zero_lt_one) hε
  have hd := norm_iteratedFDeriv_two_softMaximum_le (ι := ι) hβ
  have hf := contDiff_softMaximum (ι := ι) β
  have hi (A : Matrix ι ι ℝ) : Integrable (softMaximum β) (multivariateGaussian 0 A) :=
    IsGaussian.integrable_of_norm_le_quadratic hf.continuous.aestronglyMeasurable _ _ _
      (hf.norm_le_of_norm_iteratedFDeriv_two_le hd)
  have hcomp := integral_le_integral_multivariateGaussian_of_sum_nonneg hT hS hf ⟨_, hd⟩
    (softMaximum_hessian_sum_nonneg (A := T - S) (fun i j ↦ by
      simp only [Matrix.sub_apply]; linarith [h i j]) hβ)
  have herr : Real.log (Fintype.card ι : ℝ) / β ≤ ε := by
    rw [div_le_iff₀ hβ, mul_comm, div_mul_cancel₀ _ hε.ne']; linarith
  calc
    ∫ x, m x ∂multivariateGaussian 0 S ≤ ∫ x, softMaximum β x ∂multivariateGaussian 0 S :=
      integral_mono (hm S) (hi S) fun x ↦ (softMaximum_bounds hβ x).1
    _ ≤ ∫ x, softMaximum β x ∂multivariateGaussian 0 T := hcomp
    _ ≤ ∫ x, m x + ε ∂multivariateGaussian 0 T :=
      integral_mono (hi T) ((hm T).add (integrable_const _)) fun x ↦
        (softMaximum_bounds hβ x).2.trans (add_le_add_right herr _)
    _ = _ := by rw [integral_add (hm T) (integrable_const ε)]; simp [m]

end TauCeti.Probability
