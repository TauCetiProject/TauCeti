/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Deriv
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Interpolation

/-!
# The Sudakov–Fernique inequality

If `X ~ N(0, S)` and `Y ~ N(0, T)` are centred Gaussian vectors indexed by a nonempty finite type
`ι` whose increments satisfy `E (Xᵢ - Xⱼ)² ≤ E (Yᵢ - Yⱼ)²` for all `i, j`, then
`E maxᵢ Xᵢ ≤ E maxᵢ Yᵢ`. No condition on the variances is needed. The squared increment of
`N(0, S)` is `S i i + S j j - 2 S i j`, and the covariance matrices may be singular.

## Main results

* `TauCeti.Probability.integral_sup'_le_integral_sup'_multivariateGaussian`: the Sudakov–Fernique
  inequality.
* `TauCeti.Probability.integrable_finset_sup'_apply_of_isGaussian`: the maximum of finitely many
  coordinates of a Gaussian vector is integrable.

## Implementation notes

For `β > 0` the log-sum-exp function `f_β(x) = log ∑ᵢ exp (β xᵢ)` satisfies
`β maxᵢ xᵢ ≤ f_β(x) ≤ β maxᵢ xᵢ + log (card ι)`, and its second partial derivatives are
`β² (δᵢⱼ pᵢ - pᵢ pⱼ)` for probability weights `pᵢ`. For every matrix `σ`,
`∑ᵢⱼ σᵢⱼ (δᵢⱼ pᵢ - pᵢ pⱼ) = (1/2) ∑ᵢⱼ (σᵢᵢ + σⱼⱼ - 2 σᵢⱼ) pᵢ pⱼ`, which is nonnegative for
`σ = T - S` by the increment hypothesis. The Gaussian comparison principle
`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg` then gives
`E f_β(X) ≤ E f_β(Y)`, hence `E max X ≤ E max Y + log (card ι) / β`, and `β → ∞` concludes.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Theorem 7.2.11
  and Exercise 7.2.12.
* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, Vol. I, North-Holland, 2001, Lemma II.9.
* S. Chatterjee, *An error bound in the Sudakov–Fernique inequality*, arXiv:math/0510424, 2005,
  for the log-sum-exp smoothing of the maximum.
* V. N. Sudakov (1971) and X. Fernique (1975) for the inequality.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- `2 ((∑ᵢ σᵢᵢ wᵢ) (∑ⱼ wⱼ) - ∑ᵢⱼ σᵢⱼ wᵢ wⱼ) = ∑ᵢⱼ (σᵢᵢ + σⱼⱼ - 2 σᵢⱼ) wᵢ wⱼ`. -/
private lemma two_mul_sum_diag_mul_sum_sub_sum_sum (σ : Matrix ι ι ℝ) (w : ι → ℝ) :
    2 * ((∑ i, σ i i * w i) * ∑ j, w j - ∑ i, ∑ j, σ i j * w i * w j) =
      ∑ i, ∑ j, (σ i i + σ j j - 2 * σ i j) * w i * w j := by
  have h : ∑ i, ∑ j, σ j j * w i * w j = ∑ i, ∑ j, σ i i * w i * w j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have e (i j : ι) : (σ i i + σ j j - 2 * σ i j) * w i * w j =
      σ i i * w i * w j + σ j j * w i * w j - 2 * (σ i j * w i * w j) := by ring
  simp only [Finset.sum_mul_sum, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h]
  ring

/-- The comparison condition for log-sum-exp: if the increments of `S` are dominated by those of
`T`, then `∑ᵢⱼ (T i j - S i j) ∂ᵢ∂ⱼ f ≥ 0` for `f(x) = log ∑ₖ exp (β xₖ)`. -/
private lemma sum_sum_sub_mul_iteratedFDeriv_log_sum_exp_mul_nonneg [Nonempty ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j)
    (β : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, (T i j - S i j) *
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ Real.log (∑ k, Real.exp (β * y k))) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  simp_rw [iteratedFDeriv_two_log_sum_exp_mul_single]
  set w : ι → ℝ := fun k ↦ Real.exp (β * x k)
  set Z := ∑ k, w k
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have key (i j : ι) : (T i j - S i j) *
      (β ^ 2 * ((if i = j then w i else 0) / Z - w i * w j / Z ^ 2)) =
      β ^ 2 / Z ^ 2 * ((if i = j then (T i i - S i i) * w i * Z else 0) -
        (T i j - S i j) * w i * w j) := by
    split_ifs with h
    · subst h
      field_simp
    · field_simp
      ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ key i j]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.sum_mul]
  refine mul_nonneg (by positivity) ?_
  have h := two_mul_sum_diag_mul_sum_sub_sum_sum (T - S) w
  have hnn : 0 ≤ ∑ i, ∑ j, ((T - S) i i + (T - S) j j - 2 * (T - S) i j) * w i * w j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by simp only [Matrix.sub_apply]; linarith [hinc i j])
        (Real.exp_pos _).le) (Real.exp_pos _).le
  simp only [Matrix.sub_apply] at h hnn
  linarith

omit [Fintype ι] in
/-- The maximum of finitely many coordinates is integrable under every Gaussian measure. -/
theorem integrable_finset_sup'_apply_of_isGaussian [Finite ι] {s : Finset ι} (hs : s.Nonempty)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsGaussian μ] :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ s.sup' hs fun i ↦ x i) μ := by
  have := Fintype.ofFinite ι
  exact integrable_finset_sup' hs fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).integrable_comp IsGaussian.integrable_id

/-- The Sudakov–Fernique inequality up to the error `log (card ι) / β` of the log-sum-exp
approximation of the maximum. -/
private lemma integral_sup'_le_integral_sup'_add_log_card_div [Nonempty ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) {β : ℝ} (hβ : 0 < β) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 T +
        Real.log (Fintype.card ι) / β := by
  set M : EuclideanSpace ℝ ι → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i
  set g : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.log (∑ k, Real.exp (β * x k))
  have hg : ContDiff ℝ 2 g := contDiff_log_sum_exp_mul β
  have hg₂ (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 g x‖ ≤ 2 * β ^ 2 :=
    norm_iteratedFDeriv_two_log_sum_exp_mul_le β x
  have hgint (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] : Integrable g μ :=
    IsGaussian.integrable_of_norm_le_quadratic hg.continuous.aestronglyMeasurable _ _ _
      (hg.norm_le_of_norm_iteratedFDeriv_two_le hg₂)
  have hMint (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] :
      Integrable (fun x ↦ β * M x) μ :=
    (integrable_finset_sup'_apply_of_isGaussian Finset.univ_nonempty).const_mul β
  -- `β M ≤ g ≤ β M + log (card ι)`, with `β M(x) = maxᵢ β xᵢ`.
  have hβM (x : EuclideanSpace ℝ ι) :
      β * M x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ β * x i :=
    Finset.mul₀_sup' hβ.le _ _ _
  have hlow (x : EuclideanSpace ℝ ι) : β * M x ≤ g x :=
    (hβM x).trans_le (Finset.univ.sup'_le_log_sum_exp _ _)
  have hup (x : EuclideanSpace ℝ ι) : g x ≤ β * M x + Real.log (Fintype.card ι) := by
    simpa [hβM] using Finset.univ.log_sum_exp_le_sup'_add_log_card Finset.univ_nonempty
      fun i ↦ β * x i
  have h : β * ∫ x, M x ∂multivariateGaussian 0 S ≤
      β * ∫ x, M x ∂multivariateGaussian 0 T + Real.log (Fintype.card ι) :=
    calc β * ∫ x, M x ∂multivariateGaussian 0 S
        = ∫ x, β * M x ∂multivariateGaussian 0 S := (integral_const_mul _ _).symm
      _ ≤ ∫ x, g x ∂multivariateGaussian 0 S := integral_mono (hMint _) (hgint _) hlow
      _ ≤ ∫ x, g x ∂multivariateGaussian 0 T :=
        integral_le_integral_multivariateGaussian_of_sum_nonneg hT hS hg ⟨_, hg₂⟩
          (sum_sum_sub_mul_iteratedFDeriv_log_sum_exp_mul_nonneg hinc β)
      _ ≤ ∫ x, β * M x + Real.log (Fintype.card ι) ∂multivariateGaussian 0 T :=
        integral_mono (hgint _) ((hMint _).add (integrable_const _)) hup
      _ = β * ∫ x, M x ∂multivariateGaussian 0 T + Real.log (Fintype.card ι) := by
        rw [integral_add (hMint _) (integrable_const _), integral_const_mul]
        simp
  have h' := (le_div_iff₀ hβ).2 (show (∫ x, M x ∂multivariateGaussian 0 S -
    ∫ x, M x ∂multivariateGaussian 0 T) * β ≤ Real.log (Fintype.card ι) by linarith)
  linarith

/-- **The Sudakov–Fernique inequality.** If the increments of a centred Gaussian vector
`X ~ N(0, S)` are dominated by those of `Y ~ N(0, T)`, that is
`S i i + S j j - 2 S i j ≤ T i i + T j j - 2 T i j` for all `i, j`, then
`E maxᵢ Xᵢ ≤ E maxᵢ Yᵢ`. No condition on the variances is needed, and the covariances may be
singular (Vershynin, *High-Dimensional Probability*, Theorem 7.2.11; Davidson–Szarek, Lemma II.9).
-/
theorem integral_sup'_le_integral_sup'_multivariateGaussian [Nonempty ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 T := by
  by_cases hS : S.PosSemidef
  · have ht : Tendsto (fun β : ℝ ↦
        (∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 T) +
          Real.log (Fintype.card ι) / β) atTop
        (𝓝 (∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
          ∂multivariateGaussian 0 T)) := by
      have h : Tendsto (fun β : ℝ ↦ Real.log (Fintype.card ι) / β) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add h
    exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun β hβ ↦
      integral_sup'_le_integral_sup'_add_log_card_div hS hT hinc hβ)
  -- Otherwise `N(0, S)` is the point mass at `0`, and `E maxᵢ Yᵢ ≥ E Y_{i₀} = 0`.
  rw [multivariateGaussian_of_not_posSemidef 0 hS, integral_dirac]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  calc Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (0 : EuclideanSpace ℝ ι) i)
      = ∫ x, x i₀ ∂multivariateGaussian 0 T := by
        rw [← EuclideanSpace.coe_proj ℝ, ContinuousLinearMap.integral_comp_id_comm
          IsGaussian.integrable_id]
        simp
    _ ≤ _ := integral_mono
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i₀).integrable_comp IsGaussian.integrable_id)
        (integrable_finset_sup'_apply_of_isGaussian Finset.univ_nonempty)
        fun x ↦ Finset.le_sup' (fun i ↦ x i) (Finset.mem_univ i₀)

end TauCeti.Probability
