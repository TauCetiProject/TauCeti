/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Euclidean.LinearMap
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Rotation
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Multivariate normal approximation by a Stein identity

For a square-integrable vector `X`, suppose an integrable random matrix `τ` satisfies
`E[Xᵢ φ(X)] = ∑ⱼ E[∂ⱼφ(X) τᵢⱼ]` for every `C¹` function with bounded derivative. Then
`MeasureTheory.MemLp.abs_integral_sub_multivariateGaussian_le_of_stein_identity` bounds
the difference of expectations of a smooth test function under `X` and a centred Gaussian
vector `Y` by the mean entrywise discrepancies between `τ` and the covariance of `Y`.

We use the smart path of Nourdin and Peccati, *Normal Approximations with Malliavin Calculus*
(2012), Theorem 6.1.2, pp. 117–118, with `t = sin² θ`. The quarter rotation formula
`ContDiff.integral_sub_integral_eq_integral_fderiv_rotation` puts both endpoints on the same
footing. Integration by parts in the two independent variables produces opposite terms
weighted by `sin θ cos θ`. The Gaussian identity allows singular covariances.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}
  [Fintype ι] [DecidableEq ι]
  {X : Ω → EuclideanSpace ℝ ι} {Y : Ω' → EuclideanSpace ℝ ι}
  {τ : ι → ι → Ω → ℝ} {C : Matrix ι ι ℝ}

/-- Apply one row of the Stein identity after adding an independent random vector. -/
private lemma integral_coord_mul_comp_smul_add [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 Q)
    (i : ι) (hτ : ∀ j, Integrable (τ i j) P)
    (hS : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) * τ i j ω ∂P)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ φ x‖ ≤ B) (a b : ℝ) :
    Integrable (fun z ↦ X z.1 i * φ (a • X z.1 + b • Y z.2)) (P.prod Q) ∧
    (∀ j, Integrable (fun z ↦
      fderiv ℝ φ (a • X z.1 + b • Y z.2) (EuclideanSpace.single j 1) * τ i j z.1)
      (P.prod Q)) ∧
    (∫ z, X z.1 i * φ (a • X z.1 + b • Y z.2) ∂P.prod Q) =
      a * ∑ j, ∫ z, fderiv ℝ φ (a • X z.1 + b • Y z.2) (EuclideanSpace.single j 1) *
        τ i j z.1 ∂P.prod Q := by
  have hZ := ((hX.comp_fst Q).const_smul a).add ((hY.comp_snd P).const_smul b)
  have hlip := lipschitzWith_of_norm_fderiv_le (hφ.differentiable one_ne_zero) hB
  have hint : Integrable (fun z ↦ X z.1 i * φ (a • X z.1 + b • Y z.2)) (P.prod Q) :=
    ((memLp_piLp_iff.1 hX i).comp_fst Q).integrable_mul
      (hlip.comp_memLp_of_isFiniteMeasure hZ)
  have hj (j : ι) : Integrable (fun z ↦
      fderiv ℝ φ (a • X z.1 + b • Y z.2) (EuclideanSpace.single j 1) * τ i j z.1)
      (P.prod Q) := by
    refine ((hτ j).comp_fst Q).bdd_mul (c := B)
      (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp_aestronglyMeasurable
        hZ.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hB _)
  refine ⟨hint, hj, ?_⟩
  rw [integral_prod_symm _ hint]
  simp_rw [fun j ↦ integral_prod_symm _ (hj j)]
  rw [← integral_finsetSum _ fun j _ ↦ (hj j).integral_prod_right, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have he := hS (fun x ↦ φ (b • Y y + a • x)) (by fun_prop) ⟨‖a‖ * B, fun x ↦ by
    rw [fderiv_comp_add_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)⟩
  simp_rw [fderiv_comp_add_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    add_comm (b • Y y), mul_assoc, integral_const_mul, ← Finset.mul_sum] at he
  exact he

/-- A centred Gaussian vector satisfies the Stein identity with the constant matrix `C`. -/
private lemma integral_coord_mul_gaussian (hC : C.PosSemidef) (i : ι)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφ' : ∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) :
    ∫ x, x i * φ x ∂multivariateGaussian 0 C =
      ∑ j, ∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) * C i j ∂multivariateGaussian 0 C := by
  obtain ⟨B, hB⟩ := hφ'
  have hx : MemLp (fun x ↦ x) 2 (multivariateGaussian 0 C) := IsGaussian.memLp_two_fun_id
  have hd := hφ.differentiable one_ne_zero
  have hi : Integrable (fun x ↦ x i * φ x) (multivariateGaussian 0 C) :=
    (memLp_piLp_iff.1 hx i).integrable_mul
      ((lipschitzWith_of_norm_fderiv_le hd hB).comp_memLp_of_isFiniteMeasure hx)
  have he := integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian 0 hC φ hd i
    (by simpa using hi) fun j ↦ Integrable.of_bound
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable B
      (.of_forall fun x ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hB _))
  simpa [integral_const_mul, mul_comm] using he

/-- Contribution of one coordinate of the velocity. The two integration-by-parts
formulas leave the same derivative, multiplied by the discrepancy in one row. -/
private lemma abs_integral_velocity_mul_le [IsFiniteMeasure P]
    (hX : MemLp X 2 P) (hC : C.PosSemidef)
    (i : ι) (hτ : ∀ j, Integrable (τ i j) P)
    (hS : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) * τ i j ω ∂P)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) {K : ℝ}
    (hK : ∀ x j, |fderiv ℝ φ x (EuclideanSpace.single j 1)| ≤ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun z ↦ (-b * X z.1 i + a * z.2 i) * φ (a • X z.1 + b • z.2))
      (P.prod (multivariateGaussian 0 C)) ∧
    |∫ z, (-b * X z.1 i + a * z.2 i) * φ (a • X z.1 + b • z.2)
        ∂P.prod (multivariateGaussian 0 C)| ≤
      a * b * (K * ∑ j, ∫ ω, |C i j - τ i j ω| ∂P) := by
  set Q := multivariateGaussian 0 C
  have hY : MemLp (fun x ↦ x) 2 Q := IsGaussian.memLp_two_fun_id
  have hB (x) : ‖fderiv ℝ φ x‖ ≤ ∑ _j : ι, K :=
    ((fderiv ℝ φ x).opNorm_le_sum_norm_apply_orthonormalBasis
      (EuclideanSpace.basisFun ι ℝ)).trans (Finset.sum_le_sum fun j _ ↦ by simpa using hK x j)
  obtain ⟨h₁, hj₁, e₁⟩ := integral_coord_mul_comp_smul_add hX hY i hτ hS hφ hB a b
  obtain ⟨h₂, hj₂, e₂⟩ := integral_coord_mul_comp_smul_add (τ := fun k j _ ↦ C k j)
    hY hX i (fun j ↦ integrable_const _) (integral_coord_mul_gaussian hC i) hφ hB b a
  simp only [add_comm (b • _)] at h₂ hj₂ e₂
  simp_rw [← integral_prod_swap (μ := Q) (ν := P), Prod.fst_swap, Prod.snd_swap] at e₂
  have hi : Integrable (fun z ↦ z.2 i * φ (a • X z.1 + b • z.2)) (P.prod Q) := h₂.swap
  simp only [add_mul, mul_assoc (-b), mul_assoc a]
  refine ⟨(h₁.const_mul (-b)).add (hi.const_mul a), ?_⟩
  rw [← mul_assoc a b]
  rw [integral_add (h₁.const_mul (-b)) (hi.const_mul a), integral_const_mul,
    integral_const_mul, e₁, e₂]
  have cancel (u v : ℝ) : -b * (a * u) + a * (b * v) = a * b * (v - u) := by ring
  rw [cancel, abs_mul, abs_of_nonneg (mul_nonneg ha hb)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hb)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj : Integrable (fun z ↦
      fderiv ℝ φ (a • X z.1 + b • z.2) (EuclideanSpace.single j 1) * C i j)
      (P.prod Q) := (hj₂ j).swap
  rw [← integral_sub hj (hj₁ j), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((((integrable_const (C i j)).sub (hτ j)).abs.comp_fst Q).const_mul K)
    (.of_forall fun z ↦ ?_)).trans_eq ?_
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK _ _) (abs_nonneg _)
  · simp only [Pi.sub_apply]
    rw [integral_const_mul, integral_fun_fst (fun ω ↦ |C i j - τ i j ω|),
      probReal_univ, one_smul]

variable {h : EuclideanSpace ℝ ι → ℝ} {K : ℝ}

/-- Bound the expected derivative along the quarter circle at a fixed angle. -/
private lemma abs_integral_fderiv_rotation_le [IsFiniteMeasure P]
    (hX : MemLp X 2 P) (hC : C.PosSemidef)
    (hτ : ∀ i j, Integrable (τ i j) P)
    (hS : ∀ i (φ : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 1 φ → (∃ A, ∀ x, ‖fderiv ℝ φ x‖ ≤ A) →
      ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) * τ i j ω ∂P)
    (hh : ContDiff ℝ 2 h)
    (hK : ∀ x i j, |iteratedFDeriv ℝ 2 h x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ z, fderiv ℝ h (a • X z.1 + b • z.2) (-b • X z.1 + a • z.2)
        ∂P.prod (multivariateGaussian 0 C)| ≤
      a * b * (K * ∑ i, ∑ j, ∫ ω, |C i j - τ i j ω| ∂P) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right one_add_one_eq_two.le
  have row (i : ι) := by
    have hφ : ContDiff ℝ 1 (fun x ↦ fderiv ℝ h x (EuclideanSpace.single i 1)) :=
      hd.clm_apply contDiff_const
    exact abs_integral_velocity_mul_le hX hC i (hτ i) (hS i) hφ
      (K := K) (fun x j ↦ by
        rw [fderiv_clm_apply_const_apply (hd.differentiable one_ne_zero x)]
        simpa [iteratedFDeriv_two_apply] using hK x j i) ha hb
  simp_rw [fun z : Ω × EuclideanSpace ℝ ι ↦
    (fderiv ℝ h (a • X z.1 + b • z.2)).apply_eq_sum_single (-b • X z.1 + a • z.2)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ ↦ (row i).1, Finset.mul_sum, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (row i).2)

/-- **Multivariate Stein bound.** If a square-integrable vector `X` satisfies the
integration-by-parts identity with an integrable random matrix `τ`, then for any centred
Gaussian law with covariance `C` and any `C²` test function with second partial derivatives
bounded by `K`, the difference of expectations is at most `(K/2) ∑ᵢⱼ E|Cᵢⱼ - τᵢⱼ|`. -/
theorem _root_.MeasureTheory.MemLp.abs_integral_sub_multivariateGaussian_le_of_stein_identity
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hC : C.PosSemidef)
    (hτ : ∀ i j, Integrable (τ i j) P)
    (hS : ∀ i (φ : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 1 φ → (∃ A, ∀ x, ‖fderiv ℝ φ x‖ ≤ A) →
      ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) * τ i j ω ∂P)
    (hh : ContDiff ℝ 2 h) (hK : ∀ x i j, |iteratedFDeriv ℝ 2 h x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K) :
    |(∫ ω, h (X ω) ∂P) - ∫ x, h x ∂multivariateGaussian 0 C| ≤
      K / 2 * ∑ i, ∑ j, ∫ ω, |C i j - τ i j ω| ∂P := by
  have hB (x) : ‖iteratedFDeriv ℝ 2 h x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * K :=
    (iteratedFDeriv ℝ 2 h x).opNorm_le_card_sq_mul_of_norm_apply_le
      (EuclideanSpace.basisFun ι ℝ) fun i j ↦ by simpa using hK x i j
  set Q := multivariateGaussian 0 C
  have hY : MemLp (fun x ↦ x) 2 Q := IsGaussian.memLp_two_fun_id
  obtain ⟨L, hL⟩ := hh.exists_lipschitzWith_fderiv ⟨_, hB⟩
  have he := hh.of_succ.integral_sub_integral_eq_integral_fderiv_rotation hL
    (hX.comp_fst Q) (hY.comp_snd P)
  rw [integral_fun_snd h, integral_fun_fst (fun ω ↦ h (X ω)), probReal_univ,
    probReal_univ, one_smul, one_smul] at he
  rw [abs_sub_comm, he, ← Real.norm_eq_abs]
  set S := ∑ i, ∑ j, ∫ ω, |C i j - τ i j ω| ∂P
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun θ ↦ sin θ * cos θ * (K * S))
    (by positivity) (.of_forall fun θ hθ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
  · rw [Real.norm_eq_abs, mul_comm (sin θ)]
    exact abs_integral_fderiv_rotation_le hX hC hτ hS hh hK
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
      (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos]))
  · rw [intervalIntegral.integral_mul_const, integral_sin_mul_cos₁, sin_pi_div_two, sin_zero]
    ring

end TauCeti.Probability
