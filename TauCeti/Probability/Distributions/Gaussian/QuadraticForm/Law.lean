/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Laws of Gaussian quadratic forms

Let `X` have the multivariate Gaussian law `N(m, S)` on `ℝᵏ`. This file identifies the laws of
three quadratic statistics of `X`.

* For positive-definite `S`, the form `Xᵀ S⁻¹ X` has the noncentral chi-squared law with `k`
  degrees of freedom and noncentrality `mᵀ S⁻¹ m`. The inverse square root of `S` carries `X` to
  a Gaussian vector with identity covariance, whose squared norm is noncentral chi-squared.
* For positive-semidefinite `S` and `m = 0`, the form `Xᵀ S⁺ X` in the Moore–Penrose inverse
  `S⁺ = Matrix.covariancePseudoInverse S` has the chi-squared law with `rank S` degrees of
  freedom. `X` has the same law as `√S Z` for `Z` standard Gaussian, and at `√S Z` the form is
  `‖P Z‖²`, where `P = S⁺ S` is the orthogonal projection onto the range of `S`.
* For positive-semidefinite `S` and `m = 0`, the squared norm `‖X‖²` has the law of
  `∑ⱼ λⱼ Zⱼ²`, where `λⱼ` are the eigenvalues of `S` and the `Zⱼ` are independent standard
  normal variables.

The `HasLaw` forms transfer the first two statements to random vectors on any probability
space.

The central case of the first statement is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>, `CKSD/LinearModels/Multivariate/SampleLaws.lean`).

## Main results

* `TauCeti.Probability.map_quadForm_inv_multivariateGaussian`: the noncentral chi-squared law of
  `Xᵀ S⁻¹ X`;
* `TauCeti.Probability.map_quadForm_pseudoInverse_multivariateGaussian`: the chi-squared law of
  `Xᵀ S⁺ X` for centred `X` and any positive-semidefinite `S`, singular or not;
* `TauCeti.Probability.map_norm_sq_multivariateGaussian_eq_map_sum_eigenvalues_mul_sq`: the law
  of `‖X‖²` as a weighted sum of squares of independent standard normal variables;
* `TauCeti.Probability.multivariateGaussian_zero_eq_map_starProjection_stdGaussian`,
  `TauCeti.Probability.map_norm_sq_multivariateGaussian_of_dotProduct_mulVec_eq`: a centred
  Gaussian law whose covariance form is `‖P x‖²` for an orthogonal projection `P` onto `K` is the
  image of the standard Gaussian under `P`, and its squared norm is chi-squared with `dim K`
  degrees of freedom;
* `TauCeti.Probability.map_norm_sq_multivariateGaussian_one_sub_vecMulVec`: for a unit vector
  `u`, the squared norm under `N(0, I - u uᵀ)` is chi-squared with `k - 1` degrees of freedom;
* `ProbabilityTheory.HasLaw.quadForm_inv_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.quadForm_pseudoInverse_multivariateGaussian`: the first two laws for
  a random vector `X` on any probability space, each with the hypotheses of its measure-level
  counterpart (law `N(m, S)` with positive-definite `S` for the first; centred law `N(0, S)`
  with positive-semidefinite `S` for the second).

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Lemma 17.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over the reals, the coordinate quadratic form `xᵀ A x` is the inner product `⟪x, A x⟫` on
Euclidean space. -/
private theorem dotProduct_mulVec_eq_inner (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x) = ⟪x, A.toEuclideanLin x⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]

/-- **Gaussian quadratic form in the inverse covariance.** For positive-definite `S`, the
quadratic form `xᵀ S⁻¹ x` under `N(m, S)` has the noncentral chi-squared law with `card ι`
degrees of freedom and noncentrality `mᵀ S⁻¹ m`. -/
@[simp]
theorem map_quadForm_inv_multivariateGaussian (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (hS : S.PosDef) :
    (multivariateGaussian m S).map (fun x ↦ WithLp.ofLp x ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp x)) =
      noncentralChiSquaredMeasure (Fintype.card ι)
        (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal := by
  have hq (x : EuclideanSpace ℝ ι) :
      WithLp.ofLp x ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp x) = ‖(CFC.sqrt S)⁻¹.toEuclideanLin x + 0‖ ^ 2 := by
    rw [add_zero, dotProduct_mulVec_eq_inner]
    simpa using (hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt x).symm
  have hnc : ‖(CFC.sqrt S)⁻¹.toEuclideanLin m + 0‖₊ ^ 2 =
      (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal := by
    rw [hq m, ← coe_nnNorm, ← NNReal.coe_pow, Real.toNNReal_coe]
  calc (multivariateGaussian m S).map (fun x ↦ WithLp.ofLp x ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp x))
      _ = ((multivariateGaussian m S).map fun x ↦ (CFC.sqrt S)⁻¹.toEuclideanLin x + 0).map
            fun y ↦ ‖y‖ ^ 2 := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        exact congrArg (Measure.map · _) (funext hq)
      _ = (multivariateGaussian ((CFC.sqrt S)⁻¹.toEuclideanLin m + 0) 1).map fun y ↦ ‖y‖ ^ 2 := by
        rw [map_affine_multivariateGaussian m hS.posSemidef (CFC.sqrt S)⁻¹ 0,
          hS.inv_sqrt_mul_mul_transpose_inv_sqrt]
      _ = noncentralChiSquaredMeasure (Fintype.card ι)
            (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal := by
        rw [map_norm_sq_multivariateGaussian_noncentral, hnc]

/-- **Gaussian quadratic form in the pseudoinverse.** Under `N(0, S)` with `S` positive
semidefinite, the quadratic form `xᵀ S⁺ x` in the Moore–Penrose inverse `S⁺` has the
chi-squared law with `rank S` degrees of freedom. Singular and zero `S` are included. -/
@[simp]
theorem map_quadForm_pseudoInverse_multivariateGaussian (S : Matrix ι ι ℝ)
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map
        (fun x ↦ WithLp.ofLp x ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp x)) =
      chiSquaredMeasure S.rank := by
  have hf : (fun x : EuclideanSpace ℝ ι ↦
        WithLp.ofLp x ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp x)) ∘
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) =
      fun z ↦ ‖(LinearMap.range S.toEuclideanLin).starProjection z‖ ^ 2 := by
    funext z
    calc WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) ⬝ᵥ
          (S.covariancePseudoInverse *ᵥ
            WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z))
        _ = ⟪z, (S.covariancePseudoInverse * S).toEuclideanLin z⟫ := by
          rw [dotProduct_mulVec_eq_inner, Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin,
            Matrix.sqrt_mul_covariancePseudoInverse_mul_sqrt]
        _ = ⟪(LinearMap.range S.toEuclideanLin).starProjection z, z⟫ := by
          rw [Matrix.toEuclideanLin_covariancePseudoInverse_mul hS, ContinuousLinearMap.coe_coe,
            real_inner_comm]
        _ = ‖(LinearMap.range S.toEuclideanLin).starProjection z‖ ^ 2 := by
          simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe]
            using (LinearMap.range S.toEuclideanLin).re_inner_starProjection_eq_normSq z
  set q : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ WithLp.ofLp x ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp x)
  calc (multivariateGaussian 0 S).map q
      _ = ((stdGaussian (EuclideanSpace ℝ ι)).map
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))).map q := by
        rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
      _ = (stdGaussian (EuclideanSpace ℝ ι)).map
            fun z ↦ ‖(LinearMap.range S.toEuclideanLin).starProjection z‖ ^ 2 := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), hf]
      _ = chiSquaredMeasure S.rank := by
        rw [Submodule.map_norm_sq_starProjection_stdGaussian,
          Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- **Squared norm of a centred Gaussian vector.** Under `N(0, S)` with `S` positive
semidefinite, `‖x‖²` has the law of `∑ j, λ j * Z j ^ 2`, where `λ` are the eigenvalues of `S`
and the `Z j` are independent standard normal variables. -/
theorem map_norm_sq_multivariateGaussian_eq_map_sum_eigenvalues_mul_sq {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x ↦ ‖x‖ ^ 2) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun z ↦ ∑ j, hS.isHermitian.eigenvalues j * z j ^ 2) := by
  have hB := hS.isHermitian
  set b := hB.eigenvectorBasis
  calc (multivariateGaussian 0 S).map (fun x ↦ ‖x‖ ^ 2)
      _ = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
            (fun z ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (∑ j, z j • b j)‖ ^ 2) := by
        rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
          stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        simp only [Function.comp_def]
      _ = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
            (fun z ↦ ∑ j, hB.eigenvalues j * z j ^ 2) :=
        congrArg (Measure.map · _) (funext fun z ↦ by
          have h := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S 1 (∑ j, z j • b j)
          rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg,
            hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis] at h
          simpa [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using h)

/-- A centred Gaussian law whose covariance quadratic form is `‖P x‖²`, for the orthogonal
projection `P` onto a subspace `K`, is the image of the standard Gaussian under `P`. -/
theorem multivariateGaussian_zero_eq_map_starProjection_stdGaussian {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hSK : ∀ x, WithLp.ofLp x ⬝ᵥ (S *ᵥ WithLp.ofLp x) = ‖K.starProjection x‖ ^ 2) :
    multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map K.starProjection := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Submodule.inner_starProjection_left_eq_right]
  rw [← charFun_apply, charFun_stdGaussian, hSK]
  simp [neg_div]

/-- **Gaussian vectors with projection covariance.** Under `N(0, S)` with `S` positive
semidefinite and covariance quadratic form `xᵀ S x = ‖P x‖²` for the orthogonal projection `P`
onto a subspace `K`, the squared norm `‖x‖²` has the chi-squared law with `dim K` degrees of
freedom. -/
theorem map_norm_sq_multivariateGaussian_of_dotProduct_mulVec_eq {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hSK : ∀ x, WithLp.ofLp x ⬝ᵥ (S *ᵥ WithLp.ofLp x) = ‖K.starProjection x‖ ^ 2) :
    (multivariateGaussian 0 S).map (fun x ↦ ‖x‖ ^ 2) =
      chiSquaredMeasure (Module.finrank ℝ K) := by
  rw [multivariateGaussian_zero_eq_map_starProjection_stdGaussian hS K hSK,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Submodule.map_norm_sq_starProjection_stdGaussian K

/-- For a unit vector `u`, under the Gaussian law `N(0, I - u uᵀ)`, whose covariance is the
orthogonal projection onto `u⊥`, the squared norm has the chi-squared law with `k - 1` degrees
of freedom, where `k` is the dimension. -/
theorem map_norm_sq_multivariateGaussian_one_sub_vecMulVec {u : EuclideanSpace ℝ ι}
    (hu : ‖u‖ = 1) :
    (multivariateGaussian 0 (1 - Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u))).map
        (fun x ↦ ‖x‖ ^ 2) = chiSquaredMeasure (Fintype.card ι - 1 : ℕ) := by
  set K : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ u)ᗮ
  have hK (x : EuclideanSpace ℝ ι) : ‖K.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, hu,
      @norm_sub_sq_real, norm_smul, real_inner_smul_right, hu, Real.norm_eq_abs, real_inner_comm]
    simp only [one_pow, mul_one, sq_abs, map_one]
    ring
  have hq (x : EuclideanSpace ℝ ι) : WithLp.ofLp x ⬝ᵥ
      ((1 - Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u)) *ᵥ WithLp.ofLp x) =
        ‖K.starProjection x‖ ^ 2 := by
    rw [hK, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.vecMulVec_mulVec,
      dotProduct_smul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, star_trivial, dotProduct_comm
      (WithLp.ofLp u)]
    simp only [dotProduct, sq]
  have hS : (1 - Matrix.vecMulVec (WithLp.ofLp u) (WithLp.ofLp u)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    · simpa [star_trivial] using (hq (WithLp.toLp 2 x)).symm ▸ sq_nonneg _
  have hfin : Module.finrank ℝ K = Fintype.card ι - 1 := by
    have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Subsingleton.elim u 0] at hu
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) = (Fintype.card ι - 1) + 1) := ⟨by
      have : 0 < Fintype.card ι := Fintype.card_pos
      simp only [finrank_euclideanSpace]
      omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at hu)
  rw [map_norm_sq_multivariateGaussian_of_dotProduct_mulVec_eq hS K hq, hfin]

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {X : Ω → EuclideanSpace ℝ ι}

/-- For a random vector `X` with law `N(m, S)` and positive-definite `S`, the quadratic form
`Xᵀ S⁻¹ X` has the noncentral chi-squared law with noncentrality `mᵀ S⁻¹ m`. -/
theorem HasLaw.quadForm_inv_multivariateGaussian {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosDef) :
    HasLaw (fun ω ↦ WithLp.ofLp (X ω) ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp (X ω)))
      (noncentralChiSquaredMeasure (Fintype.card ι)
        (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal) P :=
  (HasLaw.mk (by fun_prop) (map_quadForm_inv_multivariateGaussian m S hS)).fun_comp hX

/-- For a random vector `X` with law `N(0, S)` and positive-semidefinite `S`, the quadratic
form `Xᵀ S⁺ X` in the Moore–Penrose inverse has the chi-squared law with `rank S` degrees of
freedom. -/
theorem HasLaw.quadForm_pseudoInverse_multivariateGaussian {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.ofLp (X ω) ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp (X ω)))
      (chiSquaredMeasure S.rank) P :=
  (HasLaw.mk (by fun_prop) (map_quadForm_pseudoInverse_multivariateGaussian S hS)).fun_comp hX

end ProbabilityTheory
