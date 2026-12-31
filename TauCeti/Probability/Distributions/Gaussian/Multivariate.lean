/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.CrossCovariance
public import TauCeti.Probability.Moments.CenteredCovariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Function.RankOne
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The covariance matrix of a multivariate Gaussian

This file identifies the generic covariance matrix from
`TauCeti.Probability.Moments.Covariance.Basic` with the covariance parameter of Mathlib's
multivariate Gaussian, and records the centred multivariate Gaussian as the image of the standard
Gaussian under the square root of its matrix parameter. It also records measurability of Gaussian
laws with covariance scaled by a precision parameter, covariance under matrix-valued linear maps
and characterizes independence of complementary coordinate blocks.

`gaussianProjectiveFamily` extends the Gaussian projective family used in Mathlib's Brownian
motion construction to arbitrary mean functions and positive-semidefinite covariance kernels.
Its projectivity argument is adapted from `MSSS/RandomFields/Basic.lean` in
`https://github.com/bjbraams/lean-MSSS`. This family supplies finite-dimensional laws for
Kolmogorov extension.

## Main results

* `TauCeti.Probability.covMatrix_multivariateGaussian` recovers the covariance parameter of a
  multivariate
  Gaussian law.
* `TauCeti.Probability.integral_norm_sub_sq_multivariateGaussian` and
  `TauCeti.Probability.lintegral_ofReal_norm_sub_sq_multivariateGaussian`: `E‖X - m‖² = tr S` for
  a positive-semidefinite covariance parameter `S`, as a Bochner and as a lower Lebesgue integral.
* `TauCeti.Probability.integral_rankOne_sub_multivariateGaussian`: the integral of
  `(x - m) ⊗ (x - m)` against `N(m, S)` is the operator of `S`.
* `TauCeti.Probability.integral_norm_sq_conv_multivariateGaussian_smul_one`: along the heat flow
  `μ ∗ N(0, t • 1)` the second moment is `∫ ‖x‖² dμ + t d`.
* `TauCeti.Probability.integrable_sub_mul_apply_of_memLp`: under a Gaussian law, a shifted
  coordinate `x i - θ i`, for any `θ`, times a coordinate of an `L²` vector field is integrable.
* `TauCeti.Probability.ae_eval_ne_multivariateGaussian`: a coordinate of a multivariate Gaussian
  vector with nonzero variance almost surely avoids any given value, and
  `TauCeti.Probability.ae_inner_ne_multivariateGaussian` does the same for a linear functional.
* `TauCeti.Probability.eq_multivariateGaussian_covMatrix` writes every Gaussian measure on a
  Euclidean space as the multivariate Gaussian with its mean and covariance matrix.
* `TauCeti.Probability.integral_of_hasLaw_multivariateGaussian` gives the Bochner mean of a
  random variable with a multivariate Gaussian law.
* `TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal` and
  `TauCeti.Probability.measurePreserving_ofLp_stdGaussian`: the coordinate maps between `ι → ℝ` and
  `EuclideanSpace ℝ ι` preserve the standard Gaussian laws.
  `TauCeti.Probability.measurePreserving_toLp_prod_gaussianReal` is the planar version for pairs.
* `TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt` writes the centred law as
  an image
  of the standard Gaussian.
* `TauCeti.Probability.multivariateGaussian_zero_right` identifies the zero-covariance law with
  the point mass at its mean.
* `TauCeti.Probability.multivariateGaussian_eq_dirac_iff` shows that this is the only
  positive-semidefinite Gaussian law equal to that point mass, and
  `TauCeti.Probability.multivariateGaussian_neg_right` that negated positive-semidefinite
  parameters give it too.
* `TauCeti.Probability.charFun_multivariateGaussian_smul_one` gives the characteristic function
  of the isotropic law `multivariateGaussian a (u • 1)`.
* `TauCeti.Probability.measurable_multivariateGaussian_inv_smul` shows that the family
  `τ ↦ N(m, τ⁻¹ • S)` is measurable in the precision `τ`.
* `TauCeti.Probability.measurable_multivariateGaussian_prodMk_left_apply` shows that the Gaussian
  law with measurable mean and covariance-parameter families, evaluated on a section of a
  measurable set, is measurable in the parameter.
* `TauCeti.Probability.covariance_inner_matrix_multivariateGaussian` computes covariance after two
  matrix
  maps.
* `TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff` characterizes independence of
  two
  complementary coordinate blocks.
* `TauCeti.Probability.covariance_inner_stdGaussian`,
  `ProbabilityTheory.HasLaw.covariance_inner_map_smul_stdGaussian`: inner-product covariance under
  `stdGaussian E` and its scaled pushforwards.
* `ProbabilityTheory.HasLaw.covariance_inner_multivariateGaussian`: the inner-product projections
  of a random vector with law `N(m, S)` have covariance `⟪a, S b⟫`;
  `ProbabilityTheory.HasGaussianLaw.hasLaw_multivariateGaussian` is the converse for a random
  vector with a Gaussian law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*}

/-- The finite-dimensional Gaussian laws with mean `m` and covariance parameter `C`, on ordinary
function spaces so that they can be used in Kolmogorov extension. -/
def gaussianProjectiveFamily {T : Type*} [DecidableEq T] (m : T → ℝ) (C : T → T → ℝ)
    (I : Finset T) : Measure (I → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 (I.restrict m))
    ((Matrix.of C).submatrix Subtype.val Subtype.val)).map (EuclideanSpace.equiv I ℝ)

/-- The Gaussian family at a finite index set is the pushforward of the corresponding
multivariate Gaussian by the coordinate equivalence. -/
theorem gaussianProjectiveFamily_def {T : Type*} [DecidableEq T] (m : T → ℝ)
    (C : T → T → ℝ) (I : Finset T) :
    gaussianProjectiveFamily m C I =
      (multivariateGaussian (WithLp.toLp 2 (I.restrict m))
        ((Matrix.of C).submatrix Subtype.val Subtype.val)).map (EuclideanSpace.equiv I ℝ) := (rfl)

instance {T : Type*} [DecidableEq T] (m : T → ℝ) (C : T → T → ℝ) (I : Finset T) :
    IsProbabilityMeasure (gaussianProjectiveFamily m C I) := by
  unfold gaussianProjectiveFamily
  infer_instance

instance {T : Type*} [DecidableEq T] (m : T → ℝ) (C : T → T → ℝ) (I : Finset T) :
    IsGaussian (gaussianProjectiveFamily m C I) := by
  rw [gaussianProjectiveFamily_def]
  exact isGaussian_map_equiv (EuclideanSpace.equiv I ℝ)

/-- Converting a finite Gaussian family to Euclidean space gives the multivariate Gaussian
with the restricted mean and covariance parameter. -/
theorem measurePreserving_toLp_gaussianProjectiveFamily {T : Type*} [DecidableEq T]
    (m : T → ℝ) (C : T → T → ℝ) (I : Finset T) :
    MeasurePreserving (WithLp.toLp 2) (gaussianProjectiveFamily m C I)
      (multivariateGaussian (WithLp.toLp 2 (I.restrict m))
        ((Matrix.of C).submatrix Subtype.val Subtype.val)) := by
  rw [gaussianProjectiveFamily_def]
  -- The inverse coordinate equivalence is precisely toLp.
  exact MeasurableEquiv.measurePreserving_symm _
    (EuclideanSpace.equiv I ℝ).toHomeomorph.toMeasurableEquiv

/-- Coordinate covariances of a finite Gaussian family recover the positive-semidefinite
covariance kernel. -/
@[simp]
theorem covariance_eval_gaussianProjectiveFamily {T : Type*} [DecidableEq T]
    (m : T → ℝ) {C : T → T → ℝ} (hC : (Matrix.of C).PosSemidef)
    {I : Finset T} (i j : I) :
    cov[fun x ↦ x i, fun x ↦ x j; gaussianProjectiveFamily m C I] = C i j := by
  have h := (measurePreserving_toLp_gaussianProjectiveFamily m C I).hasLaw.covariance_fun_comp
    (f := fun x ↦ x i) (g := fun x ↦ x j) (by fun_prop) (by fun_prop)
  rw [h, covariance_eval_multivariateGaussian (hC.submatrix Subtype.val)]
  rfl

/-- The finite-dimensional Gaussian laws from a positive-semidefinite covariance kernel are
consistent under restriction to smaller finite index sets. -/
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily {T : Type*} [DecidableEq T]
    (m : T → ℝ) {C : T → T → ℝ} (hC : (Matrix.of C).PosSemidef) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) (gaussianProjectiveFamily m C) := by
  intro I J hJI
  have hrestrict := measurePreserving_restrict₂_multivariateGaussian
    (μ := WithLp.toLp 2 (I.restrict m)) (hC.submatrix (fun i : I ↦ i.val)) hJI
  -- Restricting before or after removing the Euclidean-space wrapper gives the same coordinates.
  have hcomp : Finset.restrict₂ (π := fun _ : T ↦ ℝ) hJI ∘ EuclideanSpace.equiv I ℝ =
      EuclideanSpace.equiv J ℝ ∘ EuclideanSpace.restrict₂ hJI := rfl
  have hI : Measurable (EuclideanSpace.equiv I ℝ) :=
    (EuclideanSpace.equiv I ℝ).continuous.measurable
  have hJ : Measurable (EuclideanSpace.equiv J ℝ) :=
    (EuclideanSpace.equiv J ℝ).continuous.measurable
  have hmeas : Measurable (Finset.restrict₂ (π := fun _ : T ↦ ℝ) hJI) :=
    Finset.measurable_restrict₂ hJI
  simp only [gaussianProjectiveFamily_def]
  rw [Measure.map_map hmeas hI, hcomp, ← Measure.map_map hJ hrestrict.measurable,
    hrestrict.map_eq]
  -- Restricting the mean and taking a submatrix simply restrict m and C to J.
  rfl

/-- The covariance matrix of a positive-semidefinite multivariate Gaussian is its covariance
parameter. -/
@[simp]
theorem covMatrix_multivariateGaussian [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    covMatrix (multivariateGaussian m S) = S := by
  classical
  ext i j
  simpa only [covMatrix_apply] using covariance_eval_multivariateGaussian hS i j

/-- The mean squared distance of a multivariate Gaussian law from its mean is the trace of its
positive-semidefinite covariance parameter: `E‖X - m‖² = tr S`. -/
@[simp]
theorem integral_norm_sub_sq_multivariateGaussian [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - m‖ ^ 2 ∂multivariateGaussian m S = S.trace := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
    IsGaussian.memLp_two_id m, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian m hS, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]

/-- The covariance operator of a multivariate Gaussian: the integral of the rank-one operator
`(x - m) ⊗ (x - m)`, that is `w ↦ ⟪x - m, w⟫ • (x - m)`, against `N(m, S)` with `S` positive
semidefinite is the operator of `S` on Euclidean space. -/
theorem integral_rankOne_sub_multivariateGaussian [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x, InnerProductSpace.rankOne ℝ (x - m) (x - m) ∂multivariateGaussian m S =
      Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
  have hL2 : MemLp id 2 (multivariateGaussian m S) := IsGaussian.memLp_id _ 2 (by simp)
  have h := integral_rankOne_sub_integral _ hL2
  simp only [id, integral_id_multivariateGaussian] at h
  rw [h]
  ext1 w
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_centeredCovariance_id_eq_covarianceBilin,
    covarianceBilin_multivariateGaussian hS, ← ContinuousLinearMap.coe_coe,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
  -- The covariance parameter is symmetric.
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, hS.1.eq]

/-- Along the heat flow the second moment grows linearly: for a probability measure `μ` with a
finite second moment and `t ≥ 0`, the second moment of `μ ∗ N(0, t • 1)`, the law of `X + √t Z`
for `X ∼ μ` and an independent standard Gaussian `Z`, is `∫ ‖x‖² dμ + t d`. -/
theorem integral_norm_sq_conv_multivariateGaussian_smul_one [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ z, ‖z‖ ^ 2 ∂(μ ∗ multivariateGaussian 0 (t • (1 : Matrix ι ι ℝ))) =
      ∫ x, ‖x‖ ^ 2 ∂μ + t * Fintype.card ι := by
  have h := integral_norm_sub_sq_multivariateGaussian (Matrix.PosSemidef.one.smul ht)
    (0 : EuclideanSpace ℝ ι)
  simp only [sub_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at h
  rw [Measure.integral_norm_sq_conv hμ IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
    inner_zero_right, mul_zero, add_zero, h]

/-- The mean squared distance of a multivariate Gaussian law from its mean, as a lower Lebesgue
integral: `E‖X - m‖² = tr S` for a positive-semidefinite covariance parameter `S`. -/
theorem lintegral_ofReal_norm_sub_sq_multivariateGaussian [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) :
    ∫⁻ x, ENNReal.ofReal (‖x - m‖ ^ 2) ∂multivariateGaussian m S = ENNReal.ofReal S.trace := by
  have hint : Integrable (fun x ↦ ‖x - m‖ ^ 2) (multivariateGaussian m S) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1
      (IsGaussian.memLp_two_id.sub (memLp_const m))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    integral_norm_sub_sq_multivariateGaussian hS]

/-- Under a Gaussian law on `EuclideanSpace ℝ ι`, the product of a shifted coordinate
`x i - θ i`, for any `θ`, with the coordinate `g x i` of an `L²` vector field `g` is
integrable. -/
theorem integrable_sub_mul_apply_of_memLp [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsGaussian μ]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : MemLp g 2 μ) (θ : EuclideanSpace ℝ ι)
    (i : ι) : Integrable (fun x ↦ (x i - θ i) * g x i) μ :=
  ((IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)).sub (memLp_const _)).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg)

/-- A Gaussian measure on a finite-dimensional Euclidean space is the multivariate Gaussian with
its own mean and covariance matrix. No nondegeneracy is required. -/
theorem eq_multivariateGaussian_covMatrix [Fintype ι] [DecidableEq ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsGaussian ν] :
    ν = multivariateGaussian (∫ x, x ∂ν) (covMatrix ν) := by
  apply IsGaussian.ext
  · simp
  · ext x y
    rw [covarianceBilin_multivariateGaussian (posSemidef_covMatrix ν IsGaussian.memLp_two_id),
      covarianceBilin_eq_covMatrix ν IsGaussian.memLp_two_id]
    simp [PiLp.inner_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm]

/-- Each coordinate of a multivariate Gaussian has as mean the corresponding coordinate of the
mean parameter. No hypothesis on the covariance parameter is needed. -/
@[simp]
theorem integral_eval_multivariateGaussian [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (i : ι) : ∫ x, x i ∂multivariateGaussian m S = m i := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian m S))

/-- A linear functional `⟪t, x⟫` of a multivariate Gaussian vector with nonzero variance
`t ⬝ᵥ S *ᵥ t` almost surely avoids any given value. -/
theorem ae_inner_ne_multivariateGaussian [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) {t : EuclideanSpace ℝ ι}
    (ht : t ⬝ᵥ S *ᵥ t ≠ 0) (c : ℝ) : ∀ᵐ x ∂multivariateGaussian m S, ⟪t, x⟫ ≠ c := by
  have h0 : 0 ≤ t ⬝ᵥ S *ᵥ t := by simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg t
  have := nullSingletonClass_gaussianReal (μ := ⟪t, m⟫) (v := (t ⬝ᵥ S *ᵥ t).toNNReal)
    (by simpa using h0.lt_of_ne' ht)
  exact (measurePreserving_inner_multivariateGaussian hS t).quasiMeasurePreserving.ae
    (Measure.ae_ne _ c)

/-- A coordinate of a multivariate Gaussian vector with nonzero variance almost surely avoids
any given value. -/
theorem ae_eval_ne_multivariateGaussian [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) {i : ι} (hi : S i i ≠ 0)
    (c : ℝ) : ∀ᵐ x ∂multivariateGaussian m S, x i ≠ c := by
  simpa [EuclideanSpace.inner_single_left] using
    ae_inner_ne_multivariateGaussian hS m (t := EuclideanSpace.single i 1)
    (by simpa using hi) c

/-- Each coordinate of a finite Gaussian family has the prescribed mean, without any
hypothesis on the covariance parameter. -/
@[simp]
theorem integral_eval_gaussianProjectiveFamily {T : Type*} [DecidableEq T]
    (m : T → ℝ) (C : T → T → ℝ) {I : Finset T} (i : I) :
    ∫ x, x i ∂gaussianProjectiveFamily m C I = m i := by
  have h := (measurePreserving_toLp_gaussianProjectiveFamily m C I).hasLaw.integral_comp
    (f := fun x ↦ x i) (by fun_prop)
  simpa only [integral_eval_multivariateGaussian, Function.comp_def, WithLp.ofLp_toLp,
    Finset.restrict_def] using h

/-- The Bochner mean of a random variable with a multivariate Gaussian law is its Gaussian mean. -/
theorem integral_of_hasLaw_multivariateGaussian [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hX : HasLaw X (multivariateGaussian m S) P) :
    ∫ ω, X ω ∂P = m := by
  rw [hX.integral_eq, integral_id_multivariateGaussian]

/-- The coordinate identification `WithLp.toLp 2` carries the product of standard real Gaussians
to the standard Gaussian law on `EuclideanSpace ℝ ι`. -/
theorem measurePreserving_toLp_pi_gaussianReal [Fintype ι] :
    MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

/-- The coordinate map `WithLp.ofLp` carries the standard Gaussian law on `EuclideanSpace ℝ ι` to
the product of standard real Gaussians. -/
theorem measurePreserving_ofLp_stdGaussian [Fintype ι] :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  measurePreserving_toLp_pi_gaussianReal.symm (MeasurableEquiv.toLp 2 (ι → ℝ))

/-- Sending a pair of independent standard normal variables to its Euclidean coordinate
vector gives the standard Gaussian in the plane. -/
theorem measurePreserving_toLp_prod_gaussianReal :
    MeasurePreserving (fun p : ℝ × ℝ ↦ !₂[p.1, p.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (stdGaussian _) := by
  have hp := (measurePreserving_toLp_pi_gaussianReal (ι := Fin 2)).comp
    ((measurePreserving_finTwoArrow (gaussianReal 0 1)).symm MeasurableEquiv.finTwoArrow)
  convert hp using 1
  funext p
  ext i
  fin_cases i <;> simp

/-- A multivariate Gaussian is the affine image of independent standard real Gaussians
under the square root of its covariance parameter. This includes singular and invalid parameters. -/
theorem multivariateGaussian_eq_map_pi [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussian m S =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun y ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
          ((EuclideanSpace.equiv ι ℝ).symm y)) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, PiLp.continuousLinearEquiv_symm_apply]

/-- A centred multivariate Gaussian law is the image of the standard Gaussian under the square
root of its matrix parameter. No hypothesis on that parameter is needed. -/
theorem multivariateGaussian_zero_eq_map_stdGaussian_sqrt [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    multivariateGaussian 0 S =
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) := by
  simp [multivariateGaussian]

/-- A multivariate Gaussian with zero covariance is the point mass at its mean. -/
@[simp]
theorem multivariateGaussian_zero_right [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m (0 : Matrix ι ι ℝ) = Measure.dirac m := by
  simp [multivariateGaussian]

/-- A positive-semidefinite multivariate Gaussian is the point mass at its mean exactly when its
covariance parameter vanishes. -/
theorem multivariateGaussian_eq_dirac_iff [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m S = Measure.dirac m ↔ S = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ multivariateGaussian_zero_right m⟩
  rw [← covMatrix_multivariateGaussian m hS, h, ← multivariateGaussian_zero_right m,
    covMatrix_multivariateGaussian m Matrix.PosSemidef.zero]

/-- A multivariate Gaussian whose covariance parameter is the negative of a positive-semidefinite
matrix is the point mass at its mean: either the parameter is not positive semidefinite, or both
it and its negative are, and then it vanishes. -/
theorem multivariateGaussian_neg_right [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m (-S) = Measure.dirac m := by
  by_cases hS' : (-S).PosSemidef
  · rw [le_antisymm (neg_nonneg.1 hS'.nonneg) hS.nonneg, neg_zero,
      multivariateGaussian_zero_right]
  · exact multivariateGaussian_of_not_posSemidef m hS'

/-- The characteristic function of the isotropic Gaussian law `multivariateGaussian a (u • 1)`. -/
theorem charFun_multivariateGaussian_smul_one [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) {u : ℝ} (hu : 0 ≤ u) (x : EuclideanSpace ℝ ι) :
    charFun (multivariateGaussian a (u • 1)) x =
      Complex.exp (⟪x, a⟫ * Complex.I - u * ‖x‖ ^ 2 / 2) := by
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hu)]
  have hx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  simp [Matrix.smul_mulVec, hx]

/-- The Gaussian family `τ ↦ N(m, τ⁻¹ • S)` is measurable in the precision `τ`. -/
theorem measurable_multivariateGaussian_inv_smul [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable fun τ : ℝ => multivariateGaussian m (τ⁻¹ • S) :=
  measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))

/-- For measurable mean and covariance-parameter families `m` and `S` on a measurable space `Y` and
a measurable map `g : Y → X`, the law `multivariateGaussian (m y) (S y)`, evaluated on the section
at `g y` of a measurable set `A ⊆ X × EuclideanSpace ℝ ι`, is measurable in `y`. The parameter
`S y` need not be positive semidefinite: where it is not, the law is the point mass at `m y`. -/
theorem measurable_multivariateGaussian_prodMk_left_apply [Fintype ι] [DecidableEq ι]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Y → EuclideanSpace ℝ ι}
    {S : Y → Matrix ι ι ℝ} {g : Y → X} (hm : Measurable m) (hS : Measurable S) (hg : Measurable g)
    {A : Set (X × EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    Measurable fun y : Y => multivariateGaussian (m y) (S y) (Prod.mk (g y) ⁻¹' A) := by
  -- The law with mean `m y` and covariance parameter `S y` is a Markov kernel in `y`.
  let η : Kernel Y (EuclideanSpace ℝ ι) :=
    ⟨fun y => multivariateGaussian (m y) (S y),
      measurable_multivariateGaussian.comp (hm.prodMk hS)⟩
  have : IsMarkovKernel η := ⟨fun y => inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (m y) (S y)))⟩
  -- The section of `{q | (g q.1, q.2) ∈ A}` at `y` is by definition the section of `A` at `g y`.
  exact Kernel.measurable_kernel_prodMk_left (κ := η)
    (t := {q : Y × EuclideanSpace ℝ ι | (g q.1, q.2) ∈ A})
    (hA.preimage ((hg.comp measurable_fst).prodMk measurable_snd))

/-- The covariance of scalar inner-product projections after two matrix-valued linear maps of a
multivariate Gaussian. -/
theorem covariance_inner_matrix_multivariateGaussian
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ]
    (m : EuclideanSpace ℝ γ) {S : Matrix γ γ ℝ} (hS : S.PosSemidef)
    (L : Matrix α γ ℝ) (K : Matrix β γ ℝ) (x : EuclideanSpace ℝ α)
    (y : EuclideanSpace ℝ β) :
    cov[fun z => ⟪x, L.toEuclideanLin z⟫, fun z => ⟪y, K.toEuclideanLin z⟫;
      multivariateGaussian m S] =
      x.ofLp ⬝ᵥ (L * S * K.transpose).mulVec y.ofLp := by
  classical
  have hL : (fun z => ⟪x, L.toEuclideanLin z⟫) =
      fun z => ⟪L.transpose.toEuclideanLin x, z⟫ := by
    funext z
    symm
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial L,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hK : (fun z => ⟪y, K.toEuclideanLin z⟫) =
      fun z => ⟪K.transpose.toEuclideanLin y, z⟫ := by
    funext z
    symm
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial K,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hL, hK, ← covarianceBilin_apply_eq_cov,
    covarianceBilin_multivariateGaussian hS]
  · have hLapply : (L.transpose.toEuclideanLin x).ofLp = L.transpose.mulVec x.ofLp := by
      simpa only [Matrix.mulVecLin_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) L.transpose x
    have hKapply : (K.transpose.toEuclideanLin y).ofLp = K.transpose.mulVec y.ofLp := by
      simpa only [Matrix.mulVecLin_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) K.transpose y
    rw [hLapply, hKapply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc
      L.transpose.mulVec x.ofLp ⬝ᵥ S.mulVec (K.transpose.mulVec y.ofLp) =
          Matrix.vecMul x.ofLp L ⬝ᵥ S.mulVec (K.transpose.mulVec y.ofLp) := by
        rw [Matrix.mulVec_transpose]
      _ = x.ofLp ⬝ᵥ L.mulVec (S.mulVec (K.transpose.mulVec y.ofLp)) :=
        (Matrix.dotProduct_mulVec x.ofLp L
          (S.mulVec (K.transpose.mulVec y.ofLp))).symm
  · exact IsGaussian.memLp_two_id

/-- The pair of coordinate blocks of a multivariate Gaussian has a Gaussian law. -/
private lemma hasGaussianLaw_sumEquivProd_multivariateGaussian
    {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    HasGaussianLaw
      (fun x => ((EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd x).2))
      (multivariateGaussian m S) := by
  refine ⟨by fun_prop, ?_⟩
  -- Match the map field in the definition of `HasGaussianLaw`.
  change IsGaussian ((multivariateGaussian m S).map
    (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (ι ⊕ κ) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
  infer_instance

/-- Independent coordinate blocks of a multivariate Gaussian have vanishing cross-covariance
block. -/
private lemma submatrix_eq_zero_of_indepFun_sumEquivProd_multivariateGaussian
    {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (h : IndepFun (fun x => (EuclideanSpace.sumEquivProd x).1)
        (fun x => (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m S)) :
    S.submatrix Sum.inl Sum.inr = 0 := by
  have hpair := hasGaussianLaw_sumEquivProd_multivariateGaussian m S
  ext i j
  have hmeasurable_i : Measurable (fun x : EuclideanSpace ℝ ι => x.ofLp i) := by fun_prop
  have hmeasurable_j : Measurable (fun x : EuclideanSpace ℝ κ => x.ofLp j) := by fun_prop
  have hind := h.comp hmeasurable_i hmeasurable_j
  have hi := hpair.fst.map_fun (EuclideanSpace.proj i)
  have hj := hpair.snd.map_fun (EuclideanSpace.proj j)
  have hmemi : MemLp
      ((fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘
        fun x => (EuclideanSpace.sumEquivProd x).1) 2
      (multivariateGaussian m S) := by
    convert hi.memLp_two using 1
    funext x
    rfl
  have hmemj : MemLp
      ((fun x : EuclideanSpace ℝ κ => x.ofLp j) ∘
        fun x => (EuclideanSpace.sumEquivProd x).2) 2
      (multivariateGaussian m S) := by
    convert hj.memLp_two using 1
    funext x
    rfl
  have hcov := hind.covariance_eq_zero hmemi hmemj
  have hentry := covariance_eval_multivariateGaussian (μ := m) hS (Sum.inl i) (Sum.inr j)
  -- Unfold the submatrix entry selected by extensionality.
  change S (Sum.inl i) (Sum.inr j) = 0
  rw [← hentry]
  have hfst : (fun x : EuclideanSpace ℝ (ι ⊕ κ) => x.ofLp (Sum.inl i)) =
      (fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘
        fun x => (EuclideanSpace.sumEquivProd x).1 := by
    funext x
    rfl
  have hsnd : (fun x : EuclideanSpace ℝ (ι ⊕ κ) => x.ofLp (Sum.inr j)) =
      (fun x : EuclideanSpace ℝ κ => x.ofLp j) ∘
        fun x => (EuclideanSpace.sumEquivProd x).2 := by
    funext x
    rfl
  rw [hfst, hsnd]
  exact hcov

/-- Vanishing cross-covariance block makes the coordinate blocks of a multivariate Gaussian
independent. -/
private lemma indepFun_sumEquivProd_multivariateGaussian_of_submatrix_eq_zero
    {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hzero : S.submatrix Sum.inl Sum.inr = 0) :
    IndepFun (fun x => (EuclideanSpace.sumEquivProd x).1)
        (fun x => (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m S) := by
  have hpair := hasGaussianLaw_sumEquivProd_multivariateGaussian m S
  have hpair_eval : HasGaussianLaw
      (fun x => ((EuclideanSpace.sumEquivProd x).1.ofLp,
        (EuclideanSpace.sumEquivProd x).2.ofLp)) (multivariateGaussian m S) :=
    hpair.map_equiv_fun
      ((EuclideanSpace.equiv ι ℝ).prodCongr (EuclideanSpace.equiv κ ℝ))
  have hind_eval := hpair_eval.indepFun_of_covariance_eval fun i j => by
    have hentry := covariance_eval_multivariateGaussian (μ := m) hS (Sum.inl i) (Sum.inr j)
    -- The coordinate functions from `map_equiv_fun` reduce through `sumEquivProd` and
    -- `EuclideanSpace.equiv` only definitionally; there is no named rewrite lemma exposing them.
    change cov[fun x => x.ofLp (Sum.inl i), fun x => x.ofLp (Sum.inr j);
      multivariateGaussian m S] = 0
    rw [hentry]
    exact congrFun (congrFun hzero i) j
  convert hind_eval.comp (by fun_prop : Measurable (EuclideanSpace.equiv ι ℝ).symm)
    (by fun_prop : Measurable (EuclideanSpace.equiv κ ℝ).symm) using 1 <;> ext x i <;> rfl

/-- The two complementary coordinate blocks of a multivariate Gaussian with positive-semidefinite
covariance are independent exactly when their cross-covariance block vanishes. -/
theorem indepFun_sumEquivProd_multivariateGaussian_iff
    {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS : S.PosSemidef) :
    IndepFun (fun x => (EuclideanSpace.sumEquivProd x).1)
        (fun x => (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m S) ↔
      S.submatrix Sum.inl Sum.inr = 0 :=
  ⟨submatrix_eq_zero_of_indepFun_sumEquivProd_multivariateGaussian m hS,
    indepFun_sumEquivProd_multivariateGaussian_of_submatrix_eq_zero m hS⟩

/-- Under `stdGaussian E`, scalar inner-product projections have covariance `⟪u, v⟫`. -/
@[simp]
theorem covariance_inner_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E) :
    cov[fun x : E ↦ ⟪u, x⟫, fun x : E ↦ ⟪v, x⟫; stdGaussian E] = ⟪u, v⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

/-- If `Y` has law `(stdGaussian E).map (c • ·)`, its inner-product projections have covariance
`c ^ 2 * ⟪u, v⟫`. -/
theorem _root_.ProbabilityTheory.HasLaw.covariance_inner_map_smul_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Y : Ω → E} {c : ℝ} (hY : HasLaw Y ((stdGaussian E).map (fun x : E ↦ c • x)) P) (u v : E) :
    cov[fun ω ↦ ⟪u, Y ω⟫, fun ω ↦ ⟪v, Y ω⟫; P] = c ^ 2 * ⟪u, v⟫ := by
  rw [hY.covariance_fun_comp (by fun_prop) (by fun_prop),
    covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp_rw [real_inner_smul_right]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_inner_stdGaussian,
    ← mul_assoc, ← sq]

/-- If `X` has the multivariate Gaussian law `N(m, S)` with `S` positive semidefinite, its
inner-product projections have covariance `cov[⟪a, X⟫, ⟪b, X⟫] = ⟪a, S b⟫`. -/
theorem _root_.ProbabilityTheory.HasLaw.covariance_inner_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) (a b : EuclideanSpace ℝ ι) :
    cov[fun ω ↦ ⟪a, X ω⟫, fun ω ↦ ⟪b, X ω⟫; P] = ⟪a, S.toEuclideanLin b⟫ := by
  rw [hX.covariance_fun_comp (by fun_prop) (by fun_prop),
    covariance_inner_eq_inner_covMatrix _ IsGaussian.memLp_two_id,
    covMatrix_multivariateGaussian _ hS]

/-- A random vector with a Gaussian law, mean `m` and inner-product covariances
`cov[⟪a, X⟫, ⟪b, X⟫] = ⟪a, S b⟫` has law `N(m, S)`: a Gaussian law is determined by its mean and
covariance. The matrix `S` is then the covariance matrix of the law of `X`, so it is positive
semidefinite. -/
theorem _root_.ProbabilityTheory.HasGaussianLaw.hasLaw_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasGaussianLaw X P) (hm : ∫ ω, X ω ∂P = m) (hS : HasCrossCov P X X S) :
    HasLaw X (multivariateGaussian m S) P := by
  have := hX.isGaussian_map
  have hcov : covMatrix (P.map X) = S := (hS.eq_covMatrix_map hX.aemeasurable).symm
  have hmean : ∫ x, x ∂P.map X = m := by
    rw [integral_map hX.aemeasurable (by fun_prop), hm]
  refine ⟨hX.aemeasurable, ?_⟩
  rw [eq_multivariateGaussian_covMatrix (P.map X), hmean, hcov]

end TauCeti.Probability

namespace MeasureTheory

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
  {β : Ω → EuclideanSpace ℝ κ}

/-- The covariance of two square-integrable variables with a common independent linear trend
is the original covariance plus the covariance contributed by the trend. -/
theorem MemLp.covariance_dotProduct_add_dotProduct_add [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hβ : MemLp β 2 P)
    (hβX : IndepFun β X P) (hβY : IndepFun β Y P) (u v : κ → ℝ) :
    cov[fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω) + X ω, fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω) + Y ω; P] =
      cov[X, Y; P] + u ⬝ᵥ (TauCeti.covMatrix (P.map β) *ᵥ v) := by
  classical
  have hD (u : κ → ℝ) : MemLp (fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω)) 2 P := by
    simpa only [← EuclideanSpace.ofLp_dotProduct_ofLp, WithLp.ofLp_toLp] using
      hβ.const_inner (𝕜 := ℝ) (WithLp.toLp 2 u)
  have hDE {X : Ω → ℝ} (hX : MemLp X 2 P) (h : IndepFun β X P) (u : κ → ℝ) :
      cov[fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω), X; P] = 0 :=
    (h.comp (φ := fun b ↦ u ⬝ᵥ WithLp.ofLp b) (by fun_prop)
      measurable_id).covariance_eq_zero (hD u) hX
  have hDD : cov[fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω), fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω); P] =
      u ⬝ᵥ (TauCeti.covMatrix (P.map β) *ᵥ v) := by
    simpa only [← EuclideanSpace.ofLp_dotProduct_ofLp, WithLp.ofLp_toLp] using!
      TauCeti.covariance_inner_eq_inner_covMatrix_map hβ (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  -- Write the two variables as sums of functions, for bilinearity.
  change cov[(fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω)) + X, (fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω)) + Y; P] = _
  rw [covariance_add_left (hD u) hX ((hD v).add hY), covariance_add_right (hD u) (hD v) hY,
    covariance_add_right hX (hD v) hY, hDD, hDE hY hβY, covariance_comm X, hDE hX hβX]
  ring

/-- The mean of an integrable variable plus a linear trend is the sum of their means. -/
theorem Integrable.integral_dotProduct_add {X : Ω → ℝ} (hX : Integrable X P)
    (hβ : Integrable β P) (v : κ → ℝ) :
    P[fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω) + X ω] = v ⬝ᵥ WithLp.ofLp P[β] + P[X] := by
  have hv := hβ.const_inner (𝕜 := ℝ) (WithLp.toLp 2 v)
  have h := integral_add hv hX
  rw [integral_inner hβ] at h
  simpa only [← EuclideanSpace.ofLp_dotProduct_ofLp, WithLp.ofLp_toLp] using h

end MeasureTheory
