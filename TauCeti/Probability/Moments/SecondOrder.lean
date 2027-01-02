/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Trace

/-!
# Random vectors with mean zero and a covariance operator

A random vector `ε : Ω → F` in a real inner product space is *centred with covariance operator*
`S : F →ₗ[ℝ] F` (`TauCeti.IsCenteredWithCovariance ε S P`) when it is square integrable, every
coordinate `⟪u, ε⟫` has mean zero, and `∫ ⟪u, ε⟫ ⟪v, ε⟫ ∂P = ⟪u, S v⟫` for all `u`, `v`. This
is the second-order description of an error vector: it asks for no independence and no law.
White noise of variance `σ²` is the case `S = σ ^ 2 • LinearMap.id`.

For an observation `Y = μ + ε` with a fixed mean `μ`, the coordinates of `Y` then have means
`⟪u, μ⟫`, covariances `⟪u, S v⟫` and variances `⟪u, S u⟫`, and the mean of a quadratic form
is `∫ ⟪Y, A Y⟫ ∂P = tr (A S) + ⟪μ, A μ⟫`. For white noise and the orthogonal projection onto a
subspace `K` this gives `∫ ‖P_K Y‖² ∂P = σ² dim K + ‖P_K μ‖²`. The consequences for the residual
sum of squares of a linear model are in `TauCeti.Statistics.LinearModel.ResidualVariance`.

## Main definitions

* `TauCeti.IsCenteredWithCovariance ε S P`: `ε` is square integrable, centred, and has
  covariance operator `S` under `P`.

## Main results

* `TauCeti.IsCenteredWithCovariance.unique`, `TauCeti.IsCenteredWithCovariance.isPositive`: the
  covariance operator is determined by `ε`, and it is symmetric and positive semidefinite.
* `TauCeti.IsCenteredWithCovariance.integral_inner_add`,
  `TauCeti.IsCenteredWithCovariance.integral_inner_add_add_const`,
  `TauCeti.IsCenteredWithCovariance.covariance_inner_add`,
  `TauCeti.IsCenteredWithCovariance.variance_inner_add`: means, covariances and variances of the
  coordinates of `μ + ε`, and the mean of an affine function of `μ + ε`.
* `TauCeti.IsCenteredWithCovariance.of_covariance_eq`: a vector of centred coordinates with
  covariance matrix `C` has covariance operator `Matrix.toEuclideanLin C`;
  `TauCeti.IsCenteredWithCovariance.of_pairwise_covariance_eq_zero`: a vector of pairwise
  uncorrelated coordinates of mean `0` and variance `v` has covariance operator `v • id`.
* `TauCeti.IsCenteredWithCovariance.comp`: a linear image `B ε` is centred with covariance
  operator `B S B†`.
* `TauCeti.IsCenteredWithCovariance.comp_linearIsometryEquiv`: a surjective linear isometry
  preserves a covariance operator `c • id`.
* `TauCeti.isCenteredWithCovariance_iff_covarianceBilin`: agreement with Mathlib's covariance
  bilinear form `ProbabilityTheory.covarianceBilin` of the law of `ε`;
  `TauCeti.isCenteredWithCovariance_id_map_iff`: the property depends only on the law of `ε`; and
  `TauCeti.IsCenteredWithCovariance.eq_covarianceOperator`: `S` is Mathlib's
  `ProbabilityTheory.covarianceOperator` of the law of `ε`.
* `ProbabilityTheory.HasLaw.isCenteredWithCovariance_smul_stdGaussian`: `σ • Z`, for `Z` standard
  Gaussian, is white noise of variance `σ²`.
* `TauCeti.IsCenteredWithCovariance.integral_inner_apply_add`: the mean of a quadratic form,
  `∫ ⟪μ + ε, A (μ + ε)⟫ ∂P = tr (A S) + ⟪μ, A μ⟫`; and
  `TauCeti.IsCenteredWithCovariance.integral_norm_sq`: `∫ ‖ε‖² ∂P = tr S`.
* `TauCeti.IsCenteredWithCovariance.integral_norm_sq_comp_affineMap`: the mean squared norm of an
  affine image `T ε` with linear part `B` is `tr (B S B†) + ‖T 0‖²`; for `S = c • id` it is
  `c * tr (B B†) + ‖T 0‖²`
  (`TauCeti.IsCenteredWithCovariance.integral_norm_sq_comp_affineMap_of_smul_id`).
* `TauCeti.IsCenteredWithCovariance.integral_norm_starProjection_add_sq`: for white noise of
  variance `σ²`, `∫ ‖P_K (μ + ε)‖² ∂P = σ² dim K + ‖P_K μ‖²`.

## References

* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, eq. (11.96)
  for the mean of a quadratic form.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω F G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {P : Measure Ω} {ε : Ω → F} {S : F →ₗ[ℝ] F}

/-- The random vector `ε` is square integrable, has mean zero, and has covariance operator `S`
under `P`: `∫ ⟪u, ε⟫ ∂P = 0` and `∫ ⟪u, ε⟫ ⟪v, ε⟫ ∂P = ⟪u, S v⟫` for all `u`, `v`. No
independence and no law is asked for. White noise of variance `σ²` is the case
`S = σ ^ 2 • LinearMap.id`. -/
structure IsCenteredWithCovariance (ε : Ω → F) (S : F →ₗ[ℝ] F) (P : Measure Ω) : Prop where
  /-- The random vector is square integrable. -/
  memLp : MemLp ε 2 P
  /-- Every coordinate has mean zero. -/
  integral_inner : ∀ u : F, ∫ ω, ⟪u, ε ω⟫ ∂P = 0
  /-- The second moments of the coordinates are given by `S`. -/
  integral_inner_mul_inner : ∀ u v : F, ∫ ω, ⟪u, ε ω⟫ * ⟪v, ε ω⟫ ∂P = ⟪u, S v⟫

namespace IsCenteredWithCovariance

/-! ### The covariance operator -/

/-- The covariance operator of a centred random vector is determined by the random vector. -/
theorem unique {S' : F →ₗ[ℝ] F} (h : IsCenteredWithCovariance ε S P)
    (h' : IsCenteredWithCovariance ε S' P) : S = S' :=
  LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ by
    rw [← h.integral_inner_mul_inner, h'.integral_inner_mul_inner]

/-- The quadratic form of the covariance operator is the second moment of the coordinate:
`⟪u, S u⟫ = ∫ ⟪u, ε⟫² ∂P`. -/
theorem inner_apply_self (h : IsCenteredWithCovariance ε S P) (u : F) :
    ⟪u, S u⟫ = ∫ ω, ⟪u, ε ω⟫ ^ 2 ∂P := by
  simp_rw [← h.integral_inner_mul_inner, sq]

/-- The covariance operator is symmetric. -/
theorem isSymmetric (h : IsCenteredWithCovariance ε S P) : S.IsSymmetric := fun u v ↦ by
  rw [real_inner_comm, ← h.integral_inner_mul_inner, ← h.integral_inner_mul_inner]
  simp_rw [mul_comm]

/-- The covariance operator is positive semidefinite. -/
theorem isPositive (h : IsCenteredWithCovariance ε S P) : S.IsPositive :=
  (LinearMap.isPositive_iff S).2 ⟨h.isSymmetric, fun u ↦ by
    rw [real_inner_comm, h.inner_apply_self]
    exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- A random vector almost surely equal to a centred one with covariance operator `S` is centred
with covariance operator `S`. -/
theorem congr_ae {ε' : Ω → F} (h : IsCenteredWithCovariance ε S P) (hε : ε =ᵐ[P] ε') :
    IsCenteredWithCovariance ε' S P where
  memLp := h.memLp.ae_eq hε
  integral_inner u := by
    rw [← h.integral_inner u]
    exact integral_congr_ae (hε.mono fun ω hω ↦ by simp only [hω])
  integral_inner_mul_inner u v := by
    rw [← h.integral_inner_mul_inner u v]
    exact integral_congr_ae (hε.mono fun ω hω ↦ by simp only [hω])

/-! ### Coordinates of `μ + ε` -/

/-- Every coordinate of a centred random vector is square integrable. -/
theorem memLp_inner (h : IsCenteredWithCovariance ε S P) (u : F) :
    MemLp (fun ω ↦ ⟪u, ε ω⟫) 2 P :=
  h.memLp.const_inner u

/-- Every coordinate of `μ + ε` is square integrable. -/
theorem memLp_inner_add [IsFiniteMeasure P] (h : IsCenteredWithCovariance ε S P) (μ u : F) :
    MemLp (fun ω ↦ ⟪u, μ + ε ω⟫) 2 P := by
  simp_rw [inner_add_right]
  exact (memLp_const _).add (h.memLp_inner u)

/-- The coordinate `⟪u, μ + ε⟫` has mean `⟪u, μ⟫`. -/
theorem integral_inner_add [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (μ u : F) : ∫ ω, ⟪u, μ + ε ω⟫ ∂P = ⟪u, μ⟫ := by
  simp_rw [inner_add_right]
  rw [integral_add (integrable_const _) ((h.memLp_inner u).integrable one_le_two),
    h.integral_inner]
  simp

/-- The affine function `⟪u, μ + ε⟫ + t` of `μ + ε` has mean `⟪u, μ⟫ + t`. -/
theorem integral_inner_add_add_const [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (μ u : F) (t : ℝ) : ∫ ω, (⟪u, μ + ε ω⟫ + t) ∂P = ⟪u, μ⟫ + t := by
  rw [integral_add ((h.memLp_inner_add μ u).integrable one_le_two) (integrable_const t),
    h.integral_inner_add]
  simp

/-- The second moments of the coordinates of `μ + ε`:
`∫ ⟪u, μ + ε⟫ ⟪v, μ + ε⟫ ∂P = ⟪u, μ⟫ ⟪v, μ⟫ + ⟪u, S v⟫`. -/
theorem integral_inner_add_mul_inner_add [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (μ u v : F) :
    ∫ ω, ⟪u, μ + ε ω⟫ * ⟪v, μ + ε ω⟫ ∂P = ⟪u, μ⟫ * ⟪v, μ⟫ + ⟪u, S v⟫ := by
  have hu := (h.memLp_inner u).integrable one_le_two
  have hv := (h.memLp_inner v).integrable one_le_two
  have huv : Integrable (fun ω ↦ ⟪u, ε ω⟫ * ⟪v, ε ω⟫) P :=
    (h.memLp_inner u).integrable_mul (h.memLp_inner v)
  have hexp (ω : Ω) : ⟪u, μ + ε ω⟫ * ⟪v, μ + ε ω⟫ =
      ⟪u, μ⟫ * ⟪v, μ⟫ + (⟪u, μ⟫ * ⟪v, ε ω⟫ + ⟪v, μ⟫ * ⟪u, ε ω⟫) + ⟪u, ε ω⟫ * ⟪v, ε ω⟫ := by
    rw [inner_add_right, inner_add_right]
    ring
  have hlin : Integrable (fun ω ↦ ⟪u, μ⟫ * ⟪v, ε ω⟫ + ⟪v, μ⟫ * ⟪u, ε ω⟫) P :=
    (hv.const_mul _).add (hu.const_mul _)
  have haff : Integrable (fun ω ↦ ⟪u, μ⟫ * ⟪v, μ⟫ + (⟪u, μ⟫ * ⟪v, ε ω⟫ + ⟪v, μ⟫ * ⟪u, ε ω⟫)) P :=
    (integrable_const _).add hlin
  simp_rw [hexp]
  rw [integral_add haff huv, integral_add (integrable_const _) hlin,
    integral_add (hv.const_mul _) (hu.const_mul _)]
  simp [integral_const_mul, h.integral_inner, h.integral_inner_mul_inner]

/-- The covariance of the coordinates `⟪u, ε⟫` and `⟪v, ε⟫` is `⟪u, S v⟫`. -/
theorem covariance_inner (h : IsCenteredWithCovariance ε S P) (u v : F) :
    cov[fun ω ↦ ⟪u, ε ω⟫, fun ω ↦ ⟪v, ε ω⟫; P] = ⟪u, S v⟫ := by
  simp [covariance, h.integral_inner, h.integral_inner_mul_inner]

/-- The variance of the coordinate `⟪u, ε⟫` is `⟪u, S u⟫`. -/
theorem variance_inner (h : IsCenteredWithCovariance ε S P) (u : F) :
    Var[fun ω ↦ ⟪u, ε ω⟫; P] = ⟪u, S u⟫ := by
  rw [← covariance_self (h.memLp_inner u).aemeasurable, h.covariance_inner]

/-- The covariance of the coordinates `⟪u, μ + ε⟫` and `⟪v, μ + ε⟫` is `⟪u, S v⟫`. -/
theorem covariance_inner_add [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (μ u v : F) :
    cov[fun ω ↦ ⟪u, μ + ε ω⟫, fun ω ↦ ⟪v, μ + ε ω⟫; P] = ⟪u, S v⟫ := by
  simp_rw [inner_add_right]
  rw [covariance_const_add_left ((h.memLp_inner u).integrable one_le_two),
    covariance_const_add_right ((h.memLp_inner v).integrable one_le_two), h.covariance_inner]

/-- The variance of the coordinate `⟪u, μ + ε⟫` is `⟪u, S u⟫`. -/
theorem variance_inner_add [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P)
    (μ u : F) : Var[fun ω ↦ ⟪u, μ + ε ω⟫; P] = ⟪u, S u⟫ := by
  rw [← covariance_self (h.memLp_inner_add μ u).aemeasurable, h.covariance_inner_add]

/-! ### Linear images -/

/-- A scalar multiple `c • ε` is centred with covariance operator `c ^ 2 • S`. -/
theorem const_smul (h : IsCenteredWithCovariance ε S P) (c : ℝ) :
    IsCenteredWithCovariance (c • ε) (c ^ 2 • S) P where
  memLp := h.memLp.const_smul c
  integral_inner u := by
    simp [inner_smul_right, integral_const_mul, h.integral_inner]
  integral_inner_mul_inner u v := by
    simp_rw [Pi.smul_apply, inner_smul_right, LinearMap.smul_apply, inner_smul_right]
    rw [← h.integral_inner_mul_inner, ← integral_const_mul]
    congr 1 with ω
    ring

/-- Rescaling by `c⁻¹` turns covariance operator `c ^ 2 • S` into `S`. -/
theorem inv_smul_of_sq_smul {c : ℝ} (h : IsCenteredWithCovariance ε (c ^ 2 • S) P) (hc : c ≠ 0) :
    IsCenteredWithCovariance (c⁻¹ • ε) S P := by
  simpa [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc)] using h.const_smul c⁻¹

/-- The image of a centred random vector under a linear map `B` is centred with covariance
operator `B S B†`. -/
theorem comp [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : IsCenteredWithCovariance ε S P) (B : F →ₗ[ℝ] G) :
    IsCenteredWithCovariance (fun ω ↦ B (ε ω)) (B ∘ₗ S ∘ₗ B.adjoint) P where
  memLp := (LinearMap.toContinuousLinearMap B).comp_memLp' h.memLp
  integral_inner u := by
    simp only [← LinearMap.adjoint_inner_left B]
    exact h.integral_inner _
  integral_inner_mul_inner u v := by
    simp only [← LinearMap.adjoint_inner_left B, h.integral_inner_mul_inner, LinearMap.comp_apply]

/-- A surjective linear isometry preserves scalar covariance: if `ε` is centred with covariance
operator `c • id`, then so is `U ε` for every linear isometry equivalence `U`. The spaces need not
be finite-dimensional. -/
theorem comp_linearIsometryEquiv {c : ℝ} (h : IsCenteredWithCovariance ε (c • LinearMap.id) P)
    (U : F ≃ₗᵢ[ℝ] G) : IsCenteredWithCovariance (fun ω ↦ U (ε ω)) (c • LinearMap.id) P where
  memLp := (U : F →L[ℝ] G).comp_memLp' h.memLp
  integral_inner u := by
    simpa [U.symm.inner_map_eq_flip] using h.integral_inner (U.symm u)
  integral_inner_mul_inner u v := by
    simpa [U.symm.inner_map_eq_flip, inner_smul_right] using
      h.integral_inner_mul_inner (U.symm u) (U.symm v)

/-! ### Means of quadratic forms -/

/-- **The mean of a quadratic form.** For a centred random vector `ε` with covariance operator
`S`, a mean `μ` and any linear map `A`,
`∫ ⟪μ + ε, A (μ + ε)⟫ ∂P = tr (A S) + ⟪μ, A μ⟫`. -/
theorem integral_inner_apply_add [FiniteDimensional ℝ F] [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) (A : F →ₗ[ℝ] F) (μ : F) :
    ∫ ω, ⟪μ + ε ω, A (μ + ε ω)⟫ ∂P = LinearMap.trace ℝ F (A ∘ₗ S) + ⟪μ, A μ⟫ := by
  let b := stdOrthonormalBasis ℝ F
  -- Expand the quadratic form in the orthonormal basis `b`:
  -- `⟪y, A y⟫ = ∑ i, ⟪b i, y⟫ ⟪A† (b i), y⟫`.
  have hexp (y : F) : ⟪y, A y⟫ = ∑ i, ⟪b i, y⟫ * ⟪A.adjoint (b i), y⟫ := by
    rw [← b.sum_inner_mul_inner y (A y)]
    simp_rw [LinearMap.adjoint_inner_left, real_inner_comm y]
  simp_rw [hexp]
  rw [integral_finsetSum (f := fun i ω ↦ ⟪b i, μ + ε ω⟫ * ⟪A.adjoint (b i), μ + ε ω⟫) _
    fun i _ ↦ (h.memLp_inner_add μ (b i)).integrable_mul (h.memLp_inner_add μ _)]
  simp_rw [h.integral_inner_add_mul_inner_add, Finset.sum_add_distrib, ← hexp,
    LinearMap.trace_eq_sum_inner _ b, LinearMap.comp_apply]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← h.isSymmetric, LinearMap.adjoint_inner_right, real_inner_comm]

/-- The mean squared norm of a centred random vector is the trace of its covariance operator:
`∫ ‖ε‖² ∂P = tr S`. -/
theorem integral_norm_sq [FiniteDimensional ℝ F] [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε S P) :
    ∫ ω, ‖ε ω‖ ^ 2 ∂P = LinearMap.trace ℝ F S := by
  simpa [real_inner_self_eq_norm_sq] using h.integral_inner_apply_add LinearMap.id 0

/-- The mean squared norm of an affine image of a centred random vector `ε` with covariance operator
`S`: if `B` is the linear part of `T`, then `∫ ‖T ε‖² ∂P = tr (B S B†) + ‖T 0‖²`. -/
theorem integral_norm_sq_comp_affineMap [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [IsProbabilityMeasure P] (h : IsCenteredWithCovariance ε S P) (T : F →ᵃ[ℝ] G) :
    ∫ ω, ‖T (ε ω)‖ ^ 2 ∂P =
      LinearMap.trace ℝ G (T.linear ∘ₗ S ∘ₗ T.linear.adjoint) + ‖T 0‖ ^ 2 := by
  have hT (x : F) : T x = T 0 + T.linear x := by simpa [add_comm] using T.map_vadd 0 x
  have h' := (h.comp T.linear).integral_inner_apply_add LinearMap.id (T 0)
  simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, ← hT, LinearMap.id_comp] at h'
  exact h'

/-- The mean squared norm of an affine image of a centred random vector `ε` whose covariance
operator is a multiple `c • id` of the identity: if `B` is the linear part of `T`, then
`∫ ‖T ε‖² ∂P = c * tr (B B†) + ‖T 0‖²`. -/
theorem integral_norm_sq_comp_affineMap_of_smul_id [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [IsProbabilityMeasure P] {c : ℝ}
    (h : IsCenteredWithCovariance ε (c • LinearMap.id) P) (T : F →ᵃ[ℝ] G) :
    ∫ ω, ‖T (ε ω)‖ ^ 2 ∂P =
      c * LinearMap.trace ℝ G (T.linear ∘ₗ T.linear.adjoint) + ‖T 0‖ ^ 2 := by
  simp [h.integral_norm_sq_comp_affineMap, LinearMap.smul_comp, LinearMap.comp_smul]

/-- A centred random vector with covariance operator `0` vanishes almost surely. -/
theorem ae_eq_zero [FiniteDimensional ℝ F] [IsProbabilityMeasure P]
    (h : IsCenteredWithCovariance ε 0 P) : ε =ᵐ[P] 0 := by
  have h0 : ∫ ω, ‖ε ω‖ ^ 2 ∂P = 0 := by simpa using h.integral_norm_sq
  have hint : Integrable (fun ω ↦ ‖ε ω‖ ^ 2) P := h.memLp.integrable_norm_pow two_ne_zero
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 h0] with ω hω
  simpa using hω

end IsCenteredWithCovariance

/-! ### Agreement with Mathlib's covariance bilinear form -/

section Measurable

variable [MeasurableSpace F] [BorelSpace F] [CompleteSpace F] [SecondCountableTopology F]

/-- A random vector is centred with covariance operator `S` exactly when it is square
integrable, its Bochner integral vanishes, and Mathlib's covariance bilinear form of its law is
`(u, v) ↦ ⟪u, S v⟫`. -/
theorem isCenteredWithCovariance_iff_covarianceBilin [IsFiniteMeasure P] :
    IsCenteredWithCovariance ε S P ↔ MemLp ε 2 P ∧ ∫ ω, ε ω ∂P = 0 ∧
      ∀ u v, covarianceBilin (P.map ε) u v = ⟪u, S v⟫ := by
  -- For a square-integrable `ε` with Bochner integral zero, the covariance bilinear form of the
  -- law of `ε` is its second-moment form.
  have hcov (hε : MemLp ε 2 P) (h0 : ∫ ω, ε ω ∂P = 0) (u v : F) :
      covarianceBilin (P.map ε) u v = ∫ ω, ⟪u, ε ω⟫ * ⟪v, ε ω⟫ ∂P := by
    have hmeas : AEMeasurable ε P := hε.aestronglyMeasurable.aemeasurable
    have hmap : MemLp id 2 (P.map ε) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hmeas).2 hε
    rw [covarianceBilin_apply hmap, integral_map hmeas (by fun_prop),
      integral_map hmeas aestronglyMeasurable_id]
    simp [h0]
  constructor
  · intro h
    have h0 : ∫ ω, ε ω ∂P = 0 := integral_eq_zero_of_forall_integral_inner_eq_zero ℝ ε
      (h.memLp.integrable one_le_two) h.integral_inner
    refine ⟨h.memLp, h0, fun u v ↦ ?_⟩
    rw [hcov h.memLp h0, h.integral_inner_mul_inner]
  · rintro ⟨hε, h0, hS⟩
    refine ⟨hε, fun u ↦ ?_, fun u v ↦ ?_⟩
    · rw [integral_inner (hε.integrable one_le_two), h0, inner_zero_right]
    · rw [← hcov hε h0, hS]

/-- A random vector of `EuclideanSpace ℝ ι` whose coordinates are square integrable with mean `0`
and covariance matrix `C` is centred with covariance operator the linear map of `C`. -/
theorem IsCenteredWithCovariance.of_covariance_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsFiniteMeasure P] {X : ι → Ω → ℝ} {C : Matrix ι ι ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hcov : ∀ i j, cov[X i, X j; P] = C i j) :
    IsCenteredWithCovariance (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) (Matrix.toEuclideanLin C) P := by
  refine isCenteredWithCovariance_iff_covarianceBilin.2 ⟨MemLp.of_eval_piLp hX, ?_, fun u w ↦ ?_⟩
  · ext i
    rw [eval_integral_piLp fun i ↦ (hX i).integrable one_le_two]
    exact h0 i
  · rw [covarianceBilin_apply_pi hX]
    simp [hcov, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm,
      mul_left_comm]

/-- A random vector of `EuclideanSpace ℝ ι` whose coordinates are square integrable and pairwise
uncorrelated, with mean `0` and the same variance `v`, is centred with covariance operator
`v • id`. Independent coordinates are the main example. -/
theorem IsCenteredWithCovariance.of_pairwise_covariance_eq_zero {ι : Type*} [Fintype ι]
    [IsFiniteMeasure P] {X : ι → Ω → ℝ} {v : ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hv : ∀ i, Var[X i; P] = v)
    (hcov : Pairwise fun i j ↦ cov[X i, X j; P] = 0) :
    IsCenteredWithCovariance (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) (v • LinearMap.id) P := by
  classical
  have h := IsCenteredWithCovariance.of_covariance_eq (C := v • 1) hX h0 fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp [covariance_self (hX i).aemeasurable, hv]
    · simp [hcov hij, hij]
  rwa [map_smul, Matrix.toLpLin_one] at h

omit [CompleteSpace F] in
/-- Being centred with covariance operator `S` depends only on the law: an almost everywhere
measurable random vector `ε` is centred with covariance operator `S` exactly when the identity is,
under the law of `ε`. -/
theorem isCenteredWithCovariance_id_map_iff (hε : AEMeasurable ε P) :
    IsCenteredWithCovariance id S (P.map ε) ↔ IsCenteredWithCovariance ε S P := by
  have hint {g : F → ℝ} (hg : Continuous g) : ∫ x, g x ∂(P.map ε) = ∫ ω, g (ε ω) ∂P :=
    integral_map hε hg.aestronglyMeasurable
  have hmem := memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hε
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨hmem.1 h₁, fun u ↦ (hint (g := fun x ↦ ⟪u, x⟫) (by fun_prop)).symm.trans (h₂ u),
      fun u v ↦ (hint (g := fun x ↦ ⟪u, x⟫ * ⟪v, x⟫) (by fun_prop)).symm.trans (h₃ u v)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨hmem.2 h₁, fun u ↦ (hint (g := fun x ↦ ⟪u, x⟫) (by fun_prop)).trans (h₂ u),
      fun u v ↦ (hint (g := fun x ↦ ⟪u, x⟫ * ⟪v, x⟫) (by fun_prop)).trans (h₃ u v)⟩

/-- The covariance operator of a centred random vector is Mathlib's covariance operator
`ProbabilityTheory.covarianceOperator` of its law, which is the uncentred second-moment operator
and agrees with the covariance here because the mean is zero. -/
theorem IsCenteredWithCovariance.eq_covarianceOperator (h : IsCenteredWithCovariance ε S P) :
    S = (covarianceOperator (P.map ε) : F →ₗ[ℝ] F) := by
  have hmeas : AEMeasurable ε P := h.memLp.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map ε) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas).2 h.memLp
  refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.coe_coe, real_inner_comm (covarianceOperator _ v),
    covarianceOperator_inner hmap, integral_map hmeas (by fun_prop), h.integral_inner_mul_inner,
    ← h.isSymmetric, real_inner_comm]

end Measurable

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {P : Measure Ω} {Z : Ω → F}

/-- A standard Gaussian vector is centred with the identity as covariance operator. -/
theorem isCenteredWithCovariance_stdGaussian (hZ : HasLaw Z (stdGaussian F) P) :
    IsCenteredWithCovariance Z LinearMap.id P := by
  have := hZ.isProbabilityMeasure
  refine isCenteredWithCovariance_iff_covarianceBilin.2
    ⟨hZ.memLp IsGaussian.memLp_two_id, ?_, fun u v ↦ ?_⟩
  · rw [hZ.integral_eq, integral_id_stdGaussian]
  · simp [hZ.map_eq, covarianceBilin_stdGaussian, innerSL_apply_apply ℝ]

/-- **Gaussian errors.** For a standard Gaussian vector `Z` and a real `σ`, the error `σ • Z` is
white noise of variance `σ²`: it is centred with covariance operator `σ ^ 2 • LinearMap.id`. -/
theorem isCenteredWithCovariance_smul_stdGaussian (hZ : HasLaw Z (stdGaussian F) P) (σ : ℝ) :
    IsCenteredWithCovariance (σ • Z) (σ ^ 2 • LinearMap.id) P :=
  hZ.isCenteredWithCovariance_stdGaussian.const_smul σ

end ProbabilityTheory.HasLaw

namespace TauCeti.IsCenteredWithCovariance

/-! ### White noise and orthogonal projections -/

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → F} {σ : ℝ}

/-- For white noise `ε` of variance `σ²` and a subspace `K`, the projection of `μ + ε` onto `K`
has mean squared norm `σ² dim K + ‖P_K μ‖²`. -/
theorem integral_norm_starProjection_add_sq
    (h : IsCenteredWithCovariance ε (σ ^ 2 • LinearMap.id) P) (K : Submodule ℝ F) (μ : F) :
    ∫ ω, ‖K.starProjection (μ + ε ω)‖ ^ 2 ∂P = σ ^ 2 * finrank ℝ K + ‖K.starProjection μ‖ ^ 2 := by
  have hq (y : F) : ‖K.starProjection y‖ ^ 2 = ⟪y, K.starProjection.toLinearMap y⟫ := by
    rw [ContinuousLinearMap.coe_coe, K.norm_sq_starProjection_eq_inner, real_inner_comm]
  simp_rw [hq, h.integral_inner_apply_add, LinearMap.comp_smul, LinearMap.comp_id, map_smul,
    Submodule.trace_starProjection, smul_eq_mul]

end TauCeti.IsCenteredWithCovariance
