/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
import TauCeti.Probability.HasLaw

/-!
# Affine images of Gaussian measures

An affine map on the real line transforms a Gaussian's mean and variance by `m ↦ a + b * m`
and `v ↦ b ^ 2 * v`, including zero slopes and zero variances.

This file also proves that a multivariate Gaussian measure is carried by a rectangular affine map to
the multivariate Gaussian with the transformed mean and covariance.  Rectangular matrices are
allowed, so the result applies both to embeddings and to possibly singular projections.

## Main results

* `TauCeti.Probability.gaussianReal_zero_one_map_const_mul`,
  `TauCeti.Probability.gaussianReal_map_const_add_const_mul`: linear and affine pushforward formulas
  for a real Gaussian measure.
* `TauCeti.Probability.gaussianReal_map_linear_combination`: orthogonal combinations of two
  independent standard Gaussians remain standard Gaussian.
* `TauCeti.Probability.map_toLp_pi_gaussianReal_zero`: the product of centred real Gaussians of
  variance `v`, seen on Euclidean space, is the standard Gaussian scaled by `√v`.
* `TauCeti.Probability.map_affine_multivariateGaussian`: the affine pushforward formula for a
  multivariate
  Gaussian measure.
* `Matrix.map_toEuclideanLin_stdGaussian`: a matrix `L` carries the standard Gaussian to
  `N(0, L Lᵀ)`, and its integral form `Matrix.integral_comp_toEuclideanLin_stdGaussian`.
* `TauCeti.Probability.map_add_smul_multivariateGaussian`: scaling by a real number followed by
  a translation.
* `TauCeti.Probability.map_const_add_multivariateGaussian`: a translation alone, for any
  covariance matrix, and its integral form
  `TauCeti.Probability.integral_multivariateGaussian_eq_integral_add`, which moves the mean into
  the integrand.
* `TauCeti.Probability.map_comp_multivariateGaussian`: reindexing the coordinates along a map of
  index types.
* `TauCeti.Probability.gaussianReal_map_toLp_const`: copying a scalar Gaussian into every
  coordinate gives the Gaussian with constant mean and covariance, including zero variance and
  the empty index type.
* `ProbabilityTheory.HasLaw.affine_multivariateGaussian`,
  `ProbabilityTheory.HasLaw.add_smul_multivariateGaussian`, and
  `ProbabilityTheory.HasLaw.comp_multivariateGaussian`: the corresponding affine, scalar-affine,
  and coordinate-reindexing laws for random vectors.
* `ProbabilityTheory.iIndepFun.hasLaw_inner_multivariateGaussian`: linear functionals of independent
  multivariate Gaussian vectors are jointly Gaussian with diagonal covariance.
* `ProbabilityTheory.HasGaussianLaw.add_const`,
  `ProbabilityTheory.HasGaussianLaw.map_continuousAffineMap` and
  `ProbabilityTheory.HasGaussianLaw.map_affineMap`: translates and continuous (or
  finite-dimensional) affine images of random vectors with Gaussian laws have Gaussian laws.
* `TauCeti.Probability.multivariateGaussian_diagonal_eq_map_pi`: a law with diagonal covariance
  as the product of its Gaussian coordinate laws, with the isotropic case
  `multivariateGaussian_smul_one_eq_map_pi` and the unit-variance case
  `multivariateGaussian_one_eq_map_pi`.
* `TauCeti.Probability.hasLaw_multivariateGaussian_diagonal_iff`: a random vector has such a law
  exactly when its coordinates are independent real Gaussians.
* `TauCeti.Probability.isGaussian_map_smul`: scaling a Gaussian measure by a real scalar preserves
  Gaussianity.
* `LinearIsometryEquiv.measurePreserving_map_smul_stdGaussian`: linear isometry equivalences
  preserve scalar multiples of `ProbabilityTheory.stdGaussian`.

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal

namespace TauCeti.Probability

/-- Scaling the standard real Gaussian `N(0, 1)` by `c` yields `N(0, v)` whenever `c ^ 2 = v`. -/
theorem gaussianReal_zero_one_map_const_mul (c : ℝ) {v : ℝ≥0} (hv : c ^ 2 = v) :
    (gaussianReal 0 1).map (c * ·) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  exact congrArg (gaussianReal 0) (NNReal.eq hv)

/-- An orthogonal combination of two independent standard Gaussians is standard Gaussian. -/
theorem gaussianReal_map_linear_combination (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = gaussianReal 0 1 := by
  have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      ((gaussianReal 0 1).map (fun x ↦ a * x)) ∗
        ((gaussianReal 0 1).map (fun y ↦ b * y)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one, gaussianReal_conv_gaussianReal, zero_add]
  congr 1
  apply NNReal.coe_injective
  simpa using hab

/-- The affine image of a real Gaussian has mean `a + b * m` and variance `b ^ 2 * v`.
This includes zero slopes and zero variances. -/
@[simp]
theorem gaussianReal_map_const_add_const_mul (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    (gaussianReal m v).map (fun x ↦ a + b * x) =
      gaussianReal (a + b * m) (NNReal.mk (b ^ 2) (sq_nonneg b) * v) := by
  calc
    _ = ((gaussianReal m v).map (fun x ↦ b * x)).map (fun x ↦ a + x) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = _ := by
      rw [gaussianReal_map_const_mul, gaussianReal_map_const_add, add_comm (b * m) a]

/-- A finite product of centered Gaussian laws of variance `v` is the pushforward of the unit
product Gaussian law under coordinatewise scaling by `√v`. -/
theorem pi_gaussianReal_zero_eq_map_smul {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 v) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x : ι → ℝ ↦ √(v : ℝ) • x) := by
  have hscale : (fun _ : ι ↦ gaussianReal 0 v) =
      fun _ : ι ↦ (gaussianReal 0 1).map (fun r : ℝ ↦ √(v : ℝ) * r) := by
    ext _; rw [gaussianReal_map_const_mul]; simp [Real.sq_sqrt v.coe_nonneg]
  rw [hscale, ← Measure.pi_map_pi fun _ ↦ by fun_prop]
  rfl

/-- The product of centred Gaussian laws of variance `v`, seen on Euclidean space, is the image of
the standard Gaussian under scaling by `√v`. The formula includes `v = 0`. -/
theorem map_toLp_pi_gaussianReal_zero {ι : Type*} [Fintype ι] (v : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 v).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ √(v : ℝ) • z) := by
  rw [pi_gaussianReal_zero_eq_map_smul, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, WithLp.toLp_smul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The covariance form of an affine image of a multivariate Gaussian is the one belonging to the
congruated matrix `L * S * Lᵀ`. The map `L` may be rectangular; no rank hypothesis is needed. -/
private theorem covarianceBilin_map_affine_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (L : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    covarianceBilin
        (((multivariateGaussian m S).map L.toEuclideanLin.toContinuousLinearMap).map
          fun y => y + c) =
      covarianceBilin
        (multivariateGaussian (L.toEuclideanLin m + c) (L * S * L.transpose)) := by
  simp_rw [add_comm _ c]
  rw [covarianceBilin_map_const_add]
  have hLS : (L * S * L.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same L
  ext x y
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
    covarianceBilin_multivariateGaussian hLS]
  exact covariance_inner_matrix_multivariateGaussian m hS L L x y

/-- The image of a multivariate Gaussian under a rectangular affine map is the multivariate
Gaussian with the corresponding transformed mean and covariance. -/
@[simp]
theorem map_affine_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (L : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    (multivariateGaussian m S).map (fun x => L.toEuclideanLin x + c) =
      multivariateGaussian (L.toEuclideanLin m + c) (L * S * L.transpose) := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    L.toEuclideanLin.toContinuousLinearMap
  -- Separate the linear image from the translation so that Mathlib's covariance rules apply.
  have h_map :
      (multivariateGaussian m S).map (fun x => L.toEuclideanLin x + c) =
        ((multivariateGaussian m S).map T).map (fun y => y + c) := by
    rw [Measure.map_map]
    · refine congrArg (fun f => (multivariateGaussian m S).map f) ?_
      funext x
      simp only [T, Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
    · fun_prop
    · fun_prop
  rw [h_map]
  -- Gaussian measures are determined by their mean and covariance bilinear form.
  apply IsGaussian.ext
  · rw [integral_map]
    · simp only [id_eq]
      rw [integral_id_multivariateGaussian]
      calc
        ∫ x, x + c ∂(multivariateGaussian m S).map T =
            (∫ x, x ∂(multivariateGaussian m S).map T) +
              ∫ _x, c ∂(multivariateGaussian m S).map T :=
          integral_add IsGaussian.integrable_id (integrable_const c)
        _ = T m + c := by
          rw [T.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian,
            integral_const]
          simp
        _ = L.toEuclideanLin m + c := by
          simp only [T, LinearMap.coe_toContinuousLinearMap']
    · fun_prop
    · fun_prop
  · exact covarianceBilin_map_affine_multivariateGaussian m hS L c

/-- The square root of a positive semidefinite matrix `S` sends `N(h, v I)` to
`N(√S h, v S)`. For negative scales both laws are point masses. -/
theorem _root_.Matrix.PosSemidef.map_sqrt_multivariateGaussian {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (h : EuclideanSpace ℝ ι) (v : ℝ) :
    (multivariateGaussian h (v • 1)).map (CFC.sqrt S).toEuclideanLin =
      multivariateGaussian ((CFC.sqrt S).toEuclideanLin h) (v • S) := by
  rcases le_total 0 v with hv | hv
  · simpa only [add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hS.sqrt_mul_transpose_sqrt] using
      map_affine_multivariateGaussian h (Matrix.PosSemidef.one.smul hv) (CFC.sqrt S) 0
  · have hneg := neg_nonneg.mpr hv
    have h₁ := multivariateGaussian_neg_right h (Matrix.PosSemidef.one.smul hneg)
    have h₂ := multivariateGaussian_neg_right ((CFC.sqrt S).toEuclideanLin h) (hS.smul hneg)
    simp only [neg_smul, neg_neg] at h₁ h₂
    rw [h₁, h₂, Measure.map_dirac' (LinearMap.continuous_of_finiteDimensional _).measurable]

/-- The image of a standard Gaussian vector under a matrix `L` is the centred Gaussian with
covariance `L Lᵀ`. -/
theorem _root_.Matrix.map_toEuclideanLin_stdGaussian (L : Matrix κ ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map L.toEuclideanLin =
      multivariateGaussian 0 (L * L.transpose) := by
  simpa [multivariateGaussian_zero_one] using
    map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0

/-- Integrating `f` along the image of a standard Gaussian vector under a matrix `L` is
integrating `f` against the centred Gaussian with covariance `L Lᵀ`. -/
theorem _root_.Matrix.integral_comp_toEuclideanLin_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Matrix κ ι ℝ) {f : EuclideanSpace ℝ κ → E}
    (hf : AEStronglyMeasurable f (multivariateGaussian 0 (L * L.transpose))) :
    ∫ z, f (L.toEuclideanLin z) ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ y, f y ∂multivariateGaussian 0 (L * L.transpose) := by
  rw [← L.map_toEuclideanLin_stdGaussian] at hf ⊢
  exact (integral_map (by fun_prop) hf).symm

/-- Scaling a multivariate Gaussian vector by `c` and then translating it by `m` gives the
multivariate Gaussian with mean `m + c • m₀` and covariance `c ^ 2 • S`. The covariance need not be
positive semidefinite: otherwise both laws are point masses. -/
theorem map_add_smul_multivariateGaussian (m₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) (c : ℝ) :
    (multivariateGaussian m₀ S).map (fun z => m + c • z) =
      multivariateGaussian (m + c • m₀) (c ^ 2 • S) := by
  by_cases hS : S.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef _ hS, Measure.map_dirac' (by fun_prop)]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc2 : 0 < c ^ 2 := by positivity
      rw [multivariateGaussian_of_not_posSemidef _
        ((Matrix.posSemidef_smul_iff_of_pos hc2).not.2 hS)]
  have h := map_affine_multivariateGaussian m₀ hS (c • (1 : Matrix ι ι ℝ)) m
  have hL (z : EuclideanSpace ℝ ι) : (c • (1 : Matrix ι ι ℝ)).toEuclideanLin z = c • z := by
    simp
  have hcov : c • (1 : Matrix ι ι ℝ) * S * (c • (1 : Matrix ι ι ℝ)).transpose = c ^ 2 • S := by
    simp [sq, smul_smul]
  simpa only [hL, hcov, add_comm] using h

/-- Translating a multivariate Gaussian vector by `m` gives the multivariate Gaussian with mean
`m + m₀` and the same covariance. The covariance need not be positive semidefinite: otherwise
both laws are point masses. -/
theorem map_const_add_multivariateGaussian (m₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m₀ S).map (m + ·) = multivariateGaussian (m + m₀) S := by
  simpa using map_add_smul_multivariateGaussian m₀ S m 1

/-- The integral of `f` against the multivariate Gaussian with mean `m` is the integral of the
translate `f (m + ·)` against the centred Gaussian with the same covariance. Neither positive
semidefiniteness of the covariance nor measurability of `f` is needed. -/
theorem integral_multivariateGaussian_eq_integral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → E) :
    ∫ x, f x ∂multivariateGaussian m S = ∫ x, f (m + x) ∂multivariateGaussian 0 S := by
  simpa [map_const_add_multivariateGaussian] using
    integral_map_equiv (MeasurableEquiv.addLeft m) f (μ := multivariateGaussian 0 S)

/-- Reading the coordinates of a multivariate Gaussian vector along a map of index types gives the
multivariate Gaussian with the reindexed mean and covariance. The map need not be injective, so
coordinates may be repeated or omitted. -/
theorem map_comp_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (f : κ → ι) :
    (multivariateGaussian m S).map (fun x => WithLp.toLp 2 fun k => x (f k)) =
      multivariateGaussian (WithLp.toLp 2 fun k => m (f k)) (S.submatrix f f) := by
  let L : Matrix κ ι ℝ := (1 : Matrix ι ι ℝ).submatrix f id
  have hL (x : EuclideanSpace ℝ ι) : L.toEuclideanLin x = WithLp.toLp 2 fun k => x (f k) := by
    ext k
    simp [L, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hcov : L * S * L.transpose = S.submatrix f f := by
    ext
    simp [L, Matrix.mul_apply, Matrix.one_apply]
  simpa [hL, hcov] using map_affine_multivariateGaussian m hS L 0

/-- Repeating a scalar Gaussian in every coordinate gives the Gaussian with constant mean
and covariance. This includes zero variance and the empty coordinate type. -/
theorem gaussianReal_map_toLp_const (ι : Type*) [Fintype ι] [DecidableEq ι]
    (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal μ v).map (fun z ↦ WithLp.toLp 2 (fun _ : ι ↦ z)) =
      multivariateGaussian (WithLp.toLp 2 (fun _ : ι ↦ μ))
        (Matrix.of fun _ _ : ι ↦ (v : ℝ)) := by
  let m : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ μ)
  let S : Matrix Unit Unit ℝ := (v : ℝ) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul v.coe_nonneg
  have heval := (measurePreserving_eval_multivariateGaussian (μ := m) hS (i := ())).map_eq
  simp only [m, S, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Real.toNNReal_coe] at heval
  rw [← heval, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcov : S.submatrix (fun _ : ι ↦ ()) (fun _ : ι ↦ ()) =
      Matrix.of (fun _ _ : ι ↦ (v : ℝ)) := by
    ext i j
    simp [Matrix.submatrix_apply, S]
  simpa only [Function.comp_def, m, WithLp.ofLp_toLp, hcov] using
    map_comp_multivariateGaussian m hS (fun _ : ι ↦ ())

/-- A Gaussian with diagonal covariance is the product of its Gaussian coordinate laws,
transported to Euclidean space. The variances may differ between coordinates and may vanish. -/
theorem multivariateGaussian_diagonal_eq_map_pi (m : EuclideanSpace ℝ ι) (v : ι → ℝ≥0) :
    multivariateGaussian m (Matrix.diagonal fun i ↦ (v i : ℝ)) =
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)).map (WithLp.toLp 2) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ √(v i : ℝ)
  have hcov : L * 1 * L.transpose = Matrix.diagonal fun i ↦ (v i : ℝ) := by
    simp [L, Real.mul_self_sqrt (v _).coe_nonneg]
  have hscale : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun x i ↦ m i + √(v i : ℝ) * x i) = Measure.pi fun i ↦ gaussianReal (m i) (v i) := by
    rw [Measure.pi_map_pi (f := fun i r ↦ m i + √(v i : ℝ) * r) (fun _ ↦ by fun_prop)]
    congr 1
    funext i
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt (v i).coe_nonneg
  have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L m
  rw [map_zero, zero_add, hcov, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  rw [← h, ← hscale, Measure.map_map (by fun_prop) (by fun_prop)]
  apply congrArg (fun f ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map f)
  funext x
  ext i
  simp [L, Matrix.mulVec_diagonal, add_comm]

/-- An isotropic Gaussian with covariance `v • 1` is the product of its variance-`v` Gaussian
coordinate laws, transported to Euclidean space. This includes `v = 0`, where both sides are the
point mass at the mean. -/
theorem multivariateGaussian_smul_one_eq_map_pi (m : EuclideanSpace ℝ ι) (v : ℝ≥0) :
    multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i ↦ gaussianReal (m i) v).map (WithLp.toLp 2) := by
  rw [Matrix.smul_one_eq_diagonal, multivariateGaussian_diagonal_eq_map_pi m fun _ ↦ v]

/-- An identity-covariance Gaussian is the product of its unit-variance Gaussian coordinate
laws, transported to Euclidean space. -/
theorem multivariateGaussian_one_eq_map_pi (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m (1 : Matrix ι ι ℝ) =
      (Measure.pi fun i ↦ gaussianReal (m i) 1).map (WithLp.toLp 2) := by
  simpa using multivariateGaussian_smul_one_eq_map_pi m 1

/-- A random vector has the Gaussian law with diagonal covariance exactly when its coordinates
are independent real Gaussians with the corresponding means and variances. -/
theorem hasLaw_multivariateGaussian_diagonal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {v : ι → ℝ≥0} :
    HasLaw X (multivariateGaussian m (Matrix.diagonal fun i ↦ (v i : ℝ))) P ↔
      iIndepFun (fun i ω ↦ X ω i) P ∧ ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (m i) (v i)) P := by
  rw [multivariateGaussian_diagonal_eq_map_pi, ← MeasurableEquiv.coe_toLp,
    MeasurableEquiv.hasLaw_map_iff, MeasurableEquiv.coe_toLp_symm]
  exact hasLaw_pi_iff

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
  {m m₀ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- A rectangular affine image of a random vector with a multivariate Gaussian law is
multivariate Gaussian, with the transformed mean and covariance. -/
theorem HasLaw.affine_multivariateGaussian (hX : HasLaw X (multivariateGaussian m S) P)
    (hS : S.PosSemidef) (L : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω) + c)
      (multivariateGaussian (L.toEuclideanLin m + c) (L * S * L.transpose)) P :=
  (HasLaw.mk (by fun_prop) (map_affine_multivariateGaussian m hS L c)).comp hX

/-- Scaling and translating a random vector with a multivariate Gaussian law transforms its
mean and covariance by the corresponding scalar affine formulas. The covariance need not be positive
semidefinite. -/
theorem HasLaw.add_smul_multivariateGaussian (hX : HasLaw X (multivariateGaussian m₀ S) P)
    (m : EuclideanSpace ℝ ι) (c : ℝ) :
    HasLaw (fun ω ↦ m + c • X ω) (multivariateGaussian (m + c • m₀) (c ^ 2 • S)) P :=
  (HasLaw.mk (by fun_prop) (map_add_smul_multivariateGaussian m₀ S m c)).comp hX

/-- Reindexing the coordinates of a random vector with a multivariate Gaussian law reindexes
its mean and covariance. The coordinate map need not be injective. -/
theorem HasLaw.comp_multivariateGaussian (hX : HasLaw X (multivariateGaussian m S) P)
    (hS : S.PosSemidef) (f : κ → ι) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun k ↦ X ω (f k))
      (multivariateGaussian (WithLp.toLp 2 fun k ↦ m (f k)) (S.submatrix f f)) P :=
  (HasLaw.mk (by fun_prop) (map_comp_multivariateGaussian m hS f)).comp hX

/-- For independent multivariate Gaussian vectors `A i`, possibly of different dimensions, and fixed
vectors `v i`, the random vector `(⟪v i, A i⟫)ᵢ` is Gaussian with mean `(⟪v i, m i⟫)ᵢ` and diagonal
covariance with entries `v i ⬝ᵥ S i *ᵥ v i`. -/
theorem iIndepFun.hasLaw_inner_multivariateGaussian {ι : κ → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {A : ∀ i, Ω → EuclideanSpace ℝ (ι i)}
    {m : ∀ i, EuclideanSpace ℝ (ι i)} {S : ∀ i, Matrix (ι i) (ι i) ℝ} (hind : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian (m i) (S i)) P) (hS : ∀ i, (S i).PosSemidef)
    (v : ∀ i, EuclideanSpace ℝ (ι i)) :
    HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ ⟪v i, A i ω⟫ : EuclideanSpace ℝ κ))
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ ⟪v i, m i⟫)
        (Matrix.diagonal fun i ↦ v i ⬝ᵥ S i *ᵥ v i)) P := by
  have hq (i : κ) : 0 ≤ v i ⬝ᵥ S i *ᵥ v i := by
    simpa using (hS i).dotProduct_mulVec_nonneg (v i)
  have hdiag : (Matrix.diagonal fun i ↦ v i ⬝ᵥ S i *ᵥ v i) =
      Matrix.diagonal fun i ↦ ((v i ⬝ᵥ S i *ᵥ v i).toNNReal : ℝ) := by
    simp only [Real.coe_toNNReal _ (hq _)]
  rw [hdiag, hasLaw_multivariateGaussian_diagonal_iff]
  exact ⟨hind.comp (fun i x ↦ ⟪v i, x⟫) fun _ ↦ by fun_prop,
    fun i ↦ (hA i).inner_multivariateGaussian (hS i) (v i)⟩

section HasGaussianLaw

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {Y : Ω → E}

/-- A translate of a random vector with a Gaussian law has a Gaussian law. -/
theorem HasGaussianLaw.add_const (hY : HasGaussianLaw Y P) (c : E) :
    HasGaussianLaw (fun ω ↦ Y ω + c) P := by
  have := hY.isGaussian_map
  have : IsGaussian (P.map fun ω ↦ Y ω + c) := by
    rw [show (fun ω ↦ Y ω + c) = (· + c) ∘ Y from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    infer_instance
  exact IsGaussian.hasGaussianLaw (hY.aemeasurable.add_const c)

/-- The image of a random vector with a Gaussian law under a continuous affine map has a
Gaussian law. -/
theorem HasGaussianLaw.map_continuousAffineMap (hY : HasGaussianLaw Y P) (G : E →ᴬ[ℝ] F) :
    HasGaussianLaw (fun ω ↦ G (Y ω)) P := by
  convert (hY.map_fun G.contLinear).add_const (G 0) using 2 with ω
  exact congrFun G.decomp (Y ω)

/-- The image of a random vector with a Gaussian law in a finite-dimensional space under an
affine map has a Gaussian law. -/
theorem HasGaussianLaw.map_affineMap [FiniteDimensional ℝ E] (hY : HasGaussianLaw Y P)
    (G : E →ᵃ[ℝ] F) : HasGaussianLaw (fun ω ↦ G (Y ω)) P :=
  hY.map_continuousAffineMap ⟨G, G.continuous_of_finiteDimensional⟩

end HasGaussianLaw

end ProbabilityTheory

namespace TauCeti.Probability

/-- Scaling a Gaussian measure by a real scalar `c` yields a Gaussian measure. -/
theorem isGaussian_map_smul {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousConstSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ] (c : ℝ) :
    IsGaussian (μ.map (c • ·)) := by
  have hsmul : (c • · : E → E) = ⇑(c • ContinuousLinearMap.id ℝ E) :=
    funext fun x ↦ by rw [smul_apply, ContinuousLinearMap.id_apply]
  rw [hsmul]
  exact isGaussian_map_of_measurable (L := c • ContinuousLinearMap.id ℝ E)
    (c • ContinuousLinearMap.id ℝ E).continuous.measurable

end TauCeti.Probability

/-- A linear isometry equivalence between finite-dimensional real inner product spaces preserves
any scalar multiple of `ProbabilityTheory.stdGaussian`. -/
theorem LinearIsometryEquiv.measurePreserving_map_smul_stdGaussian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E ≃ₗᵢ[ℝ] F) (c : ℝ) :
    MeasurePreserving L ((stdGaussian E).map (c • ·)) ((stdGaussian F).map (c • ·)) := by
  refine ⟨L.continuous.measurable, ?_⟩
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  simp_rw [Function.comp_def, map_smul]
  rw [← Function.comp_def (c • ·) L, ← Measure.map_map (by fun_prop) L.continuous.measurable,
    stdGaussian_map L]
