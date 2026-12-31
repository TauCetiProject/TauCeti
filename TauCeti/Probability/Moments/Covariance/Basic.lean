/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Covariances and covariance matrices

Covariance is unchanged by almost-everywhere changes to either observable. For integrable
observables with integrable product, for instance two square-integrable ones, under a finite
measure of mass `m` it is `∫ XY + (m - 2) (∫ X) (∫ Y)`, which for a probability measure is
Mathlib's `covariance_eq_sub`. This file also packages the coordinate
covariances of a measure on a finite-dimensional Euclidean space as a matrix and connects that
matrix to Mathlib's basis-free `covarianceBilin`.

The `MemLp id 2 μ` hypothesis in the comparison theorem is essential. Mathlib deliberately sets
`covarianceBilin μ` to zero when this hypothesis fails, whereas its scalar `covariance` is
totalized coordinate by coordinate.

## Main results

* `TauCeti.inner_toLp_sub_integral` identifies the `L²` inner product of centred observables
  with their covariance.
* `TauCeti.covariance_add_sub` computes the covariance of the sum and the difference of two
  square-integrable variables as the difference of their variances.
* `TauCeti.sq_covariance_le_variance_mul_variance` is the Cauchy–Schwarz inequality for
  covariances.
* `TauCeti.covariance_sub_sub_sum_mul_right` expands covariance with a finite affine
  combination.
* `TauCeti.variance_inner_eq_inner_integral_rankOne` expresses the variance of a projection as
  the quadratic form of an integrated centered rank-one operator.
* `TauCeti.covMatrix` is the matrix of coordinate covariances of a measure.
* `TauCeti.covarianceBilin_eq_covMatrix` identifies the matrix and bilinear-form views of
  covariance when the measure has a finite second moment.
* `TauCeti.posSemidef_covMatrix` and `TauCeti.posSemidef_covMatrix_map` prove that covariance
  matrices of finite measures and laws of random vectors are positive semidefinite under the same
  moment hypotheses.
* `TauCeti.memLp_two_id_of_covMatrix_diag_ne_zero` derives a finite second moment from a nowhere
  vanishing diagonal of the covariance matrix.
* `TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix` computes the mean
  of a quadratic form of the centred variable as a trace against the covariance matrix.
* `TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map` is the same
  identity for a square-integrable random vector and the covariance matrix of its law.
* `TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix` decomposes the
  second moment about a point into the squared distance from the mean to that point and the trace
  of the covariance matrix.
* `TauCeti.covMatrix_map_smul_const` computes the rank-one covariance matrix of a pushforward
  along scalar multiplication `u ↦ u • v`.
* `TauCeti.covariance_inner_eq_inner_covMatrix` and `TauCeti.variance_inner_eq_inner_covMatrix`
  (together with their `map` forms) express directional scalar covariances and variances as
  quadratic forms of `covMatrix`.
* `TauCeti.covarianceBilin_eq_smul_innerSL` shows that a law invariant under every linear
  isometry has covariance equal to its second moment divided by the dimension, times the inner
  product.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped RealInnerProductSpace

/-- The real L² inner product of two mean-zero functions is their covariance. -/
theorem MeasureTheory.MemLp.inner_toLp_eq_covariance_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf0 : μ[f] = 0) (hg0 : μ[g] = 0) :
    ⟪hf.toLp f, hg.toLp g⟫ = cov[f, g; μ] := by
  simp only [L2.toLp_inner_of_ae_eq hf hg.coeFn_toLp, Real.inner_apply, covariance, hf0, hg0,
    sub_zero]

namespace TauCeti

/-- In `L²(P)`, the inner product of the centred versions of two square-integrable random
variables is their covariance. -/
theorem inner_toLp_sub_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) :
    ⟪(hX.sub (memLp_const P[X])).toLp, (hY.sub (memLp_const P[Y])).toLp⟫ = cov[X, Y; P] := by
  rw [L2.inner_def, covariance]
  refine integral_congr_ae ?_
  filter_upwards [(hX.sub (memLp_const P[X])).coeFn_toLp,
    (hY.sub (memLp_const P[Y])).coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, Real.inner_apply]

/-- The covariance of the sum and the difference of two square-integrable random variables is the
difference of their variances. -/
theorem covariance_add_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X + Y, X - Y; P] = Var[X; P] - Var[Y; P] := by
  rw [covariance_add_left hX hY (hX.sub hY), covariance_sub_right hX hX hY,
    covariance_sub_right hY hX hY, covariance_comm Y X,
    covariance_self hX.aestronglyMeasurable.aemeasurable,
    covariance_self hY.aestronglyMeasurable.aemeasurable]
  ring

/-- **The Cauchy–Schwarz inequality for covariances**: the square of the covariance of two
square-integrable random variables is at most the product of their variances. -/
theorem sq_covariance_le_variance_mul_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  rw [covariance, variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable]
  exact sq_integral_mul_le_integral_sq_mul_integral_sq (hX.sub (memLp_const _))
    (hY.sub (memLp_const _))

/-- The covariance of `X` with the error `ψ − c − ∑ wⱼ Yⱼ` of an affine predictor is
`Cov(X, ψ) − ∑ wⱼ Cov(X, Yⱼ)`. -/
theorem covariance_sub_sub_sum_mul_right {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X ψ : Ω → ℝ}
    {Y : ι → Ω → ℝ} (hX : MemLp X 2 P) (hψ : MemLp ψ 2 P) (hY : ∀ j, MemLp (Y j) 2 P) (c : ℝ)
    (w : ι → ℝ) :
    cov[X, fun ω ↦ ψ ω - c - ∑ j, w j * Y j ω; P] = cov[X, ψ; P] - ∑ j, w j * cov[X, Y j; P] := by
  have hS : MemLp (fun ω ↦ ∑ j, w j * Y j ω) 2 P :=
    memLp_finsetSum _ fun j _ ↦ (hY j).const_mul (w j)
  have hψc : MemLp (fun ω ↦ ψ ω - c) 2 P := hψ.sub (memLp_const c)
  rw [covariance_fun_sub_right hX hψc hS,
    covariance_fun_sum_right (fun j ↦ (hY j).const_mul (w j)) hX]
  simp only [covariance_const_mul_right]
  rw [← covariance_sub_const_right (hψ.integrable one_le_two) c]

/-- The variance of the projection of `f` along `w` is the quadratic form of the integrated
centered rank-one operator, provided `f` and that operator-valued function are integrable. -/
theorem variance_inner_eq_inner_integral_rankOne {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {f : Ω → E} (w : E) (hf : Integrable f μ)
    (hg : Integrable (fun x ↦ InnerProductSpace.rankOne ℝ
      (f x - ∫ z, f z ∂μ) (f x - ∫ z, f z ∂μ)) μ) :
    variance (fun x ↦ ⟪w, f x⟫) μ =
      ⟪(∫ x, InnerProductSpace.rankOne ℝ (f x - ∫ z, f z ∂μ) (f x - ∫ z, f z ∂μ) ∂μ) w, w⟫ := by
  let m := ∫ z, f z ∂μ
  let g (x : Ω) := InnerProductSpace.rankOne ℝ (f x - m) (f x - m)
  have hm : ∫ x, ⟪w, f x⟫ ∂μ = ⟪w, m⟫ := integral_inner hf w
  have hint : Integrable (fun x ↦ g x w) μ :=
    (ContinuousLinearMap.apply ℝ E w).integrable_comp hg
  have hquad : ⟪(∫ x, g x ∂μ) w, w⟫ = ∫ x, ⟪w, g x w⟫ ∂μ := by
    rw [real_inner_comm, ContinuousLinearMap.integral_apply hg, integral_inner hint]
  rw [variance_eq_integral (hf.const_inner w).aemeasurable, hm, hquad]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [g, InnerProductSpace.rankOne_apply, inner_smul_right,
    real_inner_comm w (f x - m), inner_sub_right, sq]

/-- Covariance is unchanged by almost-everywhere changes to either observable. -/
theorem covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
  apply integral_congr_ae
  filter_upwards [hX, hY] with x hx hy
  rw [hx, hy]

/-- Mathlib's covariance of two integrable observables with integrable product under a finite
measure, expanded in terms of the total mass: it is the integral of the product plus the mass
minus `2`, times the product of the integrals. This covers two square-integrable observables, and
an integrable observable paired with an essentially bounded one. For a probability measure this is
`covariance_eq_sub`. -/
theorem covariance_eq_integral_mul_add {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {X Y : Ω → ℝ} (hX : Integrable X ν) (hY : Integrable Y ν)
    (hXY : Integrable (X * Y) ν) :
    covariance X Y ν = ν[X * Y] + (ν.real Set.univ - 2) * (ν[X] * ν[Y]) := by
  have hXY' : Integrable (fun ω ↦ X ω * Y ω) ν := hXY
  have hXc : Integrable (fun ω ↦ X ω * ν[Y]) ν := hX.mul_const _
  have hcY : Integrable (fun ω ↦ ν[X] * Y ω) ν := hY.const_mul _
  have hc : Integrable (fun _ ↦ ν[X] * ν[Y]) ν := integrable_const _
  have hl : Integrable (fun ω ↦ X ω * Y ω - X ω * ν[Y]) ν := hXY'.sub hXc
  have hr : Integrable (fun ω ↦ ν[X] * Y ω - ν[X] * ν[Y]) ν := hcY.sub hc
  simp_rw [covariance, sub_mul, mul_sub]
  rw [integral_sub hl hr, integral_sub hXY' hXc, integral_sub hcY hc]
  simp_rw [integral_mul_const, integral_const_mul, integral_const, smul_eq_mul]
  simp only [Pi.mul_apply]
  ring

/-- The covariance of two event indicators is the joint probability minus the product
of the probabilities. -/
theorem covariance_indicator_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s t : Set Ω}
    (hs : NullMeasurableSet s P) (ht : NullMeasurableSet t P) :
    cov[s.indicator 1, t.indicator 1; P] = P.real (s ∩ t) - P.real s * P.real t := by
  have h : Integrable (1 : Ω → ℝ) P := integrable_const 1
  have hst := h.indicator₀ (hs.inter ht)
  rw [Set.inter_indicator_one] at hst
  rw [covariance_eq_integral_mul_add (h.indicator₀ hs) (h.indicator₀ ht) hst,
    ← Set.inter_indicator_one]
  simp only [integral_indicator₀ hs, integral_indicator₀ ht, integral_indicator₀ (hs.inter ht),
    setIntegral_const, Pi.one_def, smul_eq_mul, mul_one, probReal_univ]
  ring

/-- The variance of a scalar projection is the covariance form evaluated twice in that
direction, provided the vector has a finite second moment. -/
theorem variance_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (h : MemLp id 2 μ) (w : E) :
    variance id (μ.map (fun x ↦ ⟪w, x⟫)) = covarianceBilin μ w w := by
  have hf : Measurable fun x : E ↦ ⟪w, x⟫ := by fun_prop
  rw [variance_id_map hf.aemeasurable, covarianceBilin_self h]

variable {ι : Type*}


/-- The covariance matrix of a measure on a finite-dimensional Euclidean space. Its `(i, j)`
entry is the scalar covariance of the `i`th and `j`th coordinate projections. -/
def covMatrix (μ : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  fun i j => cov[fun z => z i, fun z => z j; μ]

/-- An entry of `covMatrix` is the covariance of the corresponding coordinate projections. -/
@[simp]
theorem covMatrix_apply (μ : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    covMatrix μ i j = cov[fun z => z i, fun z => z j; μ] := (rfl)

/-- Covariance matrices are symmetric. -/
theorem covMatrix_apply_comm (μ : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    covMatrix μ i j = covMatrix μ j i := by
  rw [covMatrix_apply, covMatrix_apply, covariance_comm]

/-- A covariance matrix is Hermitian (equivalently, symmetric over `ℝ`). -/
theorem isHermitian_covMatrix (μ : Measure (EuclideanSpace ℝ ι)) :
    (covMatrix μ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  exact fun i j => covMatrix_apply_comm μ j i

/-- For a finite measure with finite second moment, the entrywise covariance matrix represents
Mathlib's basis-free covariance bilinear form. -/
theorem covarianceBilin_eq_covMatrix [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (x y : EuclideanSpace ℝ ι) :
    covarianceBilin μ x y = ⟪x, (covMatrix μ).toEuclideanLin y⟫ := by
  classical
  have hcoord : ∀ i, MemLp (fun z : EuclideanSpace ℝ ι => z i) 2 μ := by
    intro i
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hpi := covarianceBilin_apply_pi (μ := μ) (X := fun i z => z i) hcoord x y
  have hfun : (fun z : EuclideanSpace ℝ ι => WithLp.toLp 2 (fun i => z i)) = id := by
    funext z
    exact WithLp.toLp_ofLp 2 z
  rw [hfun, Measure.map_id] at hpi
  rw [hpi]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [covMatrix_apply]
  ring

/-- The covariance matrix of a finite measure with finite second moment is positive semidefinite. -/
theorem posSemidef_covMatrix [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    (covMatrix μ).PosSemidef := by
  classical
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_covMatrix μ), fun x => ?_⟩
  have hnonneg := covarianceBilin_self_nonneg (μ := μ) x
  rw [covarianceBilin_eq_covMatrix μ hμ x x] at hnonneg
  simpa only [RCLike.re_to_real, real_inner_comm] using hnonneg

/-- The covariance matrix of the law of a square-integrable random vector on a finite measure
space is positive semidefinite. -/
theorem posSemidef_covMatrix_map [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) :
    (covMatrix (P.map X)).PosSemidef :=
  posSemidef_covMatrix _ hX.id_map

/-- A finite measure whose covariance matrix has no zero on its diagonal, for instance a positive
definite one, has a finite second moment: the variance of a coordinate that is not square integrable
is `0` by convention. -/
theorem memLp_two_id_of_covMatrix_diag_ne_zero [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] (h : ∀ i, covMatrix μ i i ≠ 0) : MemLp id 2 μ :=
  MemLp.of_eval_piLp fun i ↦ memLp_two_of_variance_ne_zero (by fun_prop) <| by
    simpa [covariance_self (by fun_prop : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ z i) μ)]
      using h i

/-- Pushing forward a real measure along `u ↦ u • v` yields the rank-one covariance matrix
`Var[id; μ] • Matrix.vecMulVec v v`. -/
@[simp]
theorem covMatrix_map_smul_const (μ : Measure ℝ) (v : EuclideanSpace ℝ ι) :
    covMatrix (μ.map (fun u : ℝ ↦ u • v)) = Var[id; μ] • Matrix.vecMulVec v v := by
  -- Without `[Fintype ι]`, `EuclideanSpace ℝ ι` lacks `BorelSpace`, `ContinuousSMul`, and
  -- `MeasurableSMul`, so `fun_prop` needs the explicit `WithLp.toLp` representation.
  have hm : Measurable (fun u : ℝ ↦ u • v) := by
    simpa using (by fun_prop : Measurable fun u : ℝ ↦ WithLp.toLp 2 (u • v.ofLp))
  ext i j
  simp only [covMatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [covariance_map_fun (by fun_prop) (by fun_prop) hm.aemeasurable]
  simp only [PiLp.smul_apply, smul_eq_mul, covariance_mul_const_left, covariance_mul_const_right]
  rw [← Function.id_def, covariance_self aemeasurable_id]
  ring

/-- For a finite measure on `EuclideanSpace ℝ ι` with finite second moment, the scalar covariance
of two inner-product projections `z ↦ ⟪x, z⟫` and `z ↦ ⟪y, z⟫` equals the bilinear form of
`covMatrix μ`. -/
theorem covariance_inner_eq_inner_covMatrix [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (x y : EuclideanSpace ℝ ι) :
    cov[fun z ↦ ⟪x, z⟫, fun z ↦ ⟪y, z⟫; μ] = ⟪x, (covMatrix μ).toEuclideanLin y⟫ := by
  rw [← covarianceBilin_apply_eq_cov hμ, covarianceBilin_eq_covMatrix μ hμ]

/-- For a finite measure on `EuclideanSpace ℝ ι` with finite second moment, the variance of the
inner-product projection `z ↦ ⟪x, z⟫` equals `⟪x, (covMatrix μ).toEuclideanLin x⟫`. -/
theorem variance_inner_eq_inner_covMatrix [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (x : EuclideanSpace ℝ ι) :
    Var[fun z ↦ ⟪x, z⟫; μ] = ⟪x, (covMatrix μ).toEuclideanLin x⟫ := by
  rw [← covariance_self (by fun_prop), covariance_inner_eq_inner_covMatrix μ hμ]

/-- For a square-integrable random vector `X` on a finite measure space, the covariance of two
scalar projections `ω ↦ ⟪x, X ω⟫` and `ω ↦ ⟪y, X ω⟫` is
`⟪x, (covMatrix (P.map X)).toEuclideanLin y⟫`. -/
theorem covariance_inner_eq_inner_covMatrix_map [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (x y : EuclideanSpace ℝ ι) :
    cov[fun ω ↦ ⟪x, X ω⟫, fun ω ↦ ⟪y, X ω⟫; P] =
      ⟪x, (covMatrix (P.map X)).toEuclideanLin y⟫ := by
  rw [← covariance_inner_eq_inner_covMatrix _ hX.id_map,
    covariance_map_fun (by fun_prop) (by fun_prop) hX.aestronglyMeasurable.aemeasurable]

/-- For a square-integrable random vector `X` on a finite measure space, the variance of the
scalar projection `ω ↦ ⟪x, X ω⟫` is `⟪x, (covMatrix (P.map X)).toEuclideanLin x⟫`. -/
theorem variance_inner_eq_inner_covMatrix_map [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (x : EuclideanSpace ℝ ι) :
    Var[fun ω ↦ ⟪x, X ω⟫; P] = ⟪x, (covMatrix (P.map X)).toEuclideanLin x⟫ := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  rw [← covariance_self (by fun_prop), covariance_inner_eq_inner_covMatrix_map hX]

/-- The mean of the quadratic form of a matrix `B` on the centred variable of a Euclidean-valued
probability measure with finite second moment is the trace of `B` times the covariance matrix. -/
theorem integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix [Fintype ι]
    [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (B : Matrix ι ι ℝ) :
    ∫ x, ⟪B.toEuclideanLin (x - ∫ y, y ∂μ), x - ∫ y, y ∂μ⟫ ∂μ = (B * covMatrix μ).trace := by
  set m := ∫ y, y ∂μ
  have hcoord (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hmean (i : ι) : m i = ∫ x, x i ∂μ :=
    eval_integral_piLp (q := 2) (fun j => (hcoord j).integrable one_le_two) i
  have hc (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι => x i - m i) 2 μ :=
    (hcoord i).sub (memLp_const _)
  have hint (j k : ι) :
      Integrable (fun x : EuclideanSpace ℝ ι => B j k * ((x k - m k) * (x j - m j))) μ :=
    ((hc k).integrable_mul (hc j)).const_mul _
  have hpt (x : EuclideanSpace ℝ ι) : ⟪B.toEuclideanLin (x - m), x - m⟫ =
      ∑ j, ∑ k, B j k * ((x k - m k) * (x j - m j)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, covMatrix_apply, covariance, hmean, hmean]

/-- The mean of the quadratic form of a matrix `B` on the centred variable of a square-integrable
Euclidean-valued random vector `X` is the trace of `B` times the covariance matrix of the law of
`X`. -/
theorem integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map [Fintype ι]
    [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (B : Matrix ι ι ℝ) :
    ∫ ω, ⟪B.toEuclideanLin (X ω - ∫ ω', X ω' ∂P), X ω - ∫ ω', X ω' ∂P⟫ ∂P =
      (B * covMatrix (P.map X)).trace := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmean : ∫ y, y ∂(P.map X) = ∫ ω', X ω' ∂P := integral_map hXm aestronglyMeasurable_id
  rw [← integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix _ hX.id_map,
    hmean, integral_map hXm (by fun_prop)]

/-- The second moment of a Euclidean-valued probability measure about a point `c` is the squared
distance from its mean to `c` plus the trace of its covariance matrix. -/
theorem integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - c‖ ^ 2 ∂μ = ‖∫ x, x ∂μ - c‖ ^ 2 + Matrix.trace (covMatrix μ) := by
  classical
  set m := ∫ x, x ∂μ
  have hc : MemLp (fun x : EuclideanSpace ℝ ι => x - m) 2 μ := hμ.sub (memLp_const m)
  have hsq : Integrable (fun x : EuclideanSpace ℝ ι => ‖x - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hc
  have hlin : Integrable (fun x : EuclideanSpace ℝ ι => 2 * ⟪x - m, m - c⟫) μ :=
    ((hc.integrable one_le_two).inner_const (m - c)).const_mul 2
  have hcov : ∫ x, ‖x - m‖ ^ 2 ∂μ = Matrix.trace (covMatrix μ) := by
    simpa [real_inner_self_eq_norm_sq] using
      integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ hμ 1
  have hmean : ∫ x, ⟪x - m, m - c⟫ ∂μ = 0 := by
    have h0 : ∫ x, x - m ∂μ = 0 := by
      rw [integral_sub (f := fun x => x) (hμ.integrable one_le_two) (integrable_const m),
        integral_const,
        probReal_univ, one_smul]
      exact sub_self m
    simp_rw [real_inner_comm (m - c)]
    rw [integral_inner (hc.integrable one_le_two), h0, inner_zero_right]
  calc ∫ x, ‖x - c‖ ^ 2 ∂μ = ∫ x, ‖x - m‖ ^ 2 + 2 * ⟪x - m, m - c⟫ + ‖m - c‖ ^ 2 ∂μ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [← norm_add_sq_real, sub_add_sub_cancel]
    _ = ‖m - c‖ ^ 2 + Matrix.trace (covMatrix μ) := by
        rw [integral_add (f := fun x => ‖x - m‖ ^ 2 + 2 * ⟪x - m, m - c⟫) (hsq.add hlin)
          (integrable_const _), integral_add hsq hlin, integral_const_mul, hmean, hcov,
          integral_const, probReal_univ, one_smul]
        ring

section IsometryInvariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- For a measure with finite second moment invariant under every linear isometry, the variance
in a direction depends only on the length of the direction vector. -/
private lemma covarianceBilin_self_eq_of_norm_eq [IsFiniteMeasure μ]
    (hμ : ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ) (h : MemLp id 2 μ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    covarianceBilin μ x x = covarianceBilin μ y y := by
  -- The reflection exchanging `x` and `y` is an isometry whose adjoint sends `y` to `x`.
  set f := (ℝ ∙ (x - y))ᗮ.reflection
  have hfy : f.symm y = x := by
    rw [LinearIsometryEquiv.symm_apply_eq, Submodule.reflection_sub hxy]
  have := covarianceBilin_map h (f : E →L[ℝ] E) y y
  simp only [LinearIsometryEquiv.adjoint_eq_symm] at this
  simpa [hμ f, hfy] using this.symm

/-- **Covariance of an isotropic law.** A finite measure on a finite-dimensional real inner
product space that is invariant under every linear isometry has covariance a multiple of the inner
product, the multiple being the second moment divided by the dimension. No moment hypothesis is
needed: without a finite second moment both sides vanish. -/
theorem covarianceBilin_eq_smul_innerSL [IsFiniteMeasure μ]
    (hμ : ∀ f : E ≃ₗᵢ[ℝ] E, μ.map f = μ) :
    covarianceBilin μ = ((∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E) • innerSL ℝ := by
  by_cases h : MemLp id 2 μ
  swap
  · have : ¬ Integrable (fun x ↦ ‖x‖ ^ 2) μ := by
      rwa [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id] at h
    rw [covarianceBilin_of_not_memLp h, integral_undef this]
    ext
    simp
  rcases subsingleton_or_nontrivial E with hE | hE
  · ext x y
    simp [Subsingleton.elim x 0]
  -- Invariance under `-1` makes the mean vanish, so covariance is the second-moment form.
  have hm : ∫ x, x ∂μ = 0 := by
    have : μ.IsNegInvariant := ⟨hμ (LinearIsometryEquiv.neg ℝ)⟩
    exact integral_eq_zero_of_odd (Filter.Eventually.of_forall fun _ ↦ rfl)
  set Q : E → ℝ := fun x ↦ covarianceBilin μ x x
  set d := Module.finrank ℝ E
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  set b := stdOrthonormalBasis ℝ E
  set e := b ⟨0, Module.finrank_pos⟩
  have he : ‖e‖ = 1 := b.orthonormal.1 _
  -- Summing the common value of `Q` over an orthonormal basis gives the second moment.
  have htrace : (d : ℝ) * Q e = ∫ x, ‖x‖ ^ 2 ∂μ := by
    have hQb : ∀ i, Q (b i) = Q e := fun i ↦
      covarianceBilin_self_eq_of_norm_eq hμ h (by rw [b.orthonormal.1 i, he])
    have hint : ∀ i, Integrable (fun z ↦ ⟪b i, z⟫ ^ 2) μ := fun i ↦ by
      have := ((innerSL ℝ (b i)).comp_memLp' h).integrable_mul ((innerSL ℝ (b i)).comp_memLp' h)
      simpa [sq, Pi.mul_def] using this
    calc (d : ℝ) * Q e = ∑ i, Q (b i) := by simp [hQb, d]
      _ = ∫ x, ∑ i, ⟪b i, x⟫ ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ hint i]
        simp [Q, covarianceBilin_apply h, hm, sq]
      _ = ∫ x, ‖x‖ ^ 2 ∂μ := by simp_rw [b.sum_sq_inner_right]
  have hQ : ∀ x, Q x = ‖x‖ ^ 2 * Q e := fun x ↦ by
    have := covarianceBilin_self_eq_of_norm_eq hμ h (x := x) (y := ‖x‖ • e)
      (by simp [norm_smul, he])
    simp only [Q, this, map_smul, smul_apply, smul_eq_mul]
    ring
  -- Polarization recovers the bilinear form from the quadratic form `Q`.
  ext x y
  have hpol : Q (x + y) = Q x + 2 * covarianceBilin μ x y + Q y := by
    simp only [Q, map_add, add_apply, covarianceBilin_comm y x]
    ring
  have hxy : covarianceBilin μ x y = Q e * ⟪x, y⟫ := by
    rw [hQ, hQ x, hQ y, norm_add_sq_real] at hpol
    linarith
  rw [hxy, ← htrace, smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hd]

end IsometryInvariant

end TauCeti

namespace MeasureTheory

open scoped Matrix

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
    simpa only [← EuclideanSpace.ofLp_dotProduct_ofLp, WithLp.ofLp_toLp,
      Matrix.ofLp_toLpLin] using
      TauCeti.covariance_inner_eq_inner_covMatrix_map hβ (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  -- Write the two variables as sums of functions, for bilinearity.
  change cov[(fun ω ↦ u ⬝ᵥ WithLp.ofLp (β ω)) + X, (fun ω ↦ v ⬝ᵥ WithLp.ofLp (β ω)) + Y; P] = _
  rw [covariance_add_left (hD u) hX ((hD v).add hY), covariance_add_right (hD u) (hD v) hY,
    covariance_add_right hX (hD v) hY, hDD, hDE hY hβY, covariance_comm X, hDE hX hβX]
  ring

end MeasureTheory
