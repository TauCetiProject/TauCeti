/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Probability.Moments.CenteredCovariance
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.SecondOrder
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Positive.Determinant
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Moments.Covariance.Operator

/-!
# Isotropic position of a random vector

A random vector `X` in a finite-dimensional real inner product space `F` is *isotropic* when it
is centred with the identity as covariance operator,
`TauCeti.IsCenteredWithCovariance X LinearMap.id P`: every coordinate `⟪u, X⟫` has mean zero and
`∫ ⟪u, X⟫ ⟪v, X⟫ ∂P = ⟪u, v⟫`. For `X = id` and `P = μ` this says that the measure `μ` is
isotropic: its barycenter is `0` and its covariance is the identity.

This file shows that, under a probability measure, a square-integrable random vector has an affine
image in isotropic position exactly when its covariance is positive definite, that is, when every
nonzero coordinate `⟪u, X⟫` has positive variance
(`TauCeti.exists_affineEquiv_isCenteredWithCovariance_id_iff`), and that this isotropic image is
unique up to a linear isometry (`TauCeti.IsCenteredWithCovariance.comp_affineEquiv_id_iff`,
`TauCeti.IsCenteredWithCovariance.exists_linearIsometryEquiv_comp_eq`, and
`TauCeti.IsCenteredWithCovariance.exists_linearIsometryEquiv_comp_eq_of_map` for measures).
If `S` is the covariance operator of `X` and `m` its mean, one isotropic image is
`S^{-1/2} (X - m)`.

For a square-integrable `X` under a probability measure, the covariance is positive definite
whenever the law of `X` is absolutely continuous with respect to a Haar measure, since hyperplanes
are Haar-null (`TauCeti.variance_inner_pos_of_absolutelyContinuous`). This applies in particular
to log-concave probability measures, whose isotropic position is the normalization under which
their geometry (thin-shell estimates, the isotropic constant) is studied.

A centred random vector whose covariance is a scalar multiple of the identity has the least second
moment among its images under affine maps with linear part of determinant at least `1` in absolute
value, and if the scalar is positive then equality holds only for linear isometries. This is the
probabilistic form of a minimum property due to Milman and Pajor for convex bodies, and it is the
arithmetic-geometric mean inequality for the eigenvalues of `B B†`, where `B` is the linear part of
the affine map.

## Main results

* `TauCeti.isCenteredWithCovariance_sub_integral`: a square-integrable random vector minus its
  mean is centred, with covariance operator its centered covariance operator.
* `TauCeti.IsCenteredWithCovariance.centeredCovariance_eq`: conversely, a centred random vector with
  covariance operator `S` has centered covariance operator `S`.
* `TauCeti.exists_affineEquiv_isCenteredWithCovariance_id_iff`: an affine bijection `T` with
  `T ∘ X` isotropic exists exactly when every nonzero coordinate of `X` has positive variance.
* `TauCeti.IsCenteredWithCovariance.comp_affineEquiv_id_iff`: an affine bijection keeps an
  isotropic random vector isotropic exactly when it is a linear isometry.
* `TauCeti.IsCenteredWithCovariance.exists_linearIsometryEquiv_comp_eq`: two affine bijections
  putting `X` in isotropic position differ by a linear isometry.
* `TauCeti.IsCenteredWithCovariance.exists_linearIsometryEquiv_comp_eq_of_map`: the same for
  measures: two affine bijections whose images of a probability measure are isotropic differ by a
  linear isometry.
* `TauCeti.IsCenteredWithCovariance.integral_norm_sq_le_integral_norm_sq_comp_affineMap` and
  `TauCeti.IsCenteredWithCovariance.integral_norm_sq_comp_affineMap_eq_iff`: if `X` is centred with
  covariance operator `σ² • id` and the linear part of the affine map `T` has determinant at least
  `1` in absolute value, then `∫ ‖X‖² ≤ ∫ ‖T X‖²`, with equality for `σ ≠ 0` only when `T` is a
  linear isometry.
* `TauCeti.variance_inner_pos_of_absolutelyContinuous`: under a nonzero finite measure, a random
  vector whose law is absolutely continuous with respect to a Haar measure has positive variance
  in every direction in which it is square integrable.
* `TauCeti.posDef_covMatrix_of_absolutelyContinuous`: a nonzero finite measure on a Euclidean space
  with a finite second moment and a Haar density has a positive definite covariance matrix.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.3.
* V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit ball
  of a normed n-dimensional space*, GAFA Seminar 1987–88, Lecture Notes in Mathematics 1376,
  Springer, 1989, 64–104.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω F G G' : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] {P : Measure Ω} {X : Ω → F}

/-- Under a probability measure, a square-integrable random element `Y` of a Hilbert space minus its
mean is centred, with covariance operator the centered covariance operator
`TauCeti.centeredCovariance P Y`. -/
theorem isCenteredWithCovariance_sub_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [IsProbabilityMeasure P] {Y : Ω → H} (hY : MemLp Y 2 P) :
    IsCenteredWithCovariance (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) (centeredCovariance P Y : H →ₗ[ℝ] H)
      P where
  memLp := hY.sub_integral
  integral_inner u := by
    rw [integral_inner (hY.sub_integral.integrable one_le_two),
      integral_sub (hY.integrable one_le_two) (integrable_const _)]
    simp
  integral_inner_mul_inner u v := by
    rw [ContinuousLinearMap.coe_coe, real_inner_comm, inner_centeredCovariance_apply P hY]
    simp_rw [real_inner_comm _ u, real_inner_comm _ v, mul_comm]

/-- The centered covariance operator `TauCeti.centeredCovariance P Y` of a centred random element
`Y` with covariance operator `S` is `S`. -/
theorem IsCenteredWithCovariance.centeredCovariance_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {Y : Ω → H} {S : H →ₗ[ℝ] H} (h : IsCenteredWithCovariance Y S P) :
    (centeredCovariance P Y : H →ₗ[ℝ] H) = S := by
  have h0 : ∫ ω, Y ω ∂P = 0 := by
    by_cases hY : Integrable Y P
    · exact integral_eq_zero_of_forall_integral_inner_eq_zero ℝ Y hY h.integral_inner
    · exact integral_undef hY
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.coe_coe, centeredCovariance_def]
  simp only [h0, sub_zero]
  rw [h.memLp.covarianceOperator_map_inner, h.integral_inner_mul_inner, ← h.isSymmetric]

/-- **Isotropic position.** Under a probability measure, a square-integrable random vector `X` in
a finite-dimensional space has an affine image `T ∘ X` that is centred with the identity as
covariance operator if and only if its covariance is positive definite: every coordinate
`⟪u, X⟫` with `u ≠ 0` has positive variance. -/
theorem exists_affineEquiv_isCenteredWithCovariance_id_iff [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) :
    (∃ T : F ≃ᵃ[ℝ] F, IsCenteredWithCovariance (fun ω ↦ T (X ω)) LinearMap.id P) ↔
      ∀ u : F, u ≠ 0 → 0 < Var[fun ω ↦ ⟪u, X ω⟫; P] := by
  constructor
  · rintro ⟨T, hT⟩ u hu
    -- `X = T⁻¹ (T X) = T⁻¹ 0 + L (T X)`, where `L` is the linear part of `T⁻¹`.
    set L : F →ₗ[ℝ] F := T.symm.linear.toLinearMap
    have hXeq : (fun ω ↦ ⟪u, X ω⟫) = fun ω ↦ ⟪u, T.symm 0 + L (T (X ω))⟫ := by
      funext ω
      simpa [L, add_comm] using congrArg (⟪u, ·⟫) (T.symm.map_vadd 0 (T (X ω)))
    -- The variance of `⟪u, X⟫` is `‖L† u‖²`, which is positive because `L†` is injective.
    have hLu : L.adjoint u ≠ 0 := by
      have h := T.symm.linear.toContinuousLinearEquiv.adjoint_bijective.1.ne hu
      rwa [map_zero, ← ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_toLinearMap] at h
    rw [hXeq, (hT.comp L).variance_inner_add, LinearMap.id_comp, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_left]
    exact real_inner_self_pos.2 hLu
  · intro hpos
    borelize F
    set S := centeredCovariance P X
    have hS := isCenteredWithCovariance_sub_integral hX
    set m := ∫ ω, X ω ∂P
    -- The covariance operator `S` is positive definite.
    have hSpos (v : F) (hv : v ≠ 0) : 0 < ⟪v, S v⟫ := by
      have h := hS.variance_inner_add m v
      simp only [add_sub_cancel] at h
      exact h ▸ hpos v hv
    obtain ⟨e, he⟩ := exists_continuousLinearEquiv_inner_map_map (𝕜 := ℝ) S hS.isSymmetric
      (fun v hv ↦ by simpa [real_inner_comm] using hSpos v hv)
    -- `B = e†` normalizes the covariance: `B S B† = e† S e = id`.
    set B : F →ₗ[ℝ] F := (ContinuousLinearMap.adjoint (e : F →L[ℝ] F)).toLinearMap
    have hB : B ∘ₗ (S : F →ₗ[ℝ] F) ∘ₗ B.adjoint = LinearMap.id := by
      refine LinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
      simpa [B, ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm] using he v u
    set T : F ≃ᵃ[ℝ] F :=
      (AffineEquiv.vaddConst ℝ m).symm.trans e.adjointEquiv.toLinearEquiv.toAffineEquiv
    refine ⟨T, ?_⟩
    have h := hS.comp B
    rw [hB] at h
    convert h using 2 with ω
    simp [T, B]

namespace IsCenteredWithCovariance

/-- **Uniqueness of isotropic position.** Under a probability measure, an affine bijection `T`
sends an isotropic random vector `X` (centred, with the identity as covariance operator) to an
isotropic random vector if and only if `T` is a linear isometry. -/
theorem comp_affineEquiv_id_iff [IsProbabilityMeasure P]
    (hX : IsCenteredWithCovariance X LinearMap.id P) (T : F ≃ᵃ[ℝ] G) :
    IsCenteredWithCovariance (fun ω ↦ T (X ω)) LinearMap.id P ↔ ∃ U : F ≃ₗᵢ[ℝ] G, ⇑T = U := by
  have : FiniteDimensional ℝ G := T.linear.finiteDimensional
  set L : F →ₗ[ℝ] G := T.linear.toLinearMap
  have hdec (x : F) : T x = T 0 + L x := by simpa [L, add_comm] using T.map_vadd 0 x
  constructor
  · intro hT
    -- `T X` has mean `T 0`, so `T 0 = 0`.
    have h0 : T 0 = 0 := by
      have h := (hX.comp L).integral_inner_add (T 0) (T 0)
      simp only [← hdec, hT.integral_inner] at h
      exact inner_self_eq_zero.1 h.symm
    have hTL : (fun ω ↦ T (X ω)) = fun ω ↦ L (X ω) := by
      funext ω
      rw [hdec, h0, zero_add]
    -- `L X` has covariance operator `L L†`, which must be the identity.
    have hLL : L ∘ₗ L.adjoint = LinearMap.id := by
      have h := (hX.comp L).unique (hTL ▸ hT)
      rwa [LinearMap.id_comp] at h
    -- Since `L` is bijective, also `L† L = id`, so `L` preserves inner products.
    have hinner (x y : F) : ⟪L x, L y⟫ = ⟪x, y⟫ := by
      have hy : L.adjoint (L y) = y := T.linear.injective (LinearMap.congr_fun hLL (L y))
      rw [← LinearMap.adjoint_inner_right, hy]
    exact ⟨T.linear.isometryOfInner hinner, funext fun x ↦ by simp [hdec x, h0, L]⟩
  · rintro ⟨U, hU⟩
    have h1 : IsCenteredWithCovariance X ((1 : ℝ) • LinearMap.id) P := by rwa [one_smul]
    simpa [hU] using h1.comp_linearIsometryEquiv U

/-- **Isotropic position is unique up to a linear isometry.** Under a probability measure, if two
affine bijections `T₁` and `T₂` both put the random vector `X` in isotropic position, then
`T₂ = U ∘ T₁` for a linear isometry `U`. -/
theorem exists_linearIsometryEquiv_comp_eq [IsProbabilityMeasure P] {T₁ : F ≃ᵃ[ℝ] G}
    {T₂ : F ≃ᵃ[ℝ] G'} (h₁ : IsCenteredWithCovariance (fun ω ↦ T₁ (X ω)) LinearMap.id P)
    (h₂ : IsCenteredWithCovariance (fun ω ↦ T₂ (X ω)) LinearMap.id P) :
    ∃ U : G ≃ₗᵢ[ℝ] G', ⇑T₂ = U ∘ T₁ := by
  have : FiniteDimensional ℝ G := T₁.linear.finiteDimensional
  obtain ⟨U, hU⟩ := (h₁.comp_affineEquiv_id_iff (T₁.symm.trans T₂)).1 (by simpa using h₂)
  exact ⟨U, funext fun x ↦ by simpa using congr_fun hU (T₁ x)⟩

/-- **Isotropic position of a measure is unique up to a linear isometry.** If two affine
bijections `T₁` and `T₂` both send a probability measure `μ` on `F` to an isotropic measure
(centred, with the identity as covariance operator), then `T₂ = U ∘ T₁` for a linear isometry
`U`. -/
theorem exists_linearIsometryEquiv_comp_eq_of_map [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G'] {μ : Measure F}
    [IsProbabilityMeasure μ] {T₁ : F ≃ᵃ[ℝ] G} {T₂ : F ≃ᵃ[ℝ] G'}
    (h₁ : IsCenteredWithCovariance id LinearMap.id (μ.map T₁))
    (h₂ : IsCenteredWithCovariance id LinearMap.id (μ.map T₂)) :
    ∃ U : G ≃ₗᵢ[ℝ] G', ⇑T₂ = U ∘ T₁ := by
  have : FiniteDimensional ℝ G := T₁.linear.finiteDimensional
  have : FiniteDimensional ℝ G' := T₂.linear.finiteDimensional
  have hT₁ : Continuous T₁ := T₁.toAffineMap.continuous_of_finiteDimensional
  have hT₂ : Continuous T₂ := T₂.toAffineMap.continuous_of_finiteDimensional
  exact exists_linearIsometryEquiv_comp_eq (X := id)
    ((isCenteredWithCovariance_id_map_iff hT₁.aemeasurable).1 h₁)
    ((isCenteredWithCovariance_id_map_iff hT₂.aemeasurable).1 h₂)

/-- **Scalar covariance minimizes the second moment.** Let `X` be a centred random vector whose
covariance operator is a multiple `σ ^ 2 • id` of the identity. Every affine map `T` whose linear
part has determinant at least `1` in absolute value satisfies `∫ ‖X‖² ∂P ≤ ∫ ‖T X‖² ∂P`. -/
theorem integral_norm_sq_le_integral_norm_sq_comp_affineMap [IsProbabilityMeasure P] {σ : ℝ}
    (hX : IsCenteredWithCovariance X (σ ^ 2 • LinearMap.id) P) {T : F →ᵃ[ℝ] F}
    (hT : 1 ≤ |LinearMap.det T.linear|) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ ∫ ω, ‖T (X ω)‖ ^ 2 ∂P := by
  set B : F →ₗ[ℝ] F := T.linear
  -- The arithmetic-geometric mean inequality for the eigenvalues of `B B†`.
  have htr : (finrank ℝ F : ℝ) ≤ LinearMap.trace ℝ F (B ∘ₗ B.adjoint) := by
    have hdet : 1 ≤ LinearMap.det (B ∘ₗ B.adjoint) := by
      rwa [LinearMap.det_comp, LinearMap.det_adjoint, star_trivial, ← sq, one_le_sq_iff_one_le_abs]
    have h := B.isPositive_self_comp_adjoint.finrank_mul_re_det_rpow_le_re_trace
    rw [RCLike.re_to_real, RCLike.re_to_real] at h
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hdet (by positivity))).trans h
  calc ∫ ω, ‖X ω‖ ^ 2 ∂P = σ ^ 2 * finrank ℝ F := by simp [hX.integral_norm_sq]
    _ ≤ σ ^ 2 * LinearMap.trace ℝ F (B ∘ₗ B.adjoint) + ‖T 0‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left htr (sq_nonneg σ), sq_nonneg ‖T 0‖]
    _ = ∫ ω, ‖T (X ω)‖ ^ 2 ∂P := (hX.integral_norm_sq_comp_affineMap_of_smul_id T).symm

/-- **Equality in the minimality of scalar covariance.** Let `X` be a centred random vector whose
covariance operator is a nonzero multiple `σ ^ 2 • id` of the identity. An affine map `T` whose
linear part has determinant at least `1` in absolute value satisfies `∫ ‖T X‖² ∂P = ∫ ‖X‖² ∂P` if
and only if it is a linear isometry. -/
theorem integral_norm_sq_comp_affineMap_eq_iff [IsProbabilityMeasure P] {σ : ℝ} (hσ : σ ≠ 0)
    (hX : IsCenteredWithCovariance X (σ ^ 2 • LinearMap.id) P) {T : F →ᵃ[ℝ] F}
    (hT : 1 ≤ |LinearMap.det T.linear|) :
    ∫ ω, ‖T (X ω)‖ ^ 2 ∂P = ∫ ω, ‖X ω‖ ^ 2 ∂P ↔ ∃ U : F ≃ₗᵢ[ℝ] F, ⇑T = U := by
  refine ⟨fun heq ↦ ?_, fun ⟨U, hU⟩ ↦ by simp [hU]⟩
  set B : F →ₗ[ℝ] F := T.linear
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hXn : ∫ ω, ‖X ω‖ ^ 2 ∂P = σ ^ 2 * finrank ℝ F := by simp [hX.integral_norm_sq]
  have hTB := hX.integral_norm_sq_comp_affineMap_of_smul_id T
  -- The translation part does not contribute: `B X` already has at least the second moment of `X`.
  have hle : σ ^ 2 * finrank ℝ F ≤ σ ^ 2 * LinearMap.trace ℝ F (B ∘ₗ B.adjoint) := by
    have h := hX.integral_norm_sq_le_integral_norm_sq_comp_affineMap (T := B.toAffineMap)
      (by simpa using hT)
    rw [hXn, hX.integral_norm_sq_comp_affineMap_of_smul_id B.toAffineMap] at h
    simpa using h
  have h0 : T 0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have htr : LinearMap.trace ℝ F (B ∘ₗ B.adjoint) ≤ finrank ℝ F :=
    le_of_mul_le_mul_left (by linarith [sq_nonneg ‖T 0‖]) hσ2
  -- The determinant–trace inequality bounds the determinant of `B B†` by `1`.
  have hdet : LinearMap.det (B ∘ₗ B.adjoint) = 1 := by
    refine le_antisymm ?_ ?_
    · simpa using B.isPositive_self_comp_adjoint.re_det_le_one_of_re_trace_le_finrank
        (by rwa [RCLike.re_to_real])
    · rwa [LinearMap.det_comp, LinearMap.det_adjoint, star_trivial, ← sq, one_le_sq_iff_one_le_abs]
  -- By the equality case of the arithmetic-geometric mean inequality, `B B† = id`.
  have hBB : B * B.adjoint = 1 :=
    B.isPositive_self_comp_adjoint.eq_one_of_re_det_eq_one_of_re_trace_le_finrank
      (by rw [hdet, RCLike.one_re]) (by rwa [RCLike.re_to_real])
  have hinner (x y : F) : ⟪B x, B y⟫ = ⟪x, y⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← mul_apply_eq_comp, mul_eq_one_comm.1 hBB,
      one_apply_eq_self]
  refine ⟨(B.isometryOfInner hinner).toLinearIsometryEquiv rfl, funext fun x ↦ ?_⟩
  simpa [h0, B] using T.map_vadd 0 x

end IsCenteredWithCovariance

/-- Under a nonzero finite measure, a random vector whose law is absolutely continuous with respect
to a Haar measure has positive variance in every direction `u ≠ 0` in which it is square
integrable: otherwise it would lie almost surely on a hyperplane `{⟪u, ·⟫ = c}`, which is
Haar-null. -/
theorem variance_inner_pos_of_absolutelyContinuous [MeasurableSpace F] [BorelSpace F]
    [IsFiniteMeasure P] (hP : P ≠ 0) (hX : AEMeasurable X P) {ρ : Measure F}
    [ρ.IsAddHaarMeasure] (hac : P.map X ≪ ρ) {u : F} (hu : u ≠ 0)
    (hXu : MemLp (fun ω ↦ ⟪u, X ω⟫) 2 P) : 0 < Var[fun ω ↦ ⟪u, X ω⟫; P] := by
  refine (variance_nonneg _ _).lt_of_ne' fun h0 ↦ hP ?_
  set c := ∫ ω, ⟪u, X ω⟫ ∂P
  have hnull : P (X ⁻¹' {z | ⟪z, u⟫ = c}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hX
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact hac (Measure.addHaar_setOf_inner_eq ρ hu c)
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [ae_eq_integral_of_variance_eq_zero hXu h0,
      measure_eq_zero_iff_ae_notMem.1 hnull] with _ h1 h2
    exact h2 (by simpa [real_inner_comm] using h1)
  exact ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hfalse)

/-- The covariance matrix of a nonzero finite measure on `EuclideanSpace ℝ ι` with a finite second
moment that is absolutely continuous with respect to a Haar measure is positive definite. -/
theorem posDef_covMatrix_of_absolutelyContinuous {ι : Type*} [Fintype ι]
    {μ ρ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure] (hμ0 : μ ≠ 0)
    (hμ : MemLp id 2 μ) (hac : μ ≪ ρ) : (covMatrix μ).PosDef := by
  classical
  refine .of_dotProduct_mulVec_pos (isHermitian_covMatrix μ) fun x hx ↦ ?_
  have h := variance_inner_pos_of_absolutelyContinuous (X := id) (ρ := ρ) hμ0
    aemeasurable_id (by rwa [Measure.map_id]) (u := WithLp.toLp 2 x) (by simpa using hx)
    (hμ.const_inner _)
  simp only [id_eq] at h
  rw [variance_inner_eq_inner_covMatrix μ hμ] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

end TauCeti
