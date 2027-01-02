/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Body.IsotropicPosition
public import TauCeti.Probability.Moments.CenteredCovariance
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Constructions.BorelSpace.AffineEquiv
import TauCeti.MeasureTheory.Function.EssSup.RNDeriv
import TauCeti.MeasureTheory.Measure.Haar.AffineEquiv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Uniform.EssSup
import TauCeti.Probability.Moments.IsotropicPosition

/-!
# The isotropic constant of a measure

The *isotropic constant* of a probability measure `μ` with density `f` on a real inner product space
of dimension `n` is
`L_μ = (ess sup f) ^ (1 / n) * (det Cov μ) ^ (1 / (2 n))`
(`MeasureTheory.Measure.isotropicConstant`). It is the affine invariant scale of `μ`: an affine
bijection of determinant `d` divides `ess sup f` by `|d|` and multiplies `det Cov μ` by `d ^ 2`.
In isotropic position, where `μ` is centred with the identity as covariance, `L_μ` is
`(ess sup f) ^ (1 / n)`.

The isotropic constant `L_K` of a convex body `K` is that of its uniform probability measure,
`(volume[|K]).isotropicConstant`. When `K` is in isotropic position in Bourgain's normalization,
`TauCeti.IsInIsotropicPosition K L`, and `n ≥ 1`, it is the constant `L`; in dimension zero it is
`1`, whatever `L` is. In both cases `n * L_K ^ 2 = ∫ x in K, ‖x‖ ^ 2`.
Whether `L_K` is bounded above independently of the dimension is the slicing problem.

## Main definitions

* `MeasureTheory.Measure.isotropicConstant μ`: the isotropic constant `L_μ`.

## Main results

* `OrthonormalBasis.isotropicConstant_eq_det_covarianceBilin`: `L_μ` in terms of the covariance
  matrix in an orthonormal basis.
* `MeasureTheory.Measure.isotropicConstant_of_essSup_eq_top` and
  `MeasureTheory.Measure.isotropicConstant_of_not_memLp`: in positive dimension, `L_μ = 0` when the
  density is not essentially bounded or the second moment is infinite.
* `MeasureTheory.Measure.isotropicConstant_map_affineEquiv`: affine invariance, also between
  different spaces; `AffineEquiv.isotropicConstant_cond_image` is the case of uniform measures.
* `TauCeti.IsCenteredWithCovariance.isotropicConstant_eq` and
  `TauCeti.IsCenteredWithCovariance.isotropicConstant_eq_mul`: its value when the covariance is
  the identity, or a multiple of it.
* `TauCeti.IsInIsotropicPosition.isotropicConstant_eq_of_image`: if an affine image of `K` is in
  isotropic position with constant `L`, in positive dimension, then `L_K = L`.
* `TauCeti.IsInIsotropicPosition.finrank_mul_isotropicConstant_sq`: `n L_K² = ∫ x in K, ‖x‖²` in
  isotropic position.

## References

* V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit
  ball of a normed n-dimensional space*, in *Geometric Aspects of Functional Analysis (1987–88)*,
  Lecture Notes in Mathematics 1376, Springer, 1989, pp. 64–104.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Chapters 2 and 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module TauCeti
open scoped ENNReal RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

namespace MeasureTheory.Measure

/-- **The isotropic constant** of a probability measure `μ` with density `f = dμ/dx` on a real inner
product space of dimension `n`: `(ess sup f) ^ (1 / n) * (det Cov μ) ^ (1 / (2 n))`, where `Cov μ`
is the centered covariance operator of `μ`. It is a real number: it is `0` in positive dimension
when `f` is not essentially bounded or the second moment of `μ` is infinite. -/
def isotropicConstant (μ : Measure E) : ℝ :=
  (essSup (μ.rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ *
    LinearMap.det (centeredCovariance μ id : E →ₗ[ℝ] E) ^ (2 * (finrank ℝ E : ℝ))⁻¹

/-- The defining formula of the isotropic constant. -/
theorem isotropicConstant_def (μ : Measure E) :
    μ.isotropicConstant = (essSup (μ.rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ *
      LinearMap.det (centeredCovariance μ id : E →ₗ[ℝ] E) ^ (2 * (finrank ℝ E : ℝ))⁻¹ :=
  (rfl)

/-- The isotropic constant of the measure of density `f`, in terms of `f`. -/
theorem _root_.AEMeasurable.isotropicConstant_withDensity {f : E → ℝ≥0∞} (hf : AEMeasurable f) :
    (volume.withDensity f).isotropicConstant = (essSup f volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ *
      LinearMap.det (centeredCovariance (volume.withDensity f) id : E →ₗ[ℝ] E) ^
        (2 * (finrank ℝ E : ℝ))⁻¹ := by
  rw [isotropicConstant_def, essSup_congr_ae (rnDeriv_withDensity₀ volume hf)]

/-- The isotropic constant of a measure in terms of Mathlib's covariance bilinear form: the
determinant of the covariance can be computed in any orthonormal basis `b`. -/
theorem _root_.OrthonormalBasis.isotropicConstant_eq_det_covarianceBilin {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (μ : Measure E) :
    μ.isotropicConstant = (essSup (μ.rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ *
      Matrix.det (Matrix.of fun i j ↦ covarianceBilin μ (b i) (b j)) ^
        (2 * (finrank ℝ E : ℝ))⁻¹ := by
  rw [isotropicConstant_def, b.det_centeredCovariance_id]

/-- The isotropic constant is nonnegative. -/
@[simp]
theorem isotropicConstant_nonneg (μ : Measure E) : 0 ≤ μ.isotropicConstant :=
  mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg (isPositive_centeredCovariance μ id).toLinearMap.det_nonneg _)

/-- In dimension zero the isotropic constant is `1`. -/
@[simp]
theorem isotropicConstant_of_subsingleton [Subsingleton E] (μ : Measure E) :
    μ.isotropicConstant = 1 := by
  simp [isotropicConstant_def, finrank_zero_of_subsingleton]

/-- In positive dimension the isotropic constant of the zero measure is `0`. -/
@[simp]
theorem isotropicConstant_zero [Nontrivial E] : (0 : Measure E).isotropicConstant = 0 := by
  have h0 : essSup ((0 : Measure E).rnDeriv volume) volume = 0 :=
    ENNReal.essSup_eq_zero_iff.2 (rnDeriv_zero _)
  simp [isotropicConstant_def, h0, finrank_pos.ne']

/-- In positive dimension the isotropic constant of a measure whose density is not essentially
bounded is `0`. -/
theorem isotropicConstant_of_essSup_eq_top [Nontrivial E] {μ : Measure E}
    (h : essSup (μ.rnDeriv volume) volume = ∞) : μ.isotropicConstant = 0 := by
  simp [isotropicConstant_def, h, finrank_pos.ne']

/-- In positive dimension the isotropic constant of a measure with an infinite second moment is
`0`. -/
theorem isotropicConstant_of_not_memLp [Nontrivial E] {μ : Measure E} (h : ¬ MemLp id 2 μ) :
    μ.isotropicConstant = 0 := by
  simp [isotropicConstant_def, centeredCovariance_of_not_memLp μ aemeasurable_id h,
    finrank_pos.ne']

/-! ### Affine invariance -/

/-- Affine invariance for a bijection of one space: the determinants of the density and of the
covariance compensate. -/
private theorem isotropicConstant_map_affineEquiv_self (μ : Measure E) [IsProbabilityMeasure μ]
    (T : E ≃ᵃ[ℝ] E) : (μ.map T).isotropicConstant = μ.isotropicConstant := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  set d := LinearMap.det (T.linear : E →ₗ[ℝ] E)
  have hd : d ≠ 0 := T.linear.isUnit_det'.ne_zero
  have hvol : volume.map T = ENNReal.ofReal |d⁻¹| • (volume : Measure E) := by
    have hT : ⇑T = fun x ↦ T 0 + T.linear.toContinuousLinearEquiv x :=
      funext fun x ↦ by simpa [add_comm] using T.map_vadd 0 x
    rw [hT]
    exact map_affine_addHaar_eq_smul volume T.linear.toContinuousLinearEquiv (T 0)
  have hM := T.measurableEmbedding_of_finiteDimensional.essSup_rnDeriv_map μ volume
    (by simpa using hd) ENNReal.ofReal_ne_top hvol
  have hD : 0 ≤ LinearMap.det (centeredCovariance μ id : E →ₗ[ℝ] E) :=
    (isPositive_centeredCovariance μ id).toLinearMap.det_nonneg
  have hpow : (d ^ 2) ^ (2 * (finrank ℝ E : ℝ))⁻¹ = |d| ^ (finrank ℝ E : ℝ)⁻¹ := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg d)]
    congr 1
    field_simp
    norm_num
  -- The density factor is divided by `|d| ^ (1 / n)`, and the covariance factor multiplied by it.
  have hdens : (essSup ((μ.map T).rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ =
      (|d| ^ (finrank ℝ E : ℝ)⁻¹)⁻¹ *
        (essSup (μ.rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ := by
    rw [hM, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) ENNReal.toReal_nonneg, abs_inv, Real.inv_rpow (abs_nonneg d)]
  have hdet : LinearMap.det (centeredCovariance (μ.map T) id : E →ₗ[ℝ] E) =
      d ^ 2 * LinearMap.det (centeredCovariance μ id : E →ₗ[ℝ] E) := by
    rw [μ.centeredCovariance_map_affineEquiv]
    simp only [LinearMap.det_comp, LinearMap.det_adjoint, star_trivial]
    ring
  have hne : |d| ^ (finrank ℝ E : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hd) _).ne'
  rw [isotropicConstant_def, isotropicConstant_def, hdens, hdet, Real.mul_rpow (sq_nonneg d) hD,
    hpow, mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul]

/-- Affine invariance for a linear isometry between two spaces. -/
private theorem isotropicConstant_map_linearIsometryEquiv (μ : Measure E) [IsProbabilityMeasure μ]
    (U : E ≃ₗᵢ[ℝ] F) : (μ.map U).isotropicConstant = μ.isotropicConstant := by
  have hM := U.toHomeomorph.measurableEmbedding.essSup_rnDeriv_map μ volume (ν' := volume)
    one_ne_zero ENNReal.one_ne_top (by
      rw [one_smul, LinearIsometryEquiv.coe_toHomeomorph, U.measurePreserving.map_eq])
  have hC : (centeredCovariance (μ.map U) id : F →ₗ[ℝ] F) =
      U.toLinearEquiv.toLinearMap ∘ₗ (centeredCovariance μ id : E →ₗ[ℝ] E) ∘ₗ
        U.toLinearEquiv.symm.toLinearMap := by
    have h := μ.centeredCovariance_map_affineEquiv U.toLinearEquiv.toAffineEquiv
    -- The linear part of `LinearEquiv.toAffineEquiv` is a field of that definition.
    have hlin : U.toLinearEquiv.toAffineEquiv.linear = U.toLinearEquiv := rfl
    rwa [LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv, hlin,
      U.adjoint_toLinearMap_eq_symm] at h
  rw [LinearIsometryEquiv.coe_toHomeomorph, one_mul] at hM
  rw [isotropicConstant_def, isotropicConstant_def, ← U.toLinearEquiv.finrank_eq, hC,
    LinearMap.det_conj, hM]

/-- **The isotropic constant is affine invariant.** An affine bijection between inner product
spaces, possibly different, does not change the isotropic constant of a probability measure. The
zero measure is allowed, so that the statement applies to the uniform measure of any set. -/
@[simp]
theorem isotropicConstant_map_affineEquiv (μ : Measure E) [IsZeroOrProbabilityMeasure μ]
    (T : E ≃ᵃ[ℝ] F) : (μ.map T).isotropicConstant = μ.isotropicConstant := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · rcases subsingleton_or_nontrivial E with hE | hE
    · have := T.symm.injective.subsingleton
      simp
    have := T.injective.nontrivial
    simp
  -- Compose with a linear isometry from `F` back to `E`.
  let V : F ≃ₗᵢ[ℝ] E := .ofFinrankEq T.linear.finrank_eq.symm
  have hT : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hVT : ⇑V ∘ ⇑T = ⇑(T.trans V.toLinearEquiv.toAffineEquiv) := by
    rw [AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← isotropicConstant_map_linearIsometryEquiv (μ.map T) V,
    map_map V.continuous.measurable hT, hVT, isotropicConstant_map_affineEquiv_self]

end MeasureTheory.Measure

/-- The uniform measures of a set and of its image under an affine bijection have the same isotropic
constant. -/
@[simp]
theorem AffineEquiv.isotropicConstant_cond_image (T : E ≃ᵃ[ℝ] F) (K : Set E) :
    (volume[|T '' K]).isotropicConstant = (volume[|K]).isotropicConstant := by
  rw [← T.map_cond_addHaar volume volume, Measure.isotropicConstant_map_affineEquiv]

namespace TauCeti

/-! ### Isotropic position -/

namespace IsCenteredWithCovariance

variable {μ : Measure E}

/-- The isotropic constant of a measure in isotropic position, that is, centred with the identity as
covariance operator, is `(ess sup f) ^ (1 / n)`, where `f` is its density. -/
theorem isotropicConstant_eq (h : IsCenteredWithCovariance id LinearMap.id μ) :
    μ.isotropicConstant = (essSup (μ.rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ := by
  rw [Measure.isotropicConstant_def, h.centeredCovariance_eq]
  simp

/-- The isotropic constant of a measure which is centred with covariance operator `c • id`, in
positive dimension, is `(ess sup f) ^ (1 / n) * √c`, where `f` is its density. -/
theorem isotropicConstant_eq_mul [Nontrivial E] {c : ℝ}
    (h : IsCenteredWithCovariance id (c • LinearMap.id) μ) :
    μ.isotropicConstant =
      (essSup (μ.rnDeriv volume) volume).toReal ^ (finrank ℝ E : ℝ)⁻¹ * √c := by
  have hc : 0 ≤ c := (LinearMap.isPositive_id.isPositive_smul_iff one_ne_zero).1 h.isPositive
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [Measure.isotropicConstant_def, h.centeredCovariance_eq, LinearMap.det_smul, LinearMap.det_id,
    mul_one, ← Real.rpow_natCast_mul hc, Real.sqrt_eq_rpow]
  congr 2
  field_simp

end IsCenteredWithCovariance

namespace IsInIsotropicPosition

variable {K : Set E} {L : ℝ}

/-- **The constant of isotropic position is the isotropic constant.** In positive dimension, a set
in isotropic position with constant `L` has isotropic constant `L`. -/
theorem isotropicConstant_eq [Nontrivial E] (h : IsInIsotropicPosition K L) :
    (volume[|K]).isotropicConstant = L := by
  rw [IsCenteredWithCovariance.isotropicConstant_eq_mul (c := L ^ 2)
    (h.cond_eq_restrict ▸ h.isCenteredWithCovariance),
    essSup_rnDeriv_cond (by simp [h.volume_eq_one]), h.volume_eq_one, Real.sqrt_sq h.pos.le]
  simp

/-- If an affine image of `K` is in isotropic position with constant `L`, in positive dimension,
then `K` has isotropic constant `L`. -/
theorem isotropicConstant_eq_of_image [Nontrivial E] {T : F ≃ᵃ[ℝ] E} {K : Set F}
    (h : IsInIsotropicPosition (T '' K) L) : (volume[|K]).isotropicConstant = L := by
  rw [← T.isotropicConstant_cond_image, h.isotropicConstant_eq]

/-- **The second moment in isotropic position.** If `K` is in isotropic position in dimension `n`,
then its isotropic constant `L_K` satisfies `n L_K² = ∫ x in K, ‖x‖²`. -/
theorem finrank_mul_isotropicConstant_sq (h : IsInIsotropicPosition K L) :
    finrank ℝ E * (volume[|K]).isotropicConstant ^ 2 = ∫ x in K, ‖x‖ ^ 2 := by
  rw [h.integral_norm_sq]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  · rw [h.isotropicConstant_eq]

end IsInIsotropicPosition

end TauCeti
