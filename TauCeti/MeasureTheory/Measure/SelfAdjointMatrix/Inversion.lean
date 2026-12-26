/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Inversion of self-adjoint matrices

The derivative of inversion at an invertible self-adjoint matrix is minus the congruence by its
inverse. By `Matrix.abs_det_selfAdjointConjugate`, the absolute Jacobian on the positive definite
cone is `(det X) ^ (-(2 h))`, where `h = dimDivRank 𝕜 m`. The exponent `2 h` is `m + 1` over
`ℝ` and `2 m` over `ℂ`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.theta`: half the real dimension of the scalar field.
* `TauCeti.SelfAdjointMatrix.posCone`: the cone of positive definite matrices.
* `TauCeti.SelfAdjointMatrix.hdet`: the determinant of a self-adjoint matrix, as a real number.
* `TauCeti.SelfAdjointMatrix.hermInv`: matrix inversion as a self-map of the self-adjoint
  matrices.

## Main results

* `TauCeti.SelfAdjointMatrix.hasFDerivAt_hermInv`: the derivative of inversion.
* `TauCeti.SelfAdjointMatrix.lintegral_posCone_comp_hermInv`: the change of variables for
  inversion on the cone.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorems 2.1.6
  and 2.1.8, pp. 58-59.
* A. M. Mathai, S. B. Provost, H. J. Haubold, *Multivariate Statistical Analysis in the Real and
  Complex Domains*, Springer, 2022, Theorems 1.6.5, 1.6a.5, 1.6.6 and 1.6a.6, pp. 44-45.
-/

public section

noncomputable section

open MeasureTheory Module Matrix
open scoped ENNReal ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

/-! ### Constants of the cone -/

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)

/-- Half the real dimension of the scalar field: `1 / 2` for `ℝ` and `1` for `ℂ`. -/
def theta : ℝ := (finrank ℝ 𝕜 : ℝ) / 2

/-- The constant `θ` is half the real dimension of the field. -/
theorem theta_def : theta 𝕜 = (finrank ℝ 𝕜 : ℝ) / 2 :=
  (rfl)

/-- Over the real numbers `θ = 1 / 2`. -/
@[simp]
theorem theta_real : theta ℝ = 1 / 2 := by
  rw [theta_def, finrank_self, Nat.cast_one]

/-- Over the complex numbers `θ = 1`. -/
@[simp]
theorem theta_complex : theta ℂ = 1 := by
  rw [theta_def, Complex.finrank_real_complex, Nat.cast_ofNat, div_self two_ne_zero]

variable {𝕜} in
/-- Over a field of real dimension one `2 h = m + 1`. -/
theorem two_mul_dimDivRank_of_finrank_eq_one (h : finrank ℝ 𝕜 = 1) :
    2 * dimDivRank 𝕜 m = m + 1 := by
  rw [dimDivRank_def, h, Nat.cast_one]
  ring

variable {𝕜} in
/-- Over a field of real dimension two `2 h = 2 m`. -/
theorem two_mul_dimDivRank_of_finrank_eq_two (h : finrank ℝ 𝕜 = 2) :
    2 * dimDivRank 𝕜 m = 2 * m := by
  rw [dimDivRank_def, h, Nat.cast_ofNat]
  ring

/-- Over the real numbers `2 h = m + 1`. -/
theorem two_mul_dimDivRank_real : 2 * dimDivRank ℝ m = m + 1 :=
  two_mul_dimDivRank_of_finrank_eq_one m (finrank_self ℝ)

/-- Over the complex numbers `2 h = 2 m`. -/
theorem two_mul_dimDivRank_complex : 2 * dimDivRank ℂ m = 2 * m :=
  two_mul_dimDivRank_of_finrank_eq_two m Complex.finrank_real_complex

/-- The cone of positive definite matrices, in the real space of self-adjoint matrices. -/
def posCone : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}

/-- The cone of positive definite matrices as a set. -/
theorem posCone_def :
    posCone 𝕜 m = {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} :=
  (rfl)

variable {𝕜 m}

/-- Membership in the cone is positive definiteness. -/
@[simp]
theorem mem_posCone {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    X ∈ posCone 𝕜 m ↔ (X : Matrix (Fin m) (Fin m) 𝕜).PosDef :=
  Iff.rfl

/-- The cone of positive definite matrices is open. -/
theorem isOpen_posCone : IsOpen (posCone 𝕜 m) :=
  isOpen_setOfPred_posDef_selfAdjoint

/-- The cone of positive definite matrices is measurable. -/
theorem measurableSet_posCone [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (posCone 𝕜 m) :=
  isOpen_posCone.measurableSet

/-! ### The real determinant -/

/-- The determinant of a self-adjoint matrix, as a real number. -/
def hdet (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℝ :=
  RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det

/-- The defining formula of `hdet`. -/
theorem hdet_def (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet X = RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det :=
  (rfl)

/-- The determinant of a self-adjoint matrix is the real number `hdet X`. -/
@[simp]
theorem ofReal_hdet (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (hdet X : 𝕜) = (X : Matrix (Fin m) (Fin m) 𝕜).det :=
  (selfAdjoint.isHermitian_coe X).ofReal_re_det

/-- The norm of the determinant of a self-adjoint matrix. -/
theorem norm_det_coe (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ = |hdet X| := by
  rw [← ofReal_hdet, RCLike.norm_ofReal]

/-- The determinant is positive on the cone. -/
theorem hdet_pos {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : X ∈ posCone 𝕜 m) : 0 < hdet X := by
  rw [← RCLike.ofReal_pos (K := 𝕜), ofReal_hdet]
  exact (mem_posCone.1 hX).det_pos

/-- The congruence by `C` multiplies the determinant by `|det C| ^ 2`. -/
@[simp]
theorem hdet_selfAdjointConjugate (C : Matrix (Fin m) (Fin m) 𝕜)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet (selfAdjointConjugate ℝ C X) = ‖C.det‖ ^ 2 * hdet X := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_hdet, coe_selfAdjointConjugate_apply, det_mul, det_mul, det_conjTranspose,
    RCLike.ofReal_mul, ofReal_hdet, RCLike.ofReal_pow, ← RCLike.mul_conj, starRingEnd_apply]
  ring

/-- The determinant is continuous on the self-adjoint matrices. -/
theorem continuous_hdet : Continuous (hdet (𝕜 := 𝕜) (m := m)) :=
  RCLike.continuous_re.comp continuous_subtypeVal.matrix_det

/-- Congruence by an invertible matrix preserves the cone. -/
theorem selfAdjointConjugate_mem_posCone_iff {C : Matrix (Fin m) (Fin m) 𝕜} (hC : C.det ≠ 0)
    {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    selfAdjointConjugate ℝ C X ∈ posCone 𝕜 m ↔ X ∈ posCone 𝕜 m := by
  rw [mem_posCone, mem_posCone, coe_selfAdjointConjugate_apply, ← star_eq_conjTranspose]
  exact ((isUnit_iff_isUnit_det C).2 hC.isUnit).posDef_star_right_conjugate_iff

/-! ### Inversion -/

/-- Matrix inversion as a self-map of the self-adjoint matrices. It inherits from Mathlib's matrix
inverse the value `0` at singular matrices. -/
def hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨(X : Matrix (Fin m) (Fin m) 𝕜)⁻¹,
    isHermitian_iff_isSelfAdjoint.1 (selfAdjoint.isHermitian_coe X).inv⟩

/-- The underlying matrix of `hermInv X` is the inverse of that of `X`. -/
@[simp]
theorem coe_hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (hermInv X : Matrix (Fin m) (Fin m) 𝕜) = (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹ :=
  (rfl)

/-- Inversion is an involution at an invertible matrix. -/
@[simp]
theorem hermInv_hermInv {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0) : hermInv (hermInv X) = X :=
  Subtype.ext <| by
    rw [coe_hermInv, coe_hermInv, nonsing_inv_nonsing_inv _ hX.isUnit]

/-- Inversion inverts the determinant. -/
@[simp]
theorem hdet_hermInv (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    hdet (hermInv X) = (hdet X)⁻¹ := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_hdet, coe_hermInv, det_nonsing_inv, Ring.inverse_eq_inv', RCLike.ofReal_inv,
    ofReal_hdet]

/-- Inversion is a bijection of the cone of positive definite matrices onto itself. -/
theorem bijOn_hermInv : Set.BijOn hermInv (posCone 𝕜 m) (posCone 𝕜 m) := by
  have hmaps : Set.MapsTo hermInv (posCone 𝕜 m) (posCone 𝕜 m) := fun X hX ↦ by
    simpa using hX
  have hinv : Set.LeftInvOn hermInv hermInv (posCone 𝕜 m) := fun X hX ↦
    hermInv_hermInv (mem_posCone.1 hX).det_pos.ne'
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

/-- Inversion is measurable on all self-adjoint matrices, `X⁻¹` being `(det X)⁻¹ • adjugate X`. -/
@[fun_prop]
theorem measurable_hermInv [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (hermInv (𝕜 := 𝕜) (m := m)) := by
  have hcoe : Measurable fun X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) ↦
      (hermInv X : Matrix (Fin m) (Fin m) 𝕜) := by
    simp only [coe_hermInv, inv_def, Ring.inverse_eq_inv']
    exact continuous_subtypeVal.matrix_det.measurable.inv.smul
      continuous_subtypeVal.matrix_adjugate.measurable
  exact hcoe.subtype_mk

open scoped Matrix.Norms.Frobenius in
/-- The derivative of inversion at an invertible self-adjoint `X` is `H ↦ -(X⁻¹ * H * X⁻¹)`, minus
the congruence by `X⁻¹`. -/
theorem hasFDerivAt_hermInv {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0) :
    HasFDerivAt hermInv
      (-(selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹).toContinuousLinearMap) X := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (X : Matrix (Fin m) (Fin m) 𝕜)).2 hX.isUnit
  -- The ambient inversion has derivative `H ↦ -(X⁻¹ * H * X⁻¹)`.
  have hambient := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [coe_units_inv, hu] at hambient
  -- Restrict the source, and corestrict the target along the self-adjoint part, which is the
  -- identity on self-adjoint matrices.
  set ι : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ] Matrix (Fin m) (Fin m) 𝕜 :=
    (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)).subtypeL
  set π : Matrix (Fin m) (Fin m) 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
    selfAdjointPartL ℝ (Matrix (Fin m) (Fin m) 𝕜)
  have hπ (Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
      π (Y : Matrix (Fin m) (Fin m) 𝕜) = Y :=
    Subtype.ext (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ Y.property)
  have hcomp := π.hasFDerivAt.comp X (hambient.comp X ι.hasFDerivAt)
  refine (hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)).congr_of_eventuallyEq
    (.of_forall fun Y ↦ ?_)
  -- Both goals are closed up to definitional unfolding of the composite. A rewrite with
  -- `ContinuousLinearMap.comp_apply` is not possible: `ι` and `π` are continuous linear maps for
  -- the standard matrix instances (`instTopologicalSpaceMatrix`, `Matrix.addCommMonoid`,
  -- `Matrix.module`), while `ContinuousLinearMap.mulLeftRight` and `hasFDerivAt_ringInverse`
  -- use the Frobenius ones (`Matrix.frobeniusNormedSpace` and the instances it induces). The two
  -- instance paths agree definitionally but not syntactically, so the composite is not
  -- type-correct at the reducibility a rewrite uses; `exact` and `rfl` unfold it instead.
  · have h := hπ (-selfAdjointConjugate ℝ (X : Matrix (Fin m) (Fin m) 𝕜)⁻¹ H)
    rw [NegMemClass.coe_neg, coe_selfAdjointConjugate_apply, conjTranspose_nonsing_inv,
      selfAdjoint.conjTranspose_coe] at h
    -- `h` is the goal, with the composite `π ∘L (-mulLeftRight ∘L ι)` evaluated at `H`.
    exact h
  · rw [← hπ (hermInv Y), coe_hermInv, nonsing_inv_eq_ringInverse]
    -- The two sides differ only in the instance path through which `Y` is read as a matrix.
    rfl

/-- The absolute Jacobian of inversion at an invertible self-adjoint `X` is `|det X| ^ (-(2 h))`. -/
theorem abs_det_fderiv_hermInv {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0) :
    |(fderiv ℝ hermInv X).det| =
      ‖(X : Matrix (Fin m) (Fin m) 𝕜).det‖ ^ (-(2 * dimDivRank 𝕜 m)) := by
  rw [(hasFDerivAt_hermInv hX).fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_neg, LinearMap.coe_toContinuousLinearMap, ← neg_one_smul ℝ,
    LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Matrix.abs_det_selfAdjointConjugate, ← norm_det_rpow_two_mul_dimDivRank,
    det_nonsing_inv, Ring.inverse_eq_inv', norm_inv,
    Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- **Change of variables for inversion on the cone.** For an additive Haar measure on the
self-adjoint matrices, the substitution `X ↦ X⁻¹` on the positive definite ones has Jacobian
`(det X) ^ (-(2 h))`. -/
theorem lintegral_posCone_comp_hermInv [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))) [μ.IsAddHaarMeasure]
    (f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) → ℝ≥0∞) :
    ∫⁻ X in posCone 𝕜 m, f (hermInv X) ∂μ =
      ∫⁻ X in posCone 𝕜 m,
        ENNReal.ofReal (hdet X ^ (-(2 * dimDivRank 𝕜 m))) * f X ∂μ := by
  have hdet {X} (hX : X ∈ posCone 𝕜 m) : (X : Matrix (Fin m) (Fin m) 𝕜).det ≠ 0 :=
    (mem_posCone.1 hX).det_pos.ne'
  conv_lhs => rw [← bijOn_hermInv.image_eq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ measurableSet_posCone
    (fun X hX ↦ (hasFDerivAt_hermInv (hdet hX)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    bijOn_hermInv.injOn]
  refine setLIntegral_congr_fun measurableSet_posCone fun X hX ↦ ?_
  simp only [abs_det_fderiv_hermInv (hdet hX), hermInv_hermInv (hdet hX), norm_det_coe,
    abs_of_pos (hdet_pos hX)]

end TauCeti.SelfAdjointMatrix
