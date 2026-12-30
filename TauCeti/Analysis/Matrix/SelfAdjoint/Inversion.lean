/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.SelfAdjoint.Cone
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Inversion of self-adjoint matrices

`TauCeti.SelfAdjointMatrix.hermInv` restricts to a bijection of the positive definite cone.
At invertible matrices its derivative is minus congruence by the inverse
(`TauCeti.SelfAdjointMatrix.hasFDerivAt_hermInv`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder TauCeti.SelfAdjointMatrix

namespace TauCeti.SelfAdjointMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section
variable {F E : Type*} [Semiring F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Module F E] [StarModule F E]

/-- Matrix inversion as a self-map of the self-adjoint matrices. It inherits from Mathlib's matrix
inverse the value `0` at singular matrices. -/
def hermInv (X : selfAdjoint.submodule F (Matrix n n E)) :
    selfAdjoint.submodule F (Matrix n n E) :=
  ⟨(X : Matrix n n E)⁻¹,
    isHermitian_iff_isSelfAdjoint.1 (selfAdjoint.isHermitian_coe X).inv⟩

/-- The underlying matrix of `hermInv X` is the inverse of that of `X`. -/
@[simp]
theorem coe_hermInv (X : selfAdjoint.submodule F (Matrix n n E)) :
    (hermInv X : Matrix n n E) = (X : Matrix n n E)⁻¹ :=
  (rfl)

/-- Inversion is an involution at an invertible matrix. -/
@[simp]
theorem hermInv_hermInv {X : selfAdjoint.submodule F (Matrix n n E)}
    (hX : IsUnit (X : Matrix n n E).det) : hermInv (hermInv X) = X :=
  Subtype.ext <| by
    rw [coe_hermInv, coe_hermInv, nonsing_inv_nonsing_inv _ hX]

/-- Measurable matrix inversion restricts to the self-adjoint submodule. -/
@[fun_prop]
theorem measurable_hermInv [MeasurableSpace E] [MeasurableInv (Matrix n n E)] :
    Measurable (hermInv (F := F) (E := E) (n := n)) := by
  apply measurable_comap_iff.mpr
  simp only [Function.comp_def, coe_hermInv]
  exact measurable_inv.comp measurable_subtypeVal

end

variable {F E : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] in
/-- Inversion takes a congruence by `C` to a congruence by the adjoint of its inverse. -/
@[simp]
theorem _root_.Matrix.hermInv_selfAdjointConjugate (C : Matrix n n E)
    (X : selfAdjoint.submodule F (Matrix n n E)) :
    hermInv (selfAdjointConjugate F C X) = selfAdjointConjugate F (C⁻¹)ᴴ (hermInv X) := by
  apply Subtype.ext
  simp only [coe_hermInv, coe_selfAdjointConjugate_apply, Matrix.mul_inv_rev,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, Matrix.mul_assoc]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Inversion inverts the determinant. -/
@[simp]
theorem hdet_hermInv (X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    hdet (hermInv X) = (hdet X)⁻¹ := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [ofReal_hdet, coe_hermInv, det_nonsing_inv, Ring.inverse_eq_inv', RCLike.ofReal_inv,
    ofReal_hdet]

/-- Inversion is a bijection of the cone of positive definite matrices onto itself. -/
theorem bijOn_hermInv : Set.BijOn hermInv (posCone 𝕜 n) (posCone 𝕜 n) := by
  have hmaps : Set.MapsTo hermInv (posCone 𝕜 n) (posCone 𝕜 n) := fun X hX ↦ by
    simpa using hX
  have hinv : Set.LeftInvOn hermInv hermInv (posCone 𝕜 n) := fun X hX ↦
    hermInv_hermInv (mem_posCone.1 hX).det_pos.ne'.isUnit
  exact Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

open scoped Matrix.Norms.Frobenius in
/-- The derivative of inversion at an invertible self-adjoint `X` is `H ↦ -(X⁻¹ * H * X⁻¹)`, minus
the congruence by `X⁻¹`. -/
theorem hasFDerivAt_hermInv {X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)}
    (hX : (X : Matrix n n 𝕜).det ≠ 0) :
    HasFDerivAt hermInv
      (-(selfAdjointConjugate ℝ (X : Matrix n n 𝕜)⁻¹).toContinuousLinearMap) X := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det (X : Matrix n n 𝕜)).2 hX.isUnit
  -- The ambient inversion has derivative `H ↦ -(X⁻¹ * H * X⁻¹)`.
  have hambient := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [coe_units_inv, hu] at hambient
  -- Restrict the source, and corestrict the target along the self-adjoint part, which is the
  -- identity on self-adjoint matrices.
  set ι : selfAdjoint.submodule ℝ (Matrix n n 𝕜) →L[ℝ] Matrix n n 𝕜 :=
    (selfAdjoint.submodule ℝ (Matrix n n 𝕜)).subtypeL
  -- `selfAdjointPartL` lands in the additive subgroup `selfAdjoint`. Its subtype and real
  -- module structure agree definitionally with those of the submodule, so `Subtype.ext`
  -- reduces `hπ` to the formula for the self-adjoint part.
  set π : Matrix n n 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix n n 𝕜) :=
    selfAdjointPartL ℝ (Matrix n n 𝕜)
  have hπ (Y : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
      π (Y : Matrix n n 𝕜) = Y :=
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
  · have h := hπ (-selfAdjointConjugate ℝ (X : Matrix n n 𝕜)⁻¹ H)
    rw [NegMemClass.coe_neg, coe_selfAdjointConjugate_apply, conjTranspose_nonsing_inv,
      selfAdjoint.conjTranspose_coe] at h
    -- `h` is the goal, with the composite `π ∘L (-mulLeftRight ∘L ι)` evaluated at `H`.
    exact h
  · rw [← hπ (hermInv Y), coe_hermInv, nonsing_inv_eq_ringInverse]
    -- The two sides differ only in the instance path through which `Y` is read as a matrix.
    rfl

end TauCeti.SelfAdjointMatrix
