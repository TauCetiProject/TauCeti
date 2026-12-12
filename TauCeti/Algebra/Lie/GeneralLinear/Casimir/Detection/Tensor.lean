/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Dual.TensorTower
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.CompactBlock
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Detection

import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# The compact-block action on detection tensors

The degree-`t` detector takes values in the iterated tensor product of `t` matrix
duals with the compact cyclic span. Its map sends a vector to the orthogonal
projections of its length-`t` matrix-action words. Under signature adjointness
on equal-sign pairs, the map intertwines the diagonal compact-block action.
-/

public section

namespace TauCeti

open Finset Matrix Submodule
open scoped TensorProduct InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

section Compact

universe un uh

variable {n : Type un} {H : Type uh} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

private abbrev matrixFactor (n : Type un) : ModuleCat.{max un uh} ℂ :=
  ModuleCat.of ℂ (ULift.{uh} (Matrix n n ℂ))

private abbrev spanFactor (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    ModuleCat.{max un uh} ℂ :=
  ModuleCat.of ℂ (ULift.{un} (glBlockSpan ρ ε x))

/-- Actual tensor space of the compact-block detector. The universe lifts align the
two independent universes of indices and vectors. -/
noncomputable abbrev glBlockDetectionSpace (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) : ModuleCat.{max un uh} ℂ :=
  detectionTensorSpace (ModuleCat.of ℂ (ULift.{uh} (Matrix n n ℂ)))
    (ModuleCat.of ℂ (ULift.{un} (glBlockSpan ρ ε x))) t

private def matrixFactorAction (ε : n → Bool) :
    glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (matrixFactor.{un, uh} n) :=
  (ULift.moduleEquiv (R := ℂ) (M := Matrix n n ℂ)).symm.lieConj.toLieHom.comp
    ((LieModule.toEnd ℂ (Matrix n n ℂ) (Matrix n n ℂ)).comp (glCompactBlock ε).incl)

private def spanFactorAction (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (spanFactor ρ ε x) :=
  (ULift.moduleEquiv (R := ℂ) (M := glBlockSpan ρ ε x)).symm.lieConj.toLieHom.comp
    (glCompactBlockSpanAction ρ ε x)

private abbrev matrixFactorLieRingModule (ε : n → Bool) :
    LieRingModule (glCompactBlock ε) (matrixFactor.{un, uh} n) :=
  LieRingModule.compLieHom _ (matrixFactorAction ε)

attribute [local instance] matrixFactorLieRingModule

private abbrev matrixFactorLieModule (ε : n → Bool) :
    LieModule ℂ (glCompactBlock ε) (matrixFactor.{un, uh} n) :=
  LieModule.compLieHom _ (matrixFactorAction ε)

attribute [local instance] matrixFactorLieModule

private abbrev spanFactorLieRingModule
    (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    LieRingModule (glCompactBlock ε) (spanFactor ρ ε x) :=
  LieRingModule.compLieHom _ (spanFactorAction ρ ε x)

attribute [local instance] spanFactorLieRingModule

private abbrev spanFactorLieModule
    (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H) :
    LieModule ℂ (glCompactBlock ε) (spanFactor ρ ε x) :=
  LieModule.compLieHom _ (spanFactorAction ρ ε x)

attribute [local instance] spanFactorLieModule

private theorem matrixFactor_lie (A : glCompactBlock ε) (X : matrixFactor.{un, uh} n) :
    ⁅A, X⁆ = ⟨⁅(A : Matrix n n ℂ), X.down⁆⟩ :=
  rfl

/-- The diagonal action on the degree-`t` detection tensor. -/
noncomputable def glBlockDetectionAction (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glCompactBlock ε →ₗ⁅ℂ⁆ Module.End ℂ (glBlockDetectionSpace ρ ε x t) :=
  LieModule.toEnd ℂ (glCompactBlock ε) (glBlockDetectionSpace ρ ε x t)

/-- Contracting the leading slot of the diagonal action gives the action on the
remaining tensor and the negative adjoint action on the contracted argument. -/
theorem glBlockDetectionAction_contract (t : ℕ) (A : glCompactBlock ε)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (X : ULift.{uh} (Matrix n n ℂ)) :
    dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t)
        (glBlockDetectionAction ρ ε x (t + 1) A z) X =
      glBlockDetectionAction ρ ε x t A
        (dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z X) -
      dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t) z
        ⟨⁅(A : Matrix n n ℂ), X.down⁆⟩ := by
  have h := dualTensorHom_detectionTensorSpace_lie (V := matrixFactor.{un, uh} n)
    (M := spanFactor ρ ε x) t A z X
  rw [matrixFactor_lie] at h
  simpa only [glBlockDetectionAction, LieModule.toEnd_apply_apply] using h

private def liftedMatrixRep (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) :
    matrixFactor.{un, uh} n →ₗ[ℂ] Module.End ℂ H :=
  ρ.toLinearMap.comp ULift.moduleEquiv.toLinearMap

private noncomputable def liftedSpanProjection
    (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H)
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] : H →ₗ[ℂ] spanFactor ρ ε x :=
  ULift.moduleEquiv.symm.toLinearMap.comp (glBlockSpan ρ ε x).orthogonalProjectionOnto.toLinearMap

/-- The map from the ambient representation to its degree-`t` compact detection tensor. -/
noncomputable def glBlockDetection (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) [(glBlockSpan ρ ε x).HasOrthogonalProjection] :
    H →ₗ[ℂ] glBlockDetectionSpace ρ ε x t :=
  detectionTensorMap (liftedMatrixRep ρ) (liftedSpanProjection ρ ε x) t

/-- In degree zero the diagonal action is the restricted action on the cyclic span. -/
@[simp]
theorem glBlockDetectionAction_zero_apply (A : glCompactBlock ε)
    (z : glBlockDetectionSpace ρ ε x 0) :
    (glBlockDetectionAction ρ ε x 0 A z).down = glCompactBlockSpanAction ρ ε x A z.down := by
  rw [glBlockDetectionAction, LieModule.toEnd_apply_apply, detectionTensorSpace_lie_zero]
  -- The degree-zero action transports the cyclic-span action through ULift.
  rfl

/-- In degree zero the detection map is orthogonal projection onto the cyclic span. -/
@[simp]
theorem glBlockDetection_zero_apply [(glBlockSpan ρ ε x).HasOrthogonalProjection] (y : H) :
    (glBlockDetection ρ ε x 0 y).down = (glBlockSpan ρ ε x).orthogonalProjectionOnto y := by
  rw [glBlockDetection, detectionTensorMap_zero]
  -- The coefficient projection is the lift of the orthogonal projection.
  rfl

/-- Contracting a leading matrix slot in the detector applies that matrix to the
ambient argument. -/
@[simp]
theorem glBlockDetection_contract [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (t : ℕ) (y : H) (X : Matrix n n ℂ) :
    dualTensorHom ℂ (ULift.{uh} (Matrix n n ℂ)) (glBlockDetectionSpace ρ ε x t)
      (glBlockDetection ρ ε x (t + 1) y) ⟨X⟩ = glBlockDetection ρ ε x t (ρ X y) :=
  dualTensorHom_detectionTensorMap_succ (liftedMatrixRep ρ) (liftedSpanProjection ρ ε x)
    t y ⟨X⟩

/-- Detection in the tensor representation intertwines the compact-block Lie action. -/
theorem glBlockDetection_map_compact
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (t : ℕ) (A : glCompactBlock ε) (y : H) :
    glBlockDetection ρ ε x t (ρ (A : Matrix n n ℂ) y) =
      glBlockDetectionAction ρ ε x t A (glBlockDetection ρ ε x t y) := by
  let ambient := ρ.comp (glCompactBlock ε).incl
  let _ := LieRingModule.compLieHom H ambient
  have hP (B : glCompactBlock ε) (v : H) :
      liftedSpanProjection ρ ε x ⁅B, v⁆ = ⁅B, liftedSpanProjection ρ ε x v⁆ := by
    apply ULift.ext
    -- Removing the lift identifies this with equivariance of orthogonal projection.
    change (glBlockSpan ρ ε x).orthogonalProjectionOnto (ρ (B : Matrix n n ℂ) v) =
      glCompactBlockSpanAction ρ ε x B ((glBlockSpan ρ ε x).orthogonalProjectionOnto v)
    exact glBlockSpan_projection_map_compact hρ B v
  have hact (B : glCompactBlock ε) (X : matrixFactor n) (v : H) :
      liftedMatrixRep ρ ⁅B, X⁆ v = ⁅B, liftedMatrixRep ρ X v⁆ - liftedMatrixRep ρ X ⁅B, v⁆ := by
    -- The matrix action is the lifted adjoint action, and the ambient action is ρ.
    change ρ ⁅(B : Matrix n n ℂ), X.down⁆ v =
      ρ (B : Matrix n n ℂ) (ρ X.down v) - ρ X.down (ρ (B : Matrix n n ℂ) v)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]
  unfold glBlockDetectionAction glBlockDetection
  exact detectionTensorMap_map_lie _ _ hP hact t A y

end Compact

end TauCeti
