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

The detector `TauCeti.glBlockDetection` sends a vector to the tensor of its projected matrix-unit
words: an element of `t` dual factors `Module.Dual 𝕜 (Matrix n n 𝕜)` with coefficients in the
compact cyclic span. If the signed adjoint identity holds on the pairs with `ε a = ε b`, the
detector intertwines the actions of the compact block.
-/

public section

namespace TauCeti

open Finset Matrix Submodule
open scoped TensorProduct InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

section Compact

universe uk un uh

variable {𝕜 : Type uk} {n : Type un} {H : Type uh} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool} {x : H}

private abbrev spanFactor (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H) :
    ModuleCat.{max uk un uh} 𝕜 :=
  ModuleCat.of 𝕜 (ULift.{max uk un} (glBlockSpan ρ ε x))

/-- The detector tensor space of degree `t`: `t` copies of the matrix dual tensored onto the compact
cyclic span. The span is lifted to the universe of the matrix dual. -/
noncomputable abbrev glBlockDetectionSpace (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) : ModuleCat.{max uk un uh} 𝕜 :=
  dualTensorTower.{uk, max uk un, uh} (Matrix n n 𝕜)
    (ModuleCat.of 𝕜 (ULift.{max uk un} (glBlockSpan ρ ε x))) t

private def spanFactorAction (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H) :
    glCompactBlock (R := 𝕜) ε →ₗ⁅𝕜⁆ Module.End 𝕜 (spanFactor ρ ε x) :=
  (ULift.moduleEquiv (R := 𝕜) (M := glBlockSpan ρ ε x)).symm.lieConj.toLieHom.comp
    (glCompactBlockSpanAction ρ ε x)

private abbrev spanFactorLieRingModule
    (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H) :
    LieRingModule (glCompactBlock (R := 𝕜) ε) (spanFactor ρ ε x) :=
  LieRingModule.compLieHom _ (spanFactorAction ρ ε x)
attribute [local instance] spanFactorLieRingModule

private abbrev spanFactorLieModule
    (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H) :
    LieModule 𝕜 (glCompactBlock (R := 𝕜) ε) (spanFactor ρ ε x) :=
  LieModule.compLieHom _ (spanFactorAction ρ ε x)
attribute [local instance] spanFactorLieModule

/-- The diagonal action on the degree-`t` detection tensor. -/
noncomputable def glBlockDetectionAction (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) :
    glCompactBlock (R := 𝕜) ε →ₗ⁅𝕜⁆ Module.End 𝕜 (glBlockDetectionSpace ρ ε x t) :=
  LieModule.toEnd 𝕜 (glCompactBlock (R := 𝕜) ε) (glBlockDetectionSpace ρ ε x t)

/-- Contraction intertwines the tensor action with the commutator on evaluation. -/
@[simp]
theorem dualTensorHom_glBlockDetectionAction_succ (t : ℕ) (A : glCompactBlock (R := 𝕜) ε)
    (z : glBlockDetectionSpace ρ ε x (t + 1)) (X : Matrix n n 𝕜) :
    dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t)
        (glBlockDetectionAction ρ ε x (t + 1) A z) X =
      glBlockDetectionAction ρ ε x t A
        (dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t) z X) -
      dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t) z
        ⁅(A : Matrix n n 𝕜), X⁆ := by
  simp only [glBlockDetectionAction, LieModule.toEnd_apply_apply]
  -- The bracket of the compact block on matrices is the bracket of the underlying matrices.
  exact dualTensorHom_dualTensorTower_lie t A z X

private noncomputable def liftedSpanProjection
    (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H)
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] : H →ₗ[𝕜] spanFactor ρ ε x :=
  ULift.moduleEquiv.symm.toLinearMap.comp (glBlockSpan ρ ε x).orthogonalProjectionOnto.toLinearMap

/-- The map from the ambient representation to its degree-`t` compact detection tensor. -/
noncomputable def glBlockDetection (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) [(glBlockSpan ρ ε x).HasOrthogonalProjection] :
    H →ₗ[𝕜] glBlockDetectionSpace ρ ε x t :=
  dualTensorTowerMap ρ.toLinearMap (liftedSpanProjection ρ ε x) t

/-- In degree zero the diagonal action is the restricted action on the cyclic span. -/
@[simp]
theorem glBlockDetectionAction_zero_apply (A : glCompactBlock (R := 𝕜) ε)
    (z : glBlockDetectionSpace ρ ε x 0) :
    (glBlockDetectionAction ρ ε x 0 A z).down = glCompactBlockSpanAction ρ ε x A z.down := by
  rw [glBlockDetectionAction, LieModule.toEnd_apply_apply]
  rw [dualTensorTower_lie_zero]
  -- The coefficient action transports the cyclic-span action through ULift.
  rfl

/-- In degree zero the detection map is orthogonal projection onto the cyclic span. -/
@[simp]
theorem glBlockDetection_zero_apply [(glBlockSpan ρ ε x).HasOrthogonalProjection] (y : H) :
    (glBlockDetection ρ ε x 0 y).down = (glBlockSpan ρ ε x).orthogonalProjectionOnto y := by
  rw [glBlockDetection, dualTensorTowerMap_zero]
  -- The coefficient projection is the lift of the orthogonal projection.
  rfl

/-- Contracting a matrix slot applies that matrix to the ambient argument. -/
@[simp]
theorem dualTensorHom_glBlockDetection_succ [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (t : ℕ) (y : H) (X : Matrix n n 𝕜) :
    dualTensorHom 𝕜 (Matrix n n 𝕜) (glBlockDetectionSpace ρ ε x t)
      (glBlockDetection ρ ε x (t + 1) y) X = glBlockDetection ρ ε x t (ρ X y) := by
  rw [glBlockDetection, glBlockDetection]
  -- The linear map underlying `ρ` evaluates as `ρ`.
  exact dualTensorHom_dualTensorTowerMap_succ ρ.toLinearMap (liftedSpanProjection ρ ε x) t y X

/-- If the signed adjoint identity holds on the pairs with `ε a = ε b`, detection intertwines the
compact-block Lie actions. -/
theorem glBlockDetection_intertwines
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun a b ↦ ε a = ε b))
    (t : ℕ) (A : glCompactBlock (R := 𝕜) ε) (y : H) :
    glBlockDetection ρ ε x t (ρ (A : Matrix n n 𝕜) y) =
      glBlockDetectionAction ρ ε x t A (glBlockDetection ρ ε x t y) := by
  let ambient := ρ.comp (glCompactBlock (R := 𝕜) ε).incl
  let _ := LieRingModule.compLieHom H ambient
  have hP (B : glCompactBlock (R := 𝕜) ε) (v : H) :
      liftedSpanProjection ρ ε x ⁅B, v⁆ = ⁅B, liftedSpanProjection ρ ε x v⁆ := by
    apply ULift.ext
    -- Removing the lift identifies this with equivariance of orthogonal projection.
    change (glBlockSpan ρ ε x).orthogonalProjectionOnto (ρ (B : Matrix n n 𝕜) v) =
      glCompactBlockSpanAction ρ ε x B ((glBlockSpan ρ ε x).orthogonalProjectionOnto v)
    exact orthogonalProjectionOnto_glBlockSpan_intertwines hρ B v
  have hact (B : glCompactBlock (R := 𝕜) ε) (X : Matrix n n 𝕜) (v : H) :
      ρ.toLinearMap ⁅B, X⁆ v = ⁅B, ρ.toLinearMap X v⁆ - ρ.toLinearMap X ⁅B, v⁆ := by
    -- The matrix action is the adjoint action, and the ambient action is ρ.
    change ρ ⁅(B : Matrix n n 𝕜), X⁆ v =
      ρ (B : Matrix n n 𝕜) (ρ X v) - ρ X (ρ (B : Matrix n n 𝕜) v)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]
  unfold glBlockDetectionAction glBlockDetection
  exact dualTensorTowerMap_map_lie _ _ hP hact t A y

end Compact

end TauCeti
