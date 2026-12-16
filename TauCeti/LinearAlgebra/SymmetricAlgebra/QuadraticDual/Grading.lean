/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.QuadraticDual.Basic

/-!
# The exterior grading on the quadratic dual of the symmetric algebra

For a finite projective module, the right quadratic dual of the commutator presentation
has the usual exterior grading on the linear dual. The equivalence restricts in each
degree to a linear equivalence from the tensor-length component to the exterior power.

## Source

The grading comparison adapts the unpublished `DGAInfinity-11.2-Koszulity` formalisation by
The Tau Ceti contributors, version 7, patch 29
(Git tree `488a30eed3701ba39a541d9160300b7a878428c7`).
-/

public section

noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open scoped BimoduleRightDual

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
  [IsScalarTower k kᵐᵒᵖ V] [Module.Finite k V] [Module.Projective k V]

local notation "C" => scalarCommutatorRelations k V

/-- The length-`n` component of the right quadratic dual maps onto the whole
`n`-th exterior power of the ordinary dual. -/
theorem map_lengthPiece_symmetricQuadraticDualEquiv (n : ℕ) :
    (lengthPiece (orthogonal C) n).map (symmetricQuadraticDualEquiv k V).toLinearMap =
      ⋀[k]^n (Module.Dual k V) := by
  have h : (symmetricQuadraticDualEquiv k V).toLinearMap.comp (ι (orthogonal C)) =
      (ExteriorAlgebra.ι k).comp (BimoduleRightDual.scalarDualEquiv k V).toLinearMap := by
    ext f
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, symmetricQuadraticDualEquiv_ι,
      LinearEquiv.coe_toLinearMap, BimoduleRightDual.scalarDualEquiv_apply]
  simpa only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap, h,
    LinearEquiv.range_comp] using
    map_lengthPiece_eq_pow_range (orthogonal C) (symmetricQuadraticDualEquiv k V).toAlgHom n

/-- The quadratic-dual equivalence restricts to an equivalence of each length piece with the
corresponding exterior power. -/
def symmetricQuadraticDualLengthPieceEquiv (n : ℕ) :
    lengthPiece (orthogonal C) n ≃ₗ[k] ⋀[k]^n (Module.Dual k V) :=
  (symmetricQuadraticDualEquiv k V).toLinearEquiv.ofSubmodules _ _
    (map_lengthPiece_symmetricQuadraticDualEquiv k V n)

/-- The equivalence on the length piece acts by the quadratic-dual equivalence. -/
@[simp]
theorem symmetricQuadraticDualLengthPieceEquiv_apply (n : ℕ)
    (x : lengthPiece (orthogonal C) n) :
    (symmetricQuadraticDualLengthPieceEquiv k V n x : ExteriorAlgebra k (Module.Dual k V)) =
      symmetricQuadraticDualEquiv k V x := by
  simp only [symmetricQuadraticDualLengthPieceEquiv, LinearEquiv.ofSubmodules_apply,
    AlgEquiv.coe_toLinearEquiv]

/-- The inverse on the exterior power acts by the inverse quadratic-dual equivalence. -/
@[simp]
theorem symmetricQuadraticDualLengthPieceEquiv_symm_apply (n : ℕ)
    (x : ⋀[k]^n (Module.Dual k V)) :
    ((symmetricQuadraticDualLengthPieceEquiv k V n).symm x : rightQuadraticDual C) =
      (symmetricQuadraticDualEquiv k V).symm x := by
  simp only [symmetricQuadraticDualLengthPieceEquiv, LinearEquiv.ofSubmodules_symm_apply,
    AlgEquiv.coe_symm_toLinearEquiv]

end TauCeti.RelativeQuadraticAlgebra
