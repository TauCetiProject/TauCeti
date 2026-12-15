/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.QuadraticDual.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading

/-!
# Length in the symmetric and exterior presentations

The scalar presentation equivalences identify the tensor-length components with the
symmetric and exterior powers. In particular, the right quadratic dual of the symmetric
presentation has the usual exterior grading on the linear dual, with generators in
degree one.

## Source

Adapted from the unpublished `DGAInfinity-11.2-Koszulity` formalisation by The Tau Ceti
contributors, version 7, patch 29 (Git tree `488a30eed3701ba39a541d9160300b7a878428c7`).
-/

public section

noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open MulOpposite
open scoped BimoduleRightDual

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
  [IsScalarTower k kᵐᵒᵖ V]

local notation "C" => scalarCommutatorRelations k V
local notation "Sq" => scalarSquareRelations k V

/-- Tensor length in the commutator presentation is total degree in the symmetric algebra. -/
theorem map_lengthPiece_scalarCommutatorSymmetricEquiv (n : ℕ) :
    (lengthPiece C n).map (scalarCommutatorSymmetricEquiv k V).toLinearMap =
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k V n := by
  have h : (scalarCommutatorSymmetricEquiv k V).toLinearMap.comp (ι C) =
      _root_.SymmetricAlgebra.ι k V := LinearMap.ext (scalarCommutatorSymmetricEquiv_ι k V)
  simpa only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap, h] using
    map_lengthPiece_eq_pow_range C (scalarCommutatorSymmetricEquiv k V).toAlgHom n

/-- Tensor length in the square presentation is exterior degree. -/
theorem map_lengthPiece_scalarSquareExteriorEquiv (n : ℕ) :
    (lengthPiece Sq n).map (scalarSquareExteriorEquiv k V).toLinearMap = ⋀[k]^n V := by
  have h : (scalarSquareExteriorEquiv k V).toLinearMap.comp (ι Sq) =
      ExteriorAlgebra.ι k := LinearMap.ext (scalarSquareExteriorEquiv_ι k V)
  simpa only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap, h] using
    map_lengthPiece_eq_pow_range Sq (scalarSquareExteriorEquiv k V).toAlgHom n

variable [Module.Finite k V] [Module.Projective k V]

/-- The length-`n` component of the right quadratic dual maps onto the whole
`n`-th exterior power of the ordinary dual. -/
theorem map_lengthPiece_symmetricQuadraticDualEquiv (n : ℕ) :
    (lengthPiece (orthogonal C) n).map (symmetricQuadraticDualEquiv k V).toLinearMap =
      ⋀[k]^n (Module.Dual k V) := by
  let e := (LinearMap.extendScalarsOfSurjectiveEquiv
    (R := k) (S := kᵐᵒᵖ) (M := V) (N := k) op_surjective).symm
  have h : (symmetricQuadraticDualEquiv k V).toLinearMap.comp (ι (orthogonal C)) =
      (ExteriorAlgebra.ι k).comp e.toLinearMap :=
    LinearMap.ext (symmetricQuadraticDualEquiv_ι k V)
  simpa only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap, h,
    LinearMap.range_comp_of_range_eq_top (ExteriorAlgebra.ι k) e.range] using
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
