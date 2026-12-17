/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading

/-!
# The symmetric algebra as a relative quadratic quotient

Over a commutative ring, the relative quadratic quotient by the span of the generator
commutators is canonically the symmetric algebra. The equivalence identifies the two
generator maps and sends each tensor-length component onto the corresponding homogeneous
submodule.

## Source

Adapted from the unpublished `DGAInfinity-11.2-Koszulity` formalisation by The Tau Ceti
contributors, version 7, patches 25, 27 and 29
(Git tree `488a30eed3701ba39a541d9160300b7a878428c7`).
-/

public section

noncomputable section

namespace TauCeti.RelativeQuadraticAlgebra

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V]
  [IsScalarTower k kᵐᵒᵖ V]

local notation "tm" => tmul k k

/-- The relation submodule spanned by the commutators of pairs of generators. -/
def scalarCommutatorRelations : Relations k k V :=
  Submodule.span (k ⊗[k] kᵐᵒᵖ) (Set.range fun t : V × V ↦ tm t.1 t.2 - tm t.2 t.1)

/-- The commutator relation submodule is the enveloping span of the antisymmetric tensors. -/
theorem scalarCommutatorRelations_eq_span : scalarCommutatorRelations k V =
    Submodule.span (k ⊗[k] kᵐᵒᵖ) (Set.range fun t : V × V ↦ tm t.1 t.2 - tm t.2 t.1) := (rfl)

/-- Each generator commutator is in the commutator relation submodule. -/
theorem scalarCommutator_mem (x y : V) :
    tm x y - tm y x ∈ scalarCommutatorRelations k V :=
  Submodule.subset_span (Set.mem_range_self (x, y))

local notation "R" => scalarCommutatorRelations k V
local notation "Q" => RelativeQuadraticAlgebra R
local notation "S" => _root_.SymmetricAlgebra k V

/-- The generators of the commutator quotient commute pairwise. -/
theorem scalarCommutator_ι_commute (x y : V) : Commute (ι R x) (ι R y) := by
  simpa only [map_sub, eval₂_tmul, sub_eq_zero, commute_iff_eq] using
    eval₂_base_ι_eq_zero R (scalarCommutator_mem k V x y)

/-- Swap two adjacent generators in the commutator quotient. -/
theorem scalarCommutator_ι_mul_comm (x y : V) :
    ι R x * ι R y = ι R y * ι R x :=
  (scalarCommutator_ι_commute k V x y).eq

private def symmetricHom : Q →ₐ[k] S := by
  apply liftOfScalars R (_root_.SymmetricAlgebra.ι k V)
  rw [scalarCommutatorRelations_eq_span, eval₂_span_eq_zero_iff]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  simp [mul_comm]

private theorem symmetricHom_ι (x : V) :
    symmetricHom k V (ι R x) = _root_.SymmetricAlgebra.ι k V x := by
  unfold symmetricHom
  apply liftOfScalars_ι

/-- The commutator quotient is the symmetric algebra, with the same generators. -/
def scalarCommutatorSymmetricEquiv : Q ≃ₐ[k] S := by
  apply AlgEquiv.ofAlgHom (symmetricHom k V)
    (_root_.SymmetricAlgebra.liftOfCommute ⟨ι R, scalarCommutator_ι_commute k V⟩)
  · apply _root_.SymmetricAlgebra.algHom_ext
    ext x
    simp [symmetricHom_ι]
  · apply hom_ext R (by simp)
    intro x
    simp [symmetricHom_ι]

/-- The equivalence sends each quotient generator to the corresponding symmetric generator. -/
@[simp]
theorem scalarCommutatorSymmetricEquiv_ι (x : V) :
    scalarCommutatorSymmetricEquiv k V (ι R x) = _root_.SymmetricAlgebra.ι k V x := by
  simp [scalarCommutatorSymmetricEquiv, symmetricHom_ι]

/-- The inverse sends each symmetric generator to the corresponding quotient generator. -/
@[simp]
theorem scalarCommutatorSymmetricEquiv_symm_ι (x : V) :
    (scalarCommutatorSymmetricEquiv k V).symm (_root_.SymmetricAlgebra.ι k V x) = ι R x := by
  rw [← scalarCommutatorSymmetricEquiv_ι k V x, AlgEquiv.symm_apply_apply]

/-- Tensor length in the commutator presentation is total degree in the symmetric algebra. -/
theorem map_lengthPiece_scalarCommutatorSymmetricEquiv (n : ℕ) :
    (lengthPiece R n).map (scalarCommutatorSymmetricEquiv k V).toLinearMap =
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k V n := by
  have h : (scalarCommutatorSymmetricEquiv k V).toLinearMap.comp (ι R) =
      _root_.SymmetricAlgebra.ι k V := LinearMap.ext (scalarCommutatorSymmetricEquiv_ι k V)
  simpa only [AlgEquiv.toAlgHom_toLinearMap, AlgEquiv.toLinearEquiv_toLinearMap, h] using
    map_lengthPiece_eq_pow_range R (scalarCommutatorSymmetricEquiv k V).toAlgHom n

end TauCeti.RelativeQuadraticAlgebra
