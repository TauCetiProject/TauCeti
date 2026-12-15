/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The symmetric algebra as a relative quadratic quotient

Over a commutative ring, the relative quadratic quotient by the span of the generator
commutators is canonically the symmetric algebra. The equivalence identifies the two
generator maps.

## Source

Adapted from the unpublished `DGAInfinity-11.2-Koszulity` formalisation by The Tau Ceti
contributors, version 7, patches 25 and 27 (Git tree `488a30eed3701ba39a541d9160300b7a878428c7`).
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

private theorem generators_commute (x y : V) : Commute (ι R x) (ι R y) := by
  simpa only [map_sub, eval₂_tmul, sub_eq_zero, commute_iff_eq] using
    eval₂_base_ι_eq_zero R (scalarCommutator_mem k V x y)

private def symmetricHom : Q →ₐ[k] S := by
  let j := Algebra.ofId k S
  let f := _root_.SymmetricAlgebra.ι k V
  have hl (s : k) (x : V) : f (s • x) = j s * f x := by
    simp only [map_smul, Algebra.smul_def, j, Algebra.ofId_apply]
  have hr (s : k) (x : V) : f (op s • x) = f x * j s := by
    have hs : op s • x = s • x := IsScalarTower.algebraMap_smul kᵐᵒᵖ s x
    rw [hs, hl, mul_comm]
  apply lift R j f hl hr
  rw [scalarCommutatorRelations_eq_span, eval₂_span_eq_zero_iff]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  simp [mul_comm]

private theorem symmetricHom_ι (x : V) :
    symmetricHom k V (ι R x) = _root_.SymmetricAlgebra.ι k V x := by
  unfold symmetricHom
  apply lift_ι

/-- The commutator quotient is the symmetric algebra, with the same generators. -/
def scalarCommutatorSymmetricEquiv : Q ≃ₐ[k] S := by
  apply AlgEquiv.ofAlgHom (symmetricHom k V)
    (_root_.SymmetricAlgebra.liftOfCommute ⟨ι R, generators_commute k V⟩)
  · apply _root_.SymmetricAlgebra.algHom_ext
    ext x
    simp [symmetricHom_ι]
  · apply hom_ext R
    · intro s
      have hb : base R s = algebraMap k Q s := (base R).commutes s
      simp [hb]
    · intro x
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

end TauCeti.RelativeQuadraticAlgebra
