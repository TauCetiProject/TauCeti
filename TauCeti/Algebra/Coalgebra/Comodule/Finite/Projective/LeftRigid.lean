/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftRigid
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Rigid

/-!
# Rigidity of finite projective comodules

For a Hopf algebra over a commutative semiring with bijective antipode,
`projectiveRigidCategory` gives the projective full subcategory its rigid structure.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Sections 2.10 and 5.3.

The structure follows the module version in `TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

attribute [local instance] Comodule.dual

section Projective

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [HopfAlgebra k H]
variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- Finite projective comodules over a Hopf algebra with bijective antipode form a rigid monoidal
category. The left duals are twisted by the inverse antipode, the right duals by the antipode. -/
-- Expose the body, so that the evaluations of `ᘁM` and `leftDual hS M.obj` can be compared.
@[expose, instance_reducible]
def projectiveRigidCategory : RigidCategory (isProjective.{u, v, u} k H).FullSubcategory where
  toRightRigidCategory := instRightRigidCategoryProjective k H
  leftDual M :=
    { leftDual := ⟨leftDual hS M.obj, (isProjective_iff _).mpr (instProjectiveLeftDual hS M.obj)⟩
      exact :=
        letI : ExactPairing (leftDual hS M.obj) M.obj := leftExactPairing hS M.obj
        ObjectProperty.exactPairingFullSubcategory _ _ }

/-- The comodule underlying the chosen left dual of a finite projective comodule is `leftDual`. -/
@[simp]
theorem projectiveRigidCategory_leftDual_obj
    (M : (isProjective.{u, v, u} k H).FullSubcategory) :
    letI := projectiveRigidCategory hS
    (ᘁM).obj = leftDual hS M.obj :=
  (rfl)

/-- The underlying evaluation in the projective subcategory is `leftDualEvaluation`. -/
-- The simp lemma ObjectProperty.exactPairingFullSubcategory_evaluation_hom
-- already rewrites the left side to the ambient evaluation.
theorem projectiveRigidCategory_evaluation_hom
    (M : (isProjective.{u, v, u} k H).FullSubcategory) :
    letI := projectiveRigidCategory hS
    (ε_ (ᘁM) M).hom = leftDualEvaluation hS M.obj :=
  letI := projectiveRigidCategory hS
  letI : ExactPairing (ᘁM).obj M.obj := leftExactPairing hS M.obj
  (ObjectProperty.exactPairingFullSubcategory_evaluation_hom (ᘁM) M).trans
    (leftExactPairing_evaluation hS M.obj)

/-- The underlying coevaluation in the projective subcategory is `leftDualCoevaluation`. -/
-- The simp lemma ObjectProperty.exactPairingFullSubcategory_coevaluation_hom
-- already rewrites the left side to the ambient coevaluation.
theorem projectiveRigidCategory_coevaluation_hom
    (M : (isProjective.{u, v, u} k H).FullSubcategory) :
    letI := projectiveRigidCategory hS
    (η_ (ᘁM) M).hom = leftDualCoevaluation hS M.obj :=
  letI := projectiveRigidCategory hS
  letI : ExactPairing (ᘁM).obj M.obj := leftExactPairing hS M.obj
  (ObjectProperty.exactPairingFullSubcategory_coevaluation_hom (ᘁM) M).trans
    (leftExactPairing_coevaluation hS M.obj)

end Projective

end TauCeti.FGComoduleCat
