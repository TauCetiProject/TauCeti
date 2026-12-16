/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Internal
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Fibration

/-!
# Internal simplicial groups and Kan lifting

An internal simplicial group is a Kan complex. A monoid morphism from such a
group to an internal simplicial monoid is a Kan fibration if it is surjective in
positive degrees. The target then inherits a group structure.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj ConcreteCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen CategoryTheory.Monoidal.MonFunctorCategoryEquivalence

universe u

namespace SSet

/-- Internal group objects in simplicial sets are Kan complexes. -/
theorem kanComplex_of_grpObj (G : SSet.{u}) [GrpObj G] : G.KanComplex := by
  rw [← simplicialGroupOfGrpObj_comp_forget G]
  exact SimplicialObject.kanComplex_comp_forget_grpCat _

end SSet

open Simplicial
namespace CategoryTheory.NatTrans

attribute [local instance] SSet.monObjMonoid SSet.grpObjGroup SSet.evaluationMonoidal

variable {G H : SSet.{u}} [GrpObj G] [MonObj H] (p : G ⟶ H) [IsMonHom p]

/-- A monoid morphism from an internal simplicial group to an internal simplicial monoid
surjective in positive degrees is a Kan fibration. -/
theorem fibration_of_grpObj_of_surjective
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌))) : Fibration p := by
  let := SSet.grpObjOfSurjective p hs
  let φ : Mon.mk G ⟶ Mon.mk H := Mon.Hom.mk p
  exact p.fibration_of_group_of_surjective
    (fun _ _ f x y ↦ map_mul ((functorObj G ⋙ monTypeEquivalenceMon.functor).map f).hom x y)
    (fun n x y ↦ map_mul (monTypeEquivalenceMon.functor.map ((functor.map φ).app n)).hom x y)
    hs

end CategoryTheory.NatTrans
