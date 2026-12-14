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

We use the bundled forms of Moore's theorem (`SSet.kanComplex_of_group`) and the
surjective fibration criterion (`SSet.fibration_of_group_of_surjective`) for the
degreewise groups in `SSet.simplicialGroupOfGrpObj`. For the fibration criterion
it suffices that the target be a monoid. Surjectivity makes every simplex a unit.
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

/-- A quotient of a simplicial group in simplicial monoids is degreewise a group.
To lift a simplex, lift its first degeneracy and take the corresponding face. -/
@[instance_reducible]
private def grpObjOfSurjective
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌))) :
    GrpObj H := by
  have surj (n : SimplexCategoryᵒᵖ) : Function.Surjective (p.app n) := by
    intro y
    obtain ⟨x, hx⟩ := hs n.unop.len (H.σ 0 y)
    refine ⟨G.δ (Fin.castSucc (0 : Fin (n.unop.len + 1))) x, ?_⟩
    exact (p.naturality_apply _ x).trans
      ((congrArg (H.δ (Fin.castSucc (0 : Fin (n.unop.len + 1)))) hx).trans
        (SSet.δ_comp_σ_self_apply 0 y))
  let φ : Mon.mk G ⟶ Mon.mk H := Mon.Hom.mk p
  letI (n : SimplexCategoryᵒᵖ) : Group (H.obj n) := groupOfIsUnit fun y ↦ by
    obtain ⟨x, rfl⟩ := surj n y
    exact IsUnit.map (monTypeEquivalenceMon.functor.map ((functor.map φ).app n)).hom
      (Group.isUnit x)
  exact
    { inv :=
        { app n := ↾fun x ↦ x⁻¹
          naturality m n f := by
            ext x
            let φ : H.obj m →* H.obj n :=
              ((functorObj H ⋙ monTypeEquivalenceMon.functor).map f).hom
            exact (map_inv φ x).symm }
      left_inv := by
        ext n x
        exact inv_mul_cancel x
      right_inv := by
        ext n x
        exact mul_inv_cancel x }

/-- A morphism from an internal simplicial group to an internal simplicial monoid
surjective in positive degrees is a Kan fibration. -/
theorem fibration_of_grpObj_of_surjective
    (hs : ∀ n : ℕ, Function.Surjective (p.app (Opposite.op ⦋n + 1⦌))) : Fibration p := by
  let := grpObjOfSurjective p hs
  let q : SSet.simplicialGroupOfGrpObj G ⟶ SSet.simplicialGroupOfGrpObj H :=
    { app n := ((SSet.evaluation.obj n).mapGrp ⋙ GrpTypeEquivalenceGrp.functor).map (Grp.ofHom p)
      naturality m n f := by
        ext x
        exact p.naturality_apply f x }
  exact q.fibration_whiskerRight_forget_grpCat_of_surjective hs

end CategoryTheory.NatTrans
