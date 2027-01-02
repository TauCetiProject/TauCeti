/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.AdjunctionAlgebra.Reconstruction

/-!
# The canonical centre right-module reconstruction

This file specializes the projective reconstruction theorem to the centre forgetful functor.  It
also records that the scalar, underlying functor, right action, and maps are the canonical ones.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalOpposite

universe v u

namespace TauCeti.Examples.CenterReconstruction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {R : C ⥤ Center C} (adj : Center.forget C ⊣ R)

/-- The scalar of the reconstruction is the monoid underlying the canonical commutative algebra
of the centre adjunction. -/
theorem canonicalScalar_mon :
    letI := adj.rightAdjointLaxMonoidal
    (Center.rightAdjointCommMon adj).mon = Functor.monObjObj (F := R) (𝟙_ C) :=
  Center.rightAdjointCommMon_mon adj

/-- Projective-injective subquotient dominance makes the canonical centre right-module lift an
equivalence. -/
theorem canonicalRightModuleLift_isEquivalence
    [Abelian C] [Abelian (Center C)] [EnoughProjectives C]
    [EnoughProjectives (Center C)] [RightRigidCategory (Center C)]
    [(Center.forget C).PreservesProjectiveObjects] [(Center.forget C).Additive]
    (hInjective : ∀ P : C, Projective P → Injective P)
    (hDominant : ∀ P : C, Projective P →
      ∃ (X : Center C) (S : C) (i : S ⟶ (Center.forget C).obj X) (p : S ⟶ P),
        Mono i ∧ Epi p) :
    letI := adj.rightAdjointLaxMonoidal
    R.toRightModOfUnit.IsEquivalence := by
  let := adj.rightAdjointLaxMonoidal
  exact adj.isEquivalence_toRightModOfUnit_of_projective_subquotients hInjective hDominant

/-- Forgetting the canonical right action recovers the given right adjoint. -/
def canonicalRightModuleLiftForgetIso :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    R.toRightModOfUnit ⋙ Mod.forget _ ⋙ unmopFunctor (Center C) ≅ R := by
  let := adj.rightAdjointLaxMonoidal
  exact R.toRightModOfUnitForgetIso

/-- The reconstructed module action is the lax right unit action of the centre right adjoint. -/
theorem canonicalRightModuleLift_action (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    eqToHom (congrArg (fun T ↦ MonoidalOpposite.mop (R.obj (𝟙_ C)) ⊗ T)
        (R.toRightModOfUnit_obj_X X).symm) ≫
      (R.toRightModOfUnit.obj X).mod.smul ≫ eqToHom (R.toRightModOfUnit_obj_X X) =
        (R.rightUnitAction X).mop := by
  let := adj.rightAdjointLaxMonoidal
  exact R.toRightModOfUnit_obj_mod_smul X

/-- On every specified nonidentity endomorphism, the reconstructed module map is exactly the
mapped morphism of the original right adjoint. -/
theorem canonicalRightModuleLift_map_of_ne {X : C} (f : X ⟶ X) (hf : f ≠ 𝟙 X) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    eqToHom (R.toRightModOfUnit_obj_X X).symm ≫
        (R.toRightModOfUnit.map f).hom ≫ eqToHom (R.toRightModOfUnit_obj_X X) =
      (R.map f).mop ∧ f ≠ 𝟙 X := by
  let := adj.rightAdjointLaxMonoidal
  exact ⟨R.toRightModOfUnit_map_hom f, hf⟩

end TauCeti.Examples.CenterReconstruction
