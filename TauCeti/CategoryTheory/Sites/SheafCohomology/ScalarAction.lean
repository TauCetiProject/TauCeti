/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.Linear

/-!
# Scalar action on sheaf cohomology

For a sheaf of modules over a commutative ring, `CategoryTheory.Sheaf.cohomologyModule`
gives a module structure on `Sheaf.H'` of the underlying abelian sheaf. We assume
sheafification and `HasExt` for abelian sheaves. Under these hypotheses,
`CategoryTheory.Sheaf.cohomology_smul` identifies scalar multiplication with the map
induced by the corresponding scalar endomorphism of the coefficient sheaf.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.

The scalar action follows `AlgebraicGeometry.Scheme.Modules.cohomologyModule` for schemes,
using Mathlib's `Sheaf.cohomologyPresheafFunctor` evaluated at the given object.
-/

public section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Type w} [CommRing R] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

/-- Cohomology of the underlying abelian sheaf carries the scalar action of the coefficient
sheaf. -/
noncomputable instance cohomologyModule (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) :
    Module R ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F |>.H' n X) := by
  let G := sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ⋙
    cohomologyPresheafFunctor J n ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)
  have hG : G.Additive := by
    dsimp only [G]
    -- The evaluated cohomology functor is definitionally the Ext functor.
    change (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ⋙
      Abelian.extFunctorObj ((TauCeti.CategoryTheory.freeYonedaSheafFunctor J).obj X) n).Additive
    infer_instance
  exact {
    smul := fun r x ↦ G.map (r • 𝟙 F) x
    one_smul := fun x ↦ by
      -- Expose the scalar action being defined before applying functoriality.
      change G.map ((1 : R) • 𝟙 F) x = x
      rw [one_smul, G.map_id]
      exact CategoryTheory.id_apply x
    mul_smul := fun r s x ↦ by
      -- Expose the scalar action being defined before applying functoriality.
      change G.map ((r * s) • 𝟙 F) x = G.map (r • 𝟙 F) (G.map (s • 𝟙 F) x)
      rw [← G.map_comp_apply, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
      rw [mul_smul, smul_comm r s]
    smul_zero := fun r ↦ map_zero _
    smul_add := fun r x y ↦ map_add _ x y
    add_smul := fun r s x ↦ by
      -- Expose the scalar action being defined before applying functoriality.
      change G.map ((r + s) • 𝟙 F) x = G.map (r • 𝟙 F) x + G.map (s • 𝟙 F) x
      rw [add_smul, G.map_add]
      rfl
    zero_smul := fun x ↦ by
      -- Expose the scalar action being defined before applying functoriality.
      change G.map ((0 : R) • 𝟙 F) x = 0
      rw [zero_smul, G.map_zero]
      rfl }

/-- The action of a scalar is the cohomology map of its action on the coefficient sheaf. -/
@[simp]
lemma cohomology_smul (F : Sheaf J (ModuleCat.{v} R)) (n : ℕ) (X : C) (r : R)
    (x : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H' n X) :
    r • x = ((cohomologyPresheafFunctor J n).map
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map
        (r • 𝟙 F))).app (op X) x :=
  by
    rw [cohomologyModule]
    -- Evaluation of a natural transformation is its component at the indicated object.
    rfl

end CategoryTheory.Sheaf
