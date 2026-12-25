/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda

/-!
# Morphisms out of sheafified representables

On a site, morphisms from the sheafification of the presheaf represented by `U` to a sheaf of sets
`F` are the sections of `F` over `U`.

## Main definitions

* `CategoryTheory.GrothendieckTopology.sheafifyULiftYonedaEquiv`: this bijection.
-/

public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Morphisms from the sheafification of the presheaf represented by `U` to a sheaf `F` are the
sections of `F` over `U`. -/
noncomputable def sheafifyULiftYonedaEquiv {U : C} {F : Sheaf J (Type (max u v))} :
    ((presheafToSheaf J (Type (max u v))).obj (uliftYoneda.{u}.obj U) ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _).trans uliftYonedaEquiv

/-- The section corresponding to `α` is the value of `α` at the image of the identity of `U` under
the sheafification map. -/
theorem sheafifyULiftYonedaEquiv_apply {U : C} {F : Sheaf J (Type (max u v))}
    (α : (presheafToSheaf J (Type (max u v))).obj (uliftYoneda.{u}.obj U) ⟶ F) :
    sheafifyULiftYonedaEquiv α =
      α.hom.app (op U)
        ((CategoryTheory.toSheafify J (uliftYoneda.{u}.obj U)).app (op U) ⟨𝟙 U⟩) := by
  simp only [sheafifyULiftYonedaEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit,
    uliftYonedaEquiv_apply]
  -- The unit of the sheafification adjunction is `toSheafify` by definition.
  rfl

/-- `sheafifyULiftYonedaEquiv` is natural in the sheaf. -/
@[simp]
theorem sheafifyULiftYonedaEquiv_comp {U : C} {F G : Sheaf J (Type (max u v))}
    (α : (presheafToSheaf J (Type (max u v))).obj (uliftYoneda.{u}.obj U) ⟶ F) (β : F ⟶ G) :
    sheafifyULiftYonedaEquiv (α ≫ β) = β.hom.app (op U) (sheafifyULiftYonedaEquiv α) := by
  simp only [sheafifyULiftYonedaEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  exact uliftYonedaEquiv_comp _ _

-- Not a `simp` lemma: `sheafifyULiftYonedaEquiv_comp` rewrites the left-hand side first.
/-- `sheafifyULiftYonedaEquiv` is natural in the object of the site. -/
theorem sheafifyULiftYonedaEquiv_map_comp {U V : C} {F : Sheaf J (Type (max u v))} (k : V ⟶ U)
    (α : (presheafToSheaf J (Type (max u v))).obj (uliftYoneda.{u}.obj U) ⟶ F) :
    sheafifyULiftYonedaEquiv
        ((presheafToSheaf J (Type (max u v))).map (uliftYoneda.{u}.map k) ≫ α) =
      F.obj.map k.op (sheafifyULiftYonedaEquiv α) := by
  simp only [sheafifyULiftYonedaEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality _ k.op).symm

/-- The inverse of `sheafifyULiftYonedaEquiv` is natural in the sheaf. -/
theorem sheafifyULiftYonedaEquiv_symm_comp {U : C} {F G : Sheaf J (Type (max u v))}
    (x : F.obj.obj (op U)) (β : F ⟶ G) :
    sheafifyULiftYonedaEquiv.symm x ≫ β = sheafifyULiftYonedaEquiv.symm (β.hom.app (op U) x) :=
  sheafifyULiftYonedaEquiv.injective (by simp)

/-- The inverse of `sheafifyULiftYonedaEquiv` is natural in the object of the site. -/
theorem sheafifyULiftYonedaEquiv_symm_map {U V : C} {F : Sheaf J (Type (max u v))} (k : V ⟶ U)
    (x : F.obj.obj (op U)) :
    sheafifyULiftYonedaEquiv.symm (F.obj.map k.op x) =
      (presheafToSheaf J (Type (max u v))).map (uliftYoneda.{u}.map k) ≫
        sheafifyULiftYonedaEquiv.symm x :=
  sheafifyULiftYonedaEquiv.injective
    (by simp only [sheafifyULiftYonedaEquiv_map_comp, Equiv.apply_symm_apply])

end CategoryTheory.GrothendieckTopology
