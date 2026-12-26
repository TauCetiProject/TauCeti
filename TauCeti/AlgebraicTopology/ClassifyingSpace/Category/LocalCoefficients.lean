/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Localization
public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# Local coefficient systems on the classifying space of a category

Let `C` be a category with classifying space `BC`, and let `R` be a ring. A local coefficient system
of `R`-modules on `BC` restricts to a functor from `C` to `R`-modules: its value at an object is the
fibre at the vertex, and its value at an arrow is transport along the edge. This functor inverts all
arrows, and restriction is an equivalence from local systems on `BC` to functors `C ⥤ ModuleCat R`
which invert all arrows (`TauCeti.LocalCoefficientSystem.classifyingSpaceEquivalence`). It is
natural in `C` (`TauCeti.LocalCoefficientSystem.pullbackMapOfFunctorIso`).

This is the universal property of the fundamental groupoid of `BC` as the localization of `C` at all
arrows (`TauCeti.CategoryTheory.classifyingSpace.isLocalization_toFundamentalGroupoid`). It
identifies the coefficients for twisted homology of `BC` with the functors on `C` which invert all
arrows, whereas homology of the category `C` allows arbitrary functors as coefficients. No
comparison of homology is proved here.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, 3.5.1.
-/

public section

open CategoryTheory TauCeti.CategoryTheory.classifyingSpace

universe r w v₁ v₂ v u₁ u₂ u

namespace TauCeti.LocalCoefficientSystem

variable (R : Type r) [Ring R] (C : Type u) [Category.{v} C]

/-- **Local coefficient systems on `BC` are the functors on `C` which invert all arrows.** The
equivalence restricts a local system to the vertices and edges of `BC`.

It is `@[expose]`d because the action on morphisms, `classifyingSpaceEquivalence_functor_map_hom`,
can only be stated when the action on objects unfolds. -/
@[expose]
noncomputable def classifyingSpaceEquivalence :
    LocalCoefficientSystem.{r, max u v, w} R (CategoryTheory.classifyingSpace C) ≌
      (⊤ : MorphismProperty C).FunctorsInverting (ModuleCat.{w} R) :=
  Localization.functorEquivalence (toFundamentalGroupoid C) ⊤ _

variable {R C}

/-- The functor on `C` of a local system `L` on `BC` is the composite of `L` with the functor from
`C` to the fundamental groupoid: its value at `X` is the fibre of `L` at the vertex of `X`, and its
value at an arrow is transport along the edge. -/
@[simp]
theorem classifyingSpaceEquivalence_functor_obj_obj
    (L : LocalCoefficientSystem.{r, max u v, w} R (CategoryTheory.classifyingSpace C)) :
    ((classifyingSpaceEquivalence R C).functor.obj L).obj = toFundamentalGroupoid C ⋙ L :=
  (rfl)

/-- The transformation of functors on `C` of a morphism of local systems on `BC` consists of its
components at the vertices. -/
@[simp]
theorem classifyingSpaceEquivalence_functor_map_hom
    {L L' : LocalCoefficientSystem.{r, max u v, w} R (CategoryTheory.classifyingSpace C)}
    (φ : L ⟶ L') : ((classifyingSpaceEquivalence R C).functor.map φ).hom =
      Functor.whiskerLeft (toFundamentalGroupoid C) φ :=
  (rfl)

/-- The local system on `BC` of a functor `M` on `C` which inverts all arrows restricts to `M`: its
fibre at the vertex of `X` is `M X`, and transport along the edge of an arrow `f` is `M f`. This is
natural in `M`. -/
noncomputable def classifyingSpaceEquivalenceInverseIso :
    (classifyingSpaceEquivalence R C).inverse ⋙
        (Functor.whiskeringLeft _ _ _).obj (toFundamentalGroupoid C) ≅
      ObjectProperty.ι (fun M : C ⥤ ModuleCat.{w} R ↦ (⊤ : MorphismProperty C).IsInvertedBy M) :=
  Functor.isoWhiskerRight (classifyingSpaceEquivalence R C).counitIso (ObjectProperty.ι _)

/-- The components of `classifyingSpaceEquivalenceInverseIso` are those of the counit of
`classifyingSpaceEquivalence R C`. -/
@[simp]
theorem classifyingSpaceEquivalenceInverseIso_hom_app
    (M : (⊤ : MorphismProperty C).FunctorsInverting (ModuleCat.{w} R)) :
    classifyingSpaceEquivalenceInverseIso.hom.app M =
      ((classifyingSpaceEquivalence R C).counitIso.hom.app M).hom :=
  (rfl)

/-- The components of the inverse of `classifyingSpaceEquivalenceInverseIso` are those of the
inverse of the counit of `classifyingSpaceEquivalence R C`. -/
@[simp]
theorem classifyingSpaceEquivalenceInverseIso_inv_app
    (M : (⊤ : MorphismProperty C).FunctorsInverting (ModuleCat.{w} R)) :
    classifyingSpaceEquivalenceInverseIso.inv.app M =
      ((classifyingSpaceEquivalence R C).counitIso.inv.app M).hom :=
  (rfl)

/-- Restriction of local systems to vertices and edges is natural in the category: the restriction
to `C` of the pullback along `BF` of a local system is the composite of its restriction to `D` with
the functor `F : C ⥤ D`. -/
noncomputable def pullbackMapOfFunctorIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) :
    (pullback (mapOfFunctor F) : LocalCoefficientSystem.{r, max u₂ v₂, w} R _ ⥤ _) ⋙
        (Functor.whiskeringLeft _ _ _).obj (toFundamentalGroupoid C) ≅
      (Functor.whiskeringLeft _ _ _).obj (toFundamentalGroupoid D) ⋙
        (Functor.whiskeringLeft _ _ _).obj F :=
  (Functor.whiskeringLeft _ _ _).mapIso (toFundamentalGroupoidMapOfFunctorNatIso F).symm

/-- The components of `pullbackMapOfFunctorIso F` identify the fibres of `L` at two equal points. -/
@[simp]
theorem pullbackMapOfFunctorIso_hom_app_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D)
    (L : LocalCoefficientSystem.{r, max u₂ v₂, w} R (CategoryTheory.classifyingSpace D)) (X : C) :
    ((pullbackMapOfFunctorIso F).hom.app L).app X =
      eqToHom (congrArg (fun p ↦ L.obj (.mk p)) (mapOfFunctor_vertex F X)) :=
  (congrArg L.map (toFundamentalGroupoidMapOfFunctorNatIso_inv_app F X)).trans (eqToHom_map L _)

/-- The components of the inverse of `pullbackMapOfFunctorIso F` identify the fibres of `L` at two
equal points. -/
@[simp]
theorem pullbackMapOfFunctorIso_inv_app_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D)
    (L : LocalCoefficientSystem.{r, max u₂ v₂, w} R (CategoryTheory.classifyingSpace D)) (X : C) :
    ((pullbackMapOfFunctorIso F).inv.app L).app X =
      eqToHom (congrArg (fun p ↦ L.obj (.mk p)) (mapOfFunctor_vertex F X).symm) :=
  (congrArg L.map (toFundamentalGroupoidMapOfFunctorNatIso_hom_app F X)).trans (eqToHom_map L _)

end TauCeti.LocalCoefficientSystem
