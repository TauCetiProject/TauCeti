/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Universal
public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Comparison

/-!
# The walking adjunction in implicit 2-categories

An adjunction between singleton paths in an implicit 2-category extends to a
generator-preserving strict 2-functor from the walking adjunction. The construction
uses only the empty-vertical presentation; it requires no representation or chosen
composites of generators. Forgetting the presentations recovers the universal
extension of the full specified adjunction, including its unit and counit.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
-/

public section

universe s u h

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {O : Type u} {H : Quiver.{h} O} (D : ImplicitTwoCategory.{s} O H)
  {a b : O} (F : @Quiver.Hom O H a b) (G : @Quiver.Hom O H b a)

variable (A : CategoryTheory.Bicategory.Adjunction (B := D.HorizontalBicategory)
  (a := ⟨a⟩) (b := ⟨b⟩)
  (⟨F.toPath⟩ : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩)
  (⟨G.toPath⟩ : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨a⟩))

/-- The universal extension of an adjunction between singleton paths, as a
generator-preserving functor of implicit 2-categories. Its object and arrow maps
compute so the generator images can be used in dependent adjunction types. -/
@[expose]
def implicitExtension : ImplicitTwoFunctor implicitTwoCategory D where
  toStrictPseudofunctor := (GlobularDouble.evaluation WalkingAdjunction).comp A.walkingExtension
  generator e := match e with
    | .f => F
    | .g => G
  map_singleton e := by
    cases e
    · -- Match the free singleton and the horizontal-edge wrapper with the named generator.
      change (A.walkingExtension.map WalkingAdjunction.f).edge = F.toPath
      rw [A.walkingExtension_map_f]
    · -- The same boundary normalization is needed for the generating right adjoint.
      change (A.walkingExtension.map WalkingAdjunction.g).edge = G.toPath
      rw [A.walkingExtension_map_g]

@[simp]
theorem implicitExtension_obj_plus :
    (implicitExtension D F G A).obj ⟨plus⟩ = ⟨a⟩ := by
  exact A.walkingExtension_obj_plus

@[simp]
theorem implicitExtension_obj_minus :
    (implicitExtension D F G A).obj ⟨minus⟩ = ⟨b⟩ := by
  exact A.walkingExtension_obj_minus

@[simp]
theorem implicitExtension_generator_f :
    (implicitExtension D F G A).generator WalkingAdjunctionQuiver.Arrow.f = F := (rfl)

@[simp]
theorem implicitExtension_generator_g :
    (implicitExtension D F G A).generator WalkingAdjunctionQuiver.Arrow.g = G := (rfl)

/-- Forgetting the generator-preserving structure evaluates the source
presentation before applying the universal extension. -/
theorem implicitExtension_toStrictPseudofunctor :
    (implicitExtension D F G A).toStrictPseudofunctor =
      (GlobularDouble.evaluation WalkingAdjunction).comp A.walkingExtension := (rfl)

/-- On any path the implicit extension is the original free-path extension. -/
@[simp]
theorem implicitExtension_map {x y : implicitTwoCategory.HorizontalBicategory} (p : x ⟶ y) :
    (implicitExtension D F G A).map p = A.walkingExtension.map p.edge := (rfl)

/-- A globular cell is interpreted by the universal extension of the specified
adjunction after removing its empty-vertical presentation. -/
@[simp]
theorem implicitExtension_map₂ {x y : implicitTwoCategory.HorizontalBicategory}
    {p q : x ⟶ y} (α : p ⟶ q) :
    (implicitExtension D F G A).map₂ α =
      A.walkingExtension.map₂ (GlobularDouble.cellEquiv WalkingAdjunction p.edge q.edge α.cell) :=
  (rfl)

/-- Removing the source's double presentation recovers the universal extension
on the full strict 2-functor data. -/
@[simp]
theorem inclusion_comp_implicitExtension :
    (GlobularDouble.inclusion WalkingAdjunction).comp
      (implicitExtension D F G A).toStrictPseudofunctor = A.walkingExtension := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, implicitExtension,
      GlobularDouble.evaluation_map₂]
    erw [GlobularDouble.inclusion_map₂]
    rfl

/-- Restricting the implicit extension recovers the specified adjunction,
including its unit and counit, up to the equalities of the generator images. -/
theorem implicitExtension_mapAdjunction_heq :
    HEq (((GlobularDouble.inclusion WalkingAdjunction).comp
      (implicitExtension D F G A).toStrictPseudofunctor).mapAdjunction adjunction) A := by
  rw [inclusion_comp_implicitExtension]
  exact A.walkingExtension_mapAdjunction_heq

/-- An implicit extension is uniquely determined by its two object images,
singleton arrow images, and full specified adjunction. -/
theorem implicitExtension_unique (K : ImplicitTwoFunctor implicitTwoCategory D)
    (hplus : K.obj ⟨plus⟩ = ⟨a⟩) (hminus : K.obj ⟨minus⟩ = ⟨b⟩)
    (hf : HEq (K.map (⟨f⟩ : (⟨plus⟩ : implicitTwoCategory.HorizontalBicategory) ⟶ ⟨minus⟩))
      (⟨F.toPath⟩ : (⟨a⟩ : D.HorizontalBicategory) ⟶ ⟨b⟩))
    (hg : HEq (K.map (⟨g⟩ : (⟨minus⟩ : implicitTwoCategory.HorizontalBicategory) ⟶ ⟨plus⟩))
      (⟨G.toPath⟩ : (⟨b⟩ : D.HorizontalBicategory) ⟶ ⟨a⟩))
    (hA : HEq (((GlobularDouble.inclusion WalkingAdjunction).comp
      K.toStrictPseudofunctor).mapAdjunction adjunction) A) :
    K = implicitExtension D F G A := by
  have h : (GlobularDouble.inclusion WalkingAdjunction).comp K.toStrictPseudofunctor =
      A.walkingExtension := by
    apply StrictPseudofunctor.ext_walkingAdjunction_generators
    · exact hplus.trans A.walkingExtension_obj_plus.symm
    · exact hminus.trans A.walkingExtension_obj_minus.symm
    · exact hf.trans (heq_of_eq A.walkingExtension_map_f.symm)
    · exact hg.trans (heq_of_eq A.walkingExtension_map_g.symm)
    · exact hA.trans A.walkingExtension_mapAdjunction_heq.symm
  have recover (J : StrictPseudofunctor implicitTwoCategory.HorizontalBicategory
      D.HorizontalBicategory) :
      (GlobularDouble.evaluation WalkingAdjunction).comp
        ((GlobularDouble.inclusion WalkingAdjunction).comp J) = J := by
    apply StrictPseudofunctor.hext
    · intro x; rfl
    · intro x y p; rfl
    · intro x y p q α
      apply heq_of_eq
      simp only [StrictPseudofunctor.comp_map₂, GlobularDouble.evaluation_map₂]
      erw [StrictPseudofunctor.comp_map₂]
      apply congrArg J.map₂
      apply HorizontalGlobular.hom_ext
      exact (GlobularDouble.cellEquiv WalkingAdjunction p.edge q.edge).symm_apply_apply α.cell
  apply ImplicitTwoFunctor.ext
  rw [← recover K.toStrictPseudofunctor, h, implicitExtension_toStrictPseudofunctor]

end TauCeti.WalkingAdjunction
