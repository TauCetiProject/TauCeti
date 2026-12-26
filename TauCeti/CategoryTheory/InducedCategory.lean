/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Retracting a category onto an induced category

Let `F : S → C` be a map to the objects of a category `C`, and suppose that every object `x` of
`C` comes with an isomorphism `e x : x ≅ F (r x)` to an object in the image of `F`. Conjugating
by these isomorphisms defines the functor `TauCeti.InducedCategory.retraction F r e` from `C` to
the induced category `InducedCategory C F`, sending `x` to `r x`. When the chosen isomorphisms
are identities on the image of `F`, it is a strict retraction of the inclusion
`inducedFunctor F`.

Under the same hypothesis the inclusion `inducedFunctor F` is an equivalence, but an inverse
chosen by the equivalence machinery is not under control. Choosing the isomorphisms by hand
allows retractions of several categories to commute strictly with given functors between them,
which is what strict colimit arguments in the category of groupoids require. This is how a
fundamental groupoid is retracted onto its full subgroupoid on a set of basepoints,
compatibly with the fundamental groupoids of subspaces.

## Main declarations

* `TauCeti.InducedCategory.comp_eqToHom_eq_eqToHom_comp_iff`: characterization of equality up to
  object-equality transports in an induced category via underlying morphisms.
* `TauCeti.InducedCategory.retraction`: the functor `C ⥤ InducedCategory C F` given by
  conjugation by the chosen isomorphisms.
* `CategoryTheory.InducedCategory.retractionEquivalence`: the equivalence with the
  specified inverse.
* `TauCeti.InducedCategory.inducedFunctor_comp_retraction`: it is a retraction of the inclusion
  when the chosen isomorphisms are identities on the image of `F`.

## References

* R. Brown, *Topology and Groupoids*, 3rd ed., Section 6.7.
-/

public section

open CategoryTheory

namespace TauCeti.InducedCategory

/-- Two morphisms in an induced category agree up to object-equality transports if and only if
their underlying morphisms agree up to the induced transports. -/
theorem comp_eqToHom_eq_eqToHom_comp_iff {C D : Type*} [Category* D] {G : C → D}
    {x₁ x₂ y₁ y₂ : InducedCategory D G} {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    f ≫ eqToHom hy = eqToHom hx ≫ g ↔
      f.hom ≫ eqToHom (congrArg G hy) = eqToHom (congrArg G hx) ≫ g.hom := by
  subst hx hy
  simp [InducedCategory.hom_ext_iff]

variable {C : Type*} [Category C] {S : Type*} (F : S → C) (r : C → S) (e : ∀ x, x ≅ F (r x))

/-- Conjugation by chosen isomorphisms `e x : x ≅ F (r x)`, as a functor from `C` to the induced
category on `F`: it sends `x` to `r x` and `f : x ⟶ y` to `(e x).inv ≫ f ≫ (e y).hom`. -/
@[expose]
def retraction : C ⥤ InducedCategory C F where
  obj := r
  map {x y} f := InducedCategory.homMk ((e x).inv ≫ f ≫ (e y).hom)
  map_id x := by ext; simp
  map_comp f g := by ext; simp

@[simp]
theorem retraction_obj (x : C) : (retraction F r e).obj x = r x :=
  (rfl)

@[simp]
theorem retraction_map_hom {x y : C} (f : x ⟶ y) :
    ((retraction F r e).map f).hom = (e x).inv ≫ f ≫ (e y).hom :=
  (rfl)

/-- If the chosen isomorphisms are identities on the image of `F`, the retraction restricts to
the identity of the induced category. -/
theorem inducedFunctor_comp_retraction (hr : ∀ s, r (F s) = s)
    (he : ∀ s, (e (F s)).hom = eqToHom (congrArg F (hr s)).symm) :
    inducedFunctor F ⋙ retraction F r e = 𝟭 _ := by
  have hinv (s : S) : (e (F s)).inv = eqToHom (congrArg F (hr s)) := Iso.inv_ext (by simp [he])
  -- `hr` restated as an equality of objects of the induced category, not of `S`.
  have hobj (s : InducedCategory C F) : (inducedFunctor F ⋙ retraction F r e).obj s = s := hr s
  refine Functor.ext hobj fun s t f ↦ ?_
  ext
  simp [hinv, he]
  -- The two sides differ only in how the endpoints of the `eqToHom`s are written.
  rfl

end TauCeti.InducedCategory

namespace CategoryTheory.InducedCategory

variable {C : Type*} [Category C] {S : Type*} (F : S → C) (r : C → S) (e : ∀ x, x ≅ F (r x))

/-- The equivalence with the induced category whose inverse conjugates by the specified
isomorphisms. -/
@[expose]
def retractionEquivalence : InducedCategory C F ≌ C :=
  CategoryTheory.Equivalence.mk (inducedFunctor F) (TauCeti.InducedCategory.retraction F r e)
    (NatIso.ofComponents (fun s ↦ InducedCategory.isoMk (e (F s))) (by
      intro s t f
      ext
      simp only [Functor.id_map, Functor.comp_map, InducedCategory.comp_hom,
        InducedCategory.isoMk, InducedCategory.homMk_hom,
        TauCeti.InducedCategory.retraction_map_hom, inducedFunctor_map]
      exact (Iso.hom_inv_id_assoc (e (F s)) _).symm))
    (NatIso.ofComponents (fun x ↦ (e x).symm) (by
      intro x y f
      -- Compute the induced functor on the conjugated morphism before cancelling the isomorphism.
      change ((e x).inv ≫ f ≫ (e y).hom) ≫ (e y).inv = (e x).inv ≫ f
      simp))

@[simp]
theorem retractionEquivalence_functor :
    (retractionEquivalence F r e).functor = inducedFunctor F := (rfl)

@[simp]
theorem retractionEquivalence_inverse :
    (retractionEquivalence F r e).inverse = TauCeti.InducedCategory.retraction F r e := (rfl)

@[simp]
theorem retractionEquivalence_counitIso_hom_app (x : C) :
    (retractionEquivalence F r e).counitIso.hom.app x = (e x).inv := (rfl)

@[simp]
theorem retractionEquivalence_counitIso_inv_app (x : C) :
    (retractionEquivalence F r e).counitIso.inv.app x = (e x).hom := (rfl)

@[simp]
theorem retractionEquivalence_unitIso_hom_app_hom (s : InducedCategory C F) :
    ((retractionEquivalence F r e).unitIso.hom.app s).hom = (e (F s)).hom := by
  -- Equivalence.mk replaces the supplied unit by adjointifyη, so compute it via the counit.
  have h := ((retractionEquivalence F r e).counitInv_app_functor s).symm
  change (inducedFunctor F).map ((retractionEquivalence F r e).unitIso.hom.app s) =
    (retractionEquivalence F r e).counitIso.inv.app ((inducedFunctor F).obj s) at h
  simpa only [inducedFunctor_map, inducedFunctor_obj,
    retractionEquivalence_counitIso_inv_app] using h

@[simp]
theorem retractionEquivalence_unitIso_inv_app_hom (s : InducedCategory C F) :
    ((retractionEquivalence F r e).unitIso.inv.app s).hom = (e (F s)).inv := by
  -- Equivalence.mk replaces the supplied unit by adjointifyη, so compute it via the counit.
  have h := ((retractionEquivalence F r e).counit_app_functor s).symm
  change (inducedFunctor F).map ((retractionEquivalence F r e).unitIso.inv.app s) =
    (retractionEquivalence F r e).counitIso.hom.app ((inducedFunctor F).obj s) at h
  simpa only [inducedFunctor_map, inducedFunctor_obj,
    retractionEquivalence_counitIso_hom_app] using h

end CategoryTheory.InducedCategory
