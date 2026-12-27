/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.SmallModel
public import TauCeti.CategoryTheory.Exact.Resolving
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Exact.QConstruction.Resolution

/-!
# K-groups and resolutions of length one

Let `F` be a fully faithful functor from an exact category `E'` to an exact category `E` that
preserves and reflects conflations and whose essential image is resolving. If every object of `E`
has a resolution of length at most one by objects in the essential image, then `F` induces
isomorphisms `K_n(E') ≃* K_n(E)` for all `n ≥ 0`. In particular this holds for the inclusion of a
resolving full subcategory `P` such that every object `X` is the quotient of a conflation
`P₁ ↣ P₀ ↠ X` with `P₀` and `P₁` in `P`.

For small exact categories this is the homotopy equivalence of classifying spaces
`TauCeti.ExactStructure.QConstruction.mapHomotopyEquivOfLengthLeOne` read on homotopy groups. The
hypotheses are invariant under exact equivalences, so the result passes to essentially small exact
categories in arbitrary universes, through their small exact models.

## Main definitions

* `TauCeti.ExactStructure.KGroup.mapEquivOfLengthLeOne` and
  `TauCeti.ExactStructure.SmallKGroup.mapEquivOfLengthLeOne`: the isomorphism of K-groups induced
  by `F`, for small and for essentially small exact categories.
* `TauCeti.ExactStructure.SmallKGroup.ιEquivOfLengthLeOne`: the isomorphism of K-groups induced by
  the inclusion of a resolving subcategory.

## Main results

* `TauCeti.ExactStructure.KGroup.map_bijective_of_length_le_one` and
  `TauCeti.ExactStructure.SmallKGroup.map_bijective_of_length_le_one`: the maps of K-groups induced
  by `F` are bijective.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Theorem 3, pp. 108--109.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Section 3.
-/

public section

open CategoryTheory Limits

universe w v v' u u'

namespace TauCeti.ExactStructure

namespace KGroup

variable {B C : Type (max u v)} [Category.{v} B] [Preadditive B] [HasZeroObject B]
  [HasBinaryBiproducts B] [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E' : ExactStructure B} {E : ExactStructure C}
  {F : B ⥤ C} [F.Additive] [F.Full] [F.Faithful] [E.IsResolving F.essImage]
  (hF : E'.IsConflationExact E F) (hF' : E'.ReflectsConflations E F)
  (h : ∀ X : C, ∃ r : E.FiniteResolution F.essImage X, r.length ≤ 1) (n : ℕ)

include hF' h

/-- **Resolutions of length one and K-groups** (Quillen). Let `F` be a fully faithful functor from
an exact category `E'` to an exact category `E` that preserves and reflects conflations and whose
essential image is resolving. If every object of `E` has a resolution of length at most one by
objects in the essential image, then `F` induces bijections `K_n(E') → K_n(E)`. -/
theorem map_bijective_of_length_le_one : Function.Bijective (map hF n) := by
  rw [map_def]
  exact Functor.classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence
    ((SSet.modelCategoryQuillen.weakEquivalence_iff _).1
      (QConstruction.weakEquivalence_nerveMap_map_of_length_le_one.{v, u} hF hF' h)) _

/-- The isomorphism `K_n(E') ≃* K_n(E)` induced by a functor `F` as in
`TauCeti.ExactStructure.KGroup.map_bijective_of_length_le_one`. -/
noncomputable def mapEquivOfLengthLeOne : E'.KGroup n ≃* E.KGroup n :=
  .ofBijective (map hF n) (map_bijective_of_length_le_one.{v, u} hF hF' h n)

/-- The isomorphism `mapEquivOfLengthLeOne` is the map of K-groups induced by `F`. -/
@[simp]
theorem mapEquivOfLengthLeOne_apply (x : E'.KGroup n) :
    mapEquivOfLengthLeOne.{v, u} hF hF' h n x = map hF n x :=
  (rfl)

end KGroup

namespace SmallKGroup

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

section Map

variable [EssentiallySmall.{w} B] {E' : ExactStructure B} {E : ExactStructure C}
  {F : B ⥤ C} [F.Additive] [F.Full] [F.Faithful] [E.IsResolving F.essImage]
  (hF : E'.IsConflationExact E F) (hF' : E'.ReflectsConflations E F)
  (h : ∀ X : C, ∃ r : E.FiniteResolution F.essImage X, r.length ≤ 1) (n : ℕ)

include hF' h

/-- **Resolutions of length one and K-groups** (Quillen), for essentially small exact categories in
arbitrary universes. Let `F` be a fully faithful functor from an exact category `E'` to an exact
category `E` that preserves and reflects conflations and whose essential image is resolving. If
every object of `E` has a resolution of length at most one by objects in the essential image, then
`F` induces bijections `K_n(E') → K_n(E)`. -/
theorem map_bijective_of_length_le_one : Function.Bijective (map.{w} hF n) := by
  let e := (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv
  let f := (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv
  -- The transported functor again satisfies the hypotheses, as they are invariant under exact
  -- equivalences.
  have hess : (e.equiv.inverse ⋙ F ⋙ f.equiv.functor).essImage =
      F.essImage.inverseImage f.equiv.inverse := by
    rw [Functor.essImage_comp_of_essSurj, Functor.essImage_comp_equivalence_functor]
  have : (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.IsResolving
      (e.equiv.inverse ⋙ F ⋙ f.equiv.functor).essImage :=
    hess ▸ f.isResolving_inverseImage_inverse
  rw [map_def, ExactEquiv.kGroupMap_def]
  exact KGroup.map_bijective_of_length_le_one.{w, w} (e.isConflationExact_conj f hF)
    (e.symm.reflectsConflations.comp (hF'.comp f.reflectsConflations))
    (hess ▸ fun Y ↦ f.exists_finiteResolution_inverseImage_inverse_length_le (h _)) n

/-- The isomorphism `K_n(E') ≃* K_n(E)` induced by a functor `F` as in
`TauCeti.ExactStructure.SmallKGroup.map_bijective_of_length_le_one`. -/
noncomputable def mapEquivOfLengthLeOne : E'.SmallKGroup n ≃* E.SmallKGroup n :=
  .ofBijective (map.{w} hF n) (map_bijective_of_length_le_one hF hF' h n)

/-- The isomorphism `mapEquivOfLengthLeOne` is the map of K-groups induced by `F`. -/
@[simp]
theorem mapEquivOfLengthLeOne_apply (x : E'.SmallKGroup n) :
    mapEquivOfLengthLeOne.{w} hF hF' h n x = map hF n x :=
  (rfl)

end Map

section Subcategory

variable (E : ExactStructure C) (P : ObjectProperty C) [E.IsResolving P]
  (h : ∀ X : C, ∃ r : E.FiniteResolution P X, r.length ≤ 1) (n : ℕ)

omit [E.IsResolving P] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
/-- A full subcategory of an essentially small category is essentially small. -/
local instance : EssentiallySmall.{w} P.FullSubcategory :=
  essentiallySmall_of_fully_faithful P.ι

include h

/-- If `P` is resolving and every object `X` has a `P`-resolution of length at most one, for example
a conflation `P₁ ↣ P₀ ↠ X` with `P₀` and `P₁` in `P`, then the inclusion of the full exact
subcategory on `P` induces isomorphisms of K-groups. -/
noncomputable def ιEquivOfLengthLeOne :
    (E.resolvingSubcategory P).SmallKGroup.{w} n ≃* E.SmallKGroup.{w} n :=
  mapEquivOfLengthLeOne.{w} (IsResolving.isConflationExact_ι E P)
    (IsResolving.reflectsConflations_ι E P) ((IsResolving.essImage_ι E P).symm ▸ h) n

/-- The isomorphism `ιEquivOfLengthLeOne` is the map of K-groups induced by the inclusion. -/
@[simp]
theorem ιEquivOfLengthLeOne_apply (x : (E.resolvingSubcategory P).SmallKGroup.{w} n) :
    ιEquivOfLengthLeOne E P h n x = map (IsResolving.isConflationExact_ι E P) n x :=
  (rfl)

end Subcategory

end SmallKGroup

end TauCeti.ExactStructure
