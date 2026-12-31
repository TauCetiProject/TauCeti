/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.SmallModel
public import TauCeti.CategoryTheory.Exact.Resolving.Dimension
public import TauCeti.CategoryTheory.ObjectProperty.Small
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.Exact.QConstruction.Resolution

/-!
# The Resolution theorem for K-groups

Let `F` be a fully faithful functor from an exact category `E'` to an exact category `E` that
preserves and reflects conflations and whose essential image is resolving: it is closed under
extensions and under kernels of deflations between its objects, and every object of `E` has a finite
resolution by objects in it. Then `F` induces isomorphisms `K_n(E') ≃* K_n(E)` for all `n ≥ 0`. In
particular this holds for the inclusion of a resolving full subcategory. There need not be a common
bound on the lengths of the resolutions.

For small exact categories this is the homotopy equivalence of classifying spaces
`TauCeti.ExactStructure.QConstruction.mapHomotopyEquivOfIsResolving` read on homotopy groups. The
hypotheses are invariant under exact equivalences, so the result passes to essentially small exact
categories in arbitrary universes, through their small exact models.

If a property `P` of the objects of `E` is only preresolving, then it is resolving in the exact
category of the objects with a finite `P`-resolution, so the K-groups of these two categories agree.

## Main definitions

* `TauCeti.ExactStructure.KGroup.mapEquivOfIsResolving` and
  `TauCeti.ExactStructure.SmallKGroup.mapEquivOfIsResolving`: the isomorphism of K-groups induced
  by `F`, for small and for essentially small exact categories.
* `TauCeti.ExactStructure.SmallKGroup.resolvingSubcategoryEquiv`: the isomorphism of K-groups
  induced by the inclusion of a resolving subcategory.
* `TauCeti.ExactStructure.SmallKGroup.admitsFiniteResolutionEquiv`: the isomorphism from the
  K-groups of a preresolving subcategory to those of the objects with finite resolutions.

## Main results

* `TauCeti.ExactStructure.KGroup.map_bijective_of_isResolving` and
  `TauCeti.ExactStructure.SmallKGroup.map_bijective_of_isResolving`: the maps of K-groups induced
  by `F` are bijective.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Theorem 3 and its Corollary 1, pp. 108--111.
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
  (hF : E'.IsConflationExact E F) (hF' : E'.ReflectsConflations E F) (n : ℕ)

include hF'

/-- **The Resolution theorem for K-groups** (Quillen). Let `F` be a fully faithful functor from an
exact category `E'` to an exact category `E` that preserves and reflects conflations and whose
essential image is resolving. Then `F` induces bijections `K_n(E') → K_n(E)`. -/
theorem map_bijective_of_isResolving : Function.Bijective (map hF n) := by
  rw [map_def]
  exact Functor.classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence
    ((SSet.modelCategoryQuillen.weakEquivalence_iff _).1
      (QConstruction.weakEquivalence_nerveMap_map_of_isResolving.{v, u} hF hF')) _

/-- The isomorphism `K_n(E') ≃* K_n(E)` induced by a functor `F` as in
`TauCeti.ExactStructure.KGroup.map_bijective_of_isResolving`. -/
noncomputable def mapEquivOfIsResolving : E'.KGroup n ≃* E.KGroup n :=
  .ofBijective (map hF n) (map_bijective_of_isResolving.{v, u} hF hF' n)

/-- The isomorphism `mapEquivOfIsResolving` is the map of K-groups induced by `F`. -/
@[simp]
theorem mapEquivOfIsResolving_apply (x : E'.KGroup n) :
    mapEquivOfIsResolving.{v, u} hF hF' n x = map hF n x :=
  (rfl)

end KGroup

namespace SmallKGroup

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B]
  {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

section Map

variable [EssentiallySmall.{w} B] {E' : ExactStructure B} {E : ExactStructure C}
  {F : B ⥤ C} [F.Additive] [F.Full] [F.Faithful] [E.IsResolving F.essImage]
  (hF : E'.IsConflationExact E F) (hF' : E'.ReflectsConflations E F) (n : ℕ)

include hF'

/-- **The Resolution theorem for K-groups** (Quillen), for essentially small exact categories in
arbitrary universes. Let `F` be a fully faithful functor from an exact category `E'` to an exact
category `E` that preserves and reflects conflations and whose essential image is resolving. Then
`F` induces bijections `K_n(E') → K_n(E)`. -/
theorem map_bijective_of_isResolving : Function.Bijective (map.{w} hF n) := by
  let e := (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv
  let f := (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv
  -- The transported functor again satisfies the hypotheses, as they are invariant under exact
  -- equivalences.
  have : (SmallExactModel.ofEssentiallySmall.{w} E).exactStructure.IsResolving
      (e.equiv.inverse ⋙ F ⋙ f.equiv.functor).essImage := by
    rw [Functor.essImage_comp_of_essSurj, Functor.essImage_comp_equivalence_functor]
    exact f.isResolving_inverseImage_inverse
  rw [map_def, ExactEquiv.kGroupMap_def]
  exact KGroup.map_bijective_of_isResolving.{w, w} (e.isConflationExact_conj f hF)
    (e.symm.reflectsConflations.comp (hF'.comp f.reflectsConflations)) n

/-- The isomorphism `K_n(E') ≃* K_n(E)` induced by a functor `F` as in
`TauCeti.ExactStructure.SmallKGroup.map_bijective_of_isResolving`. -/
noncomputable def mapEquivOfIsResolving : E'.SmallKGroup n ≃* E.SmallKGroup n :=
  .ofBijective (map.{w} hF n) (map_bijective_of_isResolving hF hF' n)

/-- The isomorphism `mapEquivOfIsResolving` is the map of K-groups induced by `F`. -/
@[simp]
theorem mapEquivOfIsResolving_apply (x : E'.SmallKGroup n) :
    mapEquivOfIsResolving.{w} hF hF' n x = map hF n x :=
  (rfl)

end Map

section Subcategory

variable (E : ExactStructure C) (P : ObjectProperty C) (n : ℕ)

/-- **The Resolution theorem for a resolving subcategory** (Quillen). If `P` is resolving, then the
inclusion of the full exact subcategory on `P` induces isomorphisms of K-groups. -/
noncomputable def resolvingSubcategoryEquiv [E.IsResolving P] :
    (E.resolvingSubcategory P).SmallKGroup.{w} n ≃* E.SmallKGroup.{w} n :=
  mapEquivOfIsResolving.{w} (IsResolving.isConflationExact_ι E P)
    (IsResolving.reflectsConflations_ι E P) n

/-- The isomorphism `resolvingSubcategoryEquiv` is the map of K-groups induced by the inclusion. -/
@[simp]
theorem resolvingSubcategoryEquiv_apply [E.IsResolving P]
    (x : (E.resolvingSubcategory P).SmallKGroup.{w} n) :
    resolvingSubcategoryEquiv E P n x = map (IsResolving.isConflationExact_ι E P) n x :=
  (rfl)

end Subcategory

end SmallKGroup

namespace SmallKGroup

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [LocallySmall.{w} C] (E : ExactStructure C) (P : ObjectProperty C) [E.IsPreresolving P]
  [ObjectProperty.EssentiallySmall.{w} P] (n : ℕ)

/-- **The Resolution theorem for a preresolving subcategory** (Quillen). If `P` is preresolving,
then the inclusion of the full exact subcategory on `P` in the one on the objects with finite
`P`-resolutions induces isomorphisms of K-groups. The ambient category need not be essentially
small. -/
noncomputable def admitsFiniteResolutionEquiv :
    (E.fullSubcategory P IsPreresolving.isExtensionClosed).SmallKGroup.{w} n ≃*
      (E.fullSubcategory (E.admitsFiniteResolution P)
        (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P)).SmallKGroup.{w} n :=
  have := IsPreresolving.isResolving_essImage_ιOfLE E P
    (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P) rfl
    (E.le_admitsFiniteResolution P)
  mapEquivOfIsResolving.{w} (E.isConflationExact_ιOfLE _ _ (E.le_admitsFiniteResolution P))
    (E.reflectsConflations_ιOfLE _ _ _) n

/-- The isomorphism `admitsFiniteResolutionEquiv` is the map of K-groups induced by the
inclusion. -/
@[simp]
theorem admitsFiniteResolutionEquiv_apply
    (x : (E.fullSubcategory P IsPreresolving.isExtensionClosed).SmallKGroup.{w} n) :
    admitsFiniteResolutionEquiv E P n x = map (E.isConflationExact_ιOfLE _
      (IsPreresolving.isExtensionClosed_admitsFiniteResolution E P)
      (E.le_admitsFiniteResolution P)) n x :=
  (rfl)

end SmallKGroup

end TauCeti.ExactStructure
