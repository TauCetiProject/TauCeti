/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.Equivalence
public import TauCeti.CategoryTheory.Preadditive.SmallModel
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Small exact models and their Q-categories

`TauCeti.SmallExactModel E` records a small additive category with an exact structure and an
exact equivalence to `E`. Every essentially small exact category admits such a model. Its
Q-category is small in the same universe as the model, and is equivalent to the original
Q-category. Thus taking Q does not increase the essential-smallness bound.

The comparison between two models goes through the original exact category. The identity
comparison and the comparison through a third model are naturally isomorphic to the identity
and the direct comparison, respectively. Their components are the Q-images of the original
unit and counit, so that the comparisons preserve the actual object isomorphisms.

## References

* Charles A. Weibel, *The K-book*, Chapter IV, Definition 6.3.1 and the following remark.

The chosen small category and its preadditive structure come from Mathlib's
`CategoryTheory.SmallModel` and `CategoryTheory.equivSmallModel`, with the transported
preadditive structure of `TauCeti.CategoryTheory.Preadditive.SmallModel`. The exact structure
is transported by `TauCeti.ExactStructure.transport`.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits
open scoped _root_.CategoryTheory.SmallModel

universe w w' w'' v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C}

/-- A small exact model of `E`: a category with objects and morphisms in one prescribed
universe, carrying an exact structure and an exact equivalence to the original category. -/
structure SmallExactModel (E : ExactStructure C) where
  /-- The small category of the model. -/
  Model : Type w
  /-- Morphisms of the model live in the same universe as its objects. -/
  [category : SmallCategory Model]
  /-- The additive structure of the model. -/
  [preadditive : Preadditive Model]
  /-- The model has a zero object. -/
  [hasZeroObject : HasZeroObject Model]
  /-- The model has binary biproducts. -/
  [hasBinaryBiproducts : HasBinaryBiproducts Model]
  /-- The exact structure on the small category. -/
  exactStructure : ExactStructure Model
  /-- The exact equivalence to the original exact category. -/
  equiv : ExactEquiv exactStructure E

attribute [instance] SmallExactModel.category SmallExactModel.preadditive
  SmallExactModel.hasZeroObject SmallExactModel.hasBinaryBiproducts

namespace SmallExactModel

variable (E)

/-- An essentially small exact category has a small exact model. The exact structure is
transported to Mathlib's small model, so the equivalence preserves and reflects conflations. -/
noncomputable def ofEssentiallySmall [EssentiallySmall.{w} C] : SmallExactModel.{w} E := by
  letI : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  letI : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  letI := hasBinaryBiproducts_of_finite_biproducts (_root_.CategoryTheory.SmallModel.{w} C)
  letI : (equivSmallModel.{w} C).functor.Additive :=
    (equivSmallModel.{w} C).symm.inverse_additive
  exact
    { Model := _root_.CategoryTheory.SmallModel.{w} C
      exactStructure := E.transport (equivSmallModel.{w} C)
      equiv := (E.transportExactEquiv (equivSmallModel.{w} C)).symm }

variable {E}

variable (M : SmallExactModel.{w} E) (N : SmallExactModel.{w'} E)

/-- The equivalence between the Q-categories of two small exact models, through their exact
equivalences to the original category. -/
noncomputable def comparison : M.exactStructure.QConstruction ≌ N.exactStructure.QConstruction :=
  M.equiv.qEquivalence.trans N.equiv.qEquivalence.symm

/-- The comparison goes from the first model to the original Q-category and then back to the
second model. -/
@[simp]
theorem comparison_functor : (M.comparison N).functor =
    ExactStructure.QConstruction.map M.equiv.isConflationExact ⋙
      ExactStructure.QConstruction.map N.equiv.inverse_isConflationExact := by
  simp [comparison]

/-- The inverse comparison goes through the original Q-category in the opposite order. -/
@[simp]
theorem comparison_inverse : (M.comparison N).inverse = (N.comparison M).functor :=
  (rfl)

/-- The comparison of a model with itself is naturally isomorphic to the identity. -/
noncomputable def comparisonReflIso : (M.comparison M).functor ≅ 𝟭 _ :=
  M.equiv.qEquivalence.unitIso.symm

/-- The comparison through a third model is naturally isomorphic to the direct comparison.
The isomorphism removes the middle model by its counit. -/
noncomputable def comparisonTransIso (P : SmallExactModel.{w''} E) :
    (M.comparison N).functor ⋙ (N.comparison P).functor ≅ (M.comparison P).functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft M.equiv.qEquivalence.functor
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight N.equiv.qEquivalence.counitIso P.equiv.qEquivalence.inverse ≪≫
        Functor.leftUnitor _)

section Functors

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D}
  (N' : SmallExactModel.{w'} E')

/-- Transport of functors between small exact models. This is the usual equivalence of
functor categories induced by the two model equivalences; it transports natural
transformations as well as functors. -/
noncomputable abbrev functorEquivalence : (C ⥤ D) ≌ (M.Model ⥤ N'.Model) :=
  M.equiv.equiv.symm.congrLeft.trans N'.equiv.equiv.symm.congrRight

/-- A transported functor first leaves the source model, applies the original functor, and
returns to the target model. -/
theorem functorEquivalence_obj (F : C ⥤ D) :
    (M.functorEquivalence N').functor.obj F =
      M.equiv.equiv.functor ⋙ F ⋙ N'.equiv.equiv.inverse :=
  (rfl)

/-- The transported natural transformation is obtained by applying the target model's
inverse functor to the component at the image of the source object. -/
@[simp]
theorem functorEquivalence_map_app {F G : C ⥤ D} (α : F ⟶ G) (X : M.Model) :
    ((M.functorEquivalence N').functor.map α).app X =
      N'.equiv.equiv.inverse.map (α.app (M.equiv.equiv.functor.obj X)) :=
  (rfl)

/-- Transport between exact models preserves additivity of a functor. -/
instance (F : C ⥤ D) [F.Additive] :
    ((M.functorEquivalence N').functor.obj F).Additive := by
  rw [functorEquivalence_obj]
  infer_instance

/-- Transport of functors preserves conflation-exactness. -/
theorem isConflationExact_functorEquivalence_obj {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) :
    M.exactStructure.IsConflationExact N'.exactStructure
      ((M.functorEquivalence N').functor.obj F) :=
  M.equiv.isConflationExact.comp (hF.comp N'.equiv.inverse_isConflationExact)

/-- Taking Q of a transported exact functor agrees with transporting its Q-functor. -/
theorem map_functorEquivalence_obj {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) :
    ExactStructure.QConstruction.map (M.isConflationExact_functorEquivalence_obj N' hF) =
      ExactStructure.QConstruction.map M.equiv.isConflationExact ⋙
        ExactStructure.QConstruction.map hF ⋙
          ExactStructure.QConstruction.map N'.equiv.inverse_isConflationExact :=
  (ExactStructure.QConstruction.map_comp M.equiv.isConflationExact
    (hF.comp N'.equiv.inverse_isConflationExact)).trans
      (congrArg (ExactStructure.QConstruction.map M.equiv.isConflationExact ⋙ ·)
        (ExactStructure.QConstruction.map_comp hF N'.equiv.inverse_isConflationExact))

/-- The Q-map computed on small models commutes, up to the target model's counit, with
the Q-map on the original exact categories. -/
noncomputable def mapToOriginalIso {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) :
    ExactStructure.QConstruction.map (M.isConflationExact_functorEquivalence_obj N' hF) ⋙
        N'.equiv.qEquivalence.functor ≅
      M.equiv.qEquivalence.functor ⋙ ExactStructure.QConstruction.map hF :=
  Functor.isoWhiskerRight (eqToIso (M.map_functorEquivalence_obj N' hF)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft M.equiv.qEquivalence.functor
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (ExactStructure.QConstruction.map hF)
          N'.equiv.qEquivalence.counitIso ≪≫
        Functor.rightUnitor _)

end Functors

end SmallExactModel

namespace ExactStructure.QConstruction

variable (E) [EssentiallySmall.{w} C]

/-- Q preserves essential smallness with the same universe bound: use a small exact model
before forming spans and their isomorphism classes. -/
instance : EssentiallySmall.{w} E.QConstruction :=
  EssentiallySmall.mk' (SmallExactModel.ofEssentiallySmall.{w} E).equiv.qEquivalence.symm

end ExactStructure.QConstruction

end TauCeti
