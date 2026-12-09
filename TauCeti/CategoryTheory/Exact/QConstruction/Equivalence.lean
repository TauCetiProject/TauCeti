/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
public import TauCeti.CategoryTheory.Exact.Equivalence

/-!
# Exact equivalences and Quillen's Q-construction

An exact equivalence induces an equivalence of Q-categories. Its functor and inverse are the
Q-functors of the two exact functors, and its unit and counit are obtained from the original
unit and counit. In particular these comparisons retain the isomorphisms on objects, rather
than merely asserting the existence of an equivalence.

This permits Q-categories to be computed on equivalent exact models. Exactness in both
directions is essential: an additive equivalence alone need not identify the chosen conflations.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics **341** (1973),
  §2, pp. 99--104.
* Charles A. Weibel, *The K-book*, Chapter IV, Definition 6.3.1.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D}

namespace ExactStructure.QConstruction

variable (e : ExactEquiv E E')

/-- The unit comparison on Q-categories induced by the unit of an exact equivalence. -/
noncomputable def equivalenceUnitIso :
    𝟭 E.QConstruction ≅ map e.isConflationExact ⋙ map e.inverse_isConflationExact :=
  (eqToIso (map_id E)).symm ≪≫
    mapNatIso IsConflationExact.id (e.isConflationExact.comp e.inverse_isConflationExact)
      e.equiv.unitIso ≪≫
    eqToIso (map_comp e.isConflationExact e.inverse_isConflationExact)

/-- The counit comparison on Q-categories induced by the counit of an exact equivalence. -/
noncomputable def equivalenceCounitIso :
    map e.inverse_isConflationExact ⋙ map e.isConflationExact ≅ 𝟭 E'.QConstruction :=
  (eqToIso (map_comp e.inverse_isConflationExact e.isConflationExact)).symm ≪≫
    mapNatIso (e.inverse_isConflationExact.comp e.isConflationExact) IsConflationExact.id
      e.equiv.counitIso ≪≫
    eqToIso (map_id E')

/-- The Q-unit at an object is the inflation of the original unit isomorphism. -/
@[simp]
private theorem equivalenceUnitIso_hom_app_mk (X : C) :
    (equivalenceUnitIso e).hom.app (mk E X) =
      ofInflation (e.equiv.unitIso.hom.app X) (E.inflations.of_isIso _) := by
  simp only [equivalenceUnitIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    NatTrans.comp_app, eqToHom_app, mapNatIso_hom_app_mk]
  -- The object equalities in `map_id` and `map_comp` reduce to reflexivity, although the
  -- equalities of functors themselves are proved by extensionality.
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

/-- The Q-counit at an object is the inflation of the original counit isomorphism. -/
@[simp]
private theorem equivalenceCounitIso_hom_app_mk (X : D) :
    (equivalenceCounitIso e).hom.app (mk E' X) =
      ofInflation (e.equiv.counitIso.hom.app X) (E'.inflations.of_isIso _) := by
  simp only [equivalenceCounitIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    NatTrans.comp_app, eqToHom_app, mapNatIso_hom_app_mk]
  -- As for the unit, both transports are along reflexive object equalities.
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

end ExactStructure.QConstruction

namespace ExactEquiv

open ExactStructure.QConstruction

/-- An exact equivalence induces an equivalence of Quillen's Q-categories, carrying a span to
its image span and retaining the original unit and counit isomorphisms. -/
-- The forward and inverse functors must compute to the image-span functors so that the
-- components of the unit and counit have the prescribed endpoints.
@[expose] noncomputable def qEquivalence (e : ExactEquiv E E') :
    E.QConstruction ≌ E'.QConstruction where
  functor := map e.isConflationExact
  inverse := map e.inverse_isConflationExact
  unitIso := equivalenceUnitIso e
  counitIso := equivalenceCounitIso e
  functor_unitIso_comp Z := by
    induction Z using obj_induction with
    | h X =>
      simp only [map_obj_mk, equivalenceUnitIso_hom_app_mk, map_map_ofInflation,
        equivalenceCounitIso_hom_app_mk, ← ofInflation_comp]
      rw [← ofInflation_id]
      exact ofInflation_inj.mpr (e.equiv.functor_unitIso_comp X)

/-- The forward Q-equivalence is the Q-functor induced by the forward exact functor. -/
@[simp]
theorem qEquivalence_functor (e : ExactEquiv E E') :
    e.qEquivalence.functor = map e.isConflationExact :=
  (rfl)

/-- The inverse Q-equivalence is the Q-functor induced by the inverse exact functor. -/
@[simp]
theorem qEquivalence_inverse (e : ExactEquiv E E') :
    e.qEquivalence.inverse = map e.inverse_isConflationExact :=
  (rfl)

/-- The unit of the Q-equivalence retains the unit isomorphism of the exact equivalence. -/
@[simp]
theorem qEquivalence_unitIso_hom_app_mk (e : ExactEquiv E E') (X : C) :
    e.qEquivalence.unitIso.hom.app (ExactStructure.QConstruction.mk E X) =
      ofInflation (e.equiv.unitIso.hom.app X) (E.inflations.of_isIso _) :=
  equivalenceUnitIso_hom_app_mk e X

/-- The counit of the Q-equivalence retains the counit isomorphism of the exact equivalence. -/
@[simp]
theorem qEquivalence_counitIso_hom_app_mk (e : ExactEquiv E E') (X : D) :
    e.qEquivalence.counitIso.hom.app (ExactStructure.QConstruction.mk E' X) =
      ofInflation (e.equiv.counitIso.hom.app X) (E'.inflations.of_isIso _) :=
  equivalenceCounitIso_hom_app_mk e X

/-- The inverse unit component is the inflation of the original inverse unit component. -/
@[simp]
theorem qEquivalence_unitIso_inv_app_mk (e : ExactEquiv E E') (X : C) :
    e.qEquivalence.unitIso.inv.app (ExactStructure.QConstruction.mk E X) =
      ofInflation (e.equiv.unitIso.inv.app X) (E.inflations.of_isIso _) := by
  apply (cancel_mono (e.qEquivalence.unitIso.hom.app (ExactStructure.QConstruction.mk E X))).mp
  rw [Iso.inv_hom_id_app, qEquivalence_unitIso_hom_app_mk]
  -- The Q-unit's endpoints reduce to the images of the original endpoints.
  erw [← ofInflation_comp]
  simp [qEquivalence]

/-- The inverse counit component is the inflation of the original inverse counit component. -/
@[simp]
theorem qEquivalence_counitIso_inv_app_mk (e : ExactEquiv E E') (X : D) :
    e.qEquivalence.counitIso.inv.app (ExactStructure.QConstruction.mk E' X) =
      ofInflation (e.equiv.counitIso.inv.app X) (E'.inflations.of_isIso _) := by
  apply (cancel_mono (e.qEquivalence.counitIso.hom.app (ExactStructure.QConstruction.mk E' X))).mp
  rw [Iso.inv_hom_id_app, qEquivalence_counitIso_hom_app_mk]
  -- The Q-counit's endpoints reduce to the images of the original endpoints.
  erw [← ofInflation_comp]
  simp

end ExactEquiv

end TauCeti
