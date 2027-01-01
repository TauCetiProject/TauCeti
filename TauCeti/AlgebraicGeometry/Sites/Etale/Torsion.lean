/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import TauCeti.CategoryTheory.Abelian.SerreClass.BoundedTorsion
public import TauCeti.CategoryTheory.Preadditive.FactorialTorsion
public import TauCeti.CategoryTheory.Sites.Point.Basic

/-!
# Torsion abelian sheaves on the small étale site

A sheaf with torsion geometric stalks need not have a global exponent. It is
nevertheless a sequential colimit of sheaves of bounded torsion, via the
canonical inclusions of the subsheaves killed by factorials. This lets one
reduce cohomological comparisons commuting with filtered colimits to the
bounded torsion case.
-/

public section

open CategoryTheory Limits Preadditive

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- Abelian étale sheaves whose geometric stalks are torsion groups. -/
def torsionSheaf : ObjectProperty (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  fun F ↦ ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X),
    IsAddTorsion (((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj F)

/-- Membership in the torsion class is tested elementwise on geometric stalks. -/
lemma torsionSheaf_iff (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    X.torsionSheaf F ↔ ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X),
      IsAddTorsion (((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj F) :=
  Iff.rfl

/-- A single nonzero annihilator for the sheaf suffices for stalkwise torsion. -/
theorem isBoundedTorsion_le_torsionSheaf : ObjectProperty.isBoundedTorsion _ ≤ X.torsionSheaf := by
  intro F hF
  rw [torsionSheaf_iff]
  intro K _ _ s
  have hb := ObjectProperty.isBoundedTorsion_le_inverseImage
    ((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})) F hF
  rw [ObjectProperty.prop_inverseImage_iff,
    AddCommGrpCat.prop_isBoundedTorsion_iff_exponentExists] at hb
  exact ExponentExists.isAddTorsion hb

/-- An abelian étale sheaf is torsion exactly when it is the union of its
factorial torsion subsheaves. -/
theorem torsionSheaf_iff_nonempty_isColimit (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    X.torsionSheaf F ↔ Nonempty (IsColimit (factorialTorsionCocone F)) := by
  rw [torsionSheaf_iff, (colimit.isColimit _).nonempty_isColimit_iff_isIso_desc]
  constructor
  · intro h
    rw [((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
      AddCommGrpCat.{u}).isIso_iff]
    rintro ⟨_, ⟨_⟩⟩
    exact (isIso_map_factorialTorsion_desc_iff F _).2 (h _ _)
  · intro h K _ _ s
    rw [← isIso_map_factorialTorsion_desc_iff]
    have : IsIso (colimit.desc _ (factorialTorsionCocone F)) := h
    infer_instance

end AlgebraicGeometry.Scheme
