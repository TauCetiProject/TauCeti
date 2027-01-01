/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.Algebra.Homology.CochainComplex.Plus.InjectiveResolution
public import TauCeti.Algebra.Homology.CochainComplex.Plus.Single

/-!
# Localization of the augmentation of an injective resolution

In an abelian category with a derived category, the augmentation of any injective resolution
gives an isomorphism from the object in degree zero to its resolution in the bounded below derived
category. Inclusion into the derived category recovers the localization of the augmentation.
-/

public section

open DerivedCategory

namespace CategoryTheory.InjectiveResolution

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {A : C}
  (I : InjectiveResolution A)

/-- The augmentation of an injective resolution in the bounded below derived category. -/
noncomputable def plusAugmentation :
    (Plus.singleFunctor C 0).obj A ⟶ Plus.Q.obj I.cochainComplexPlus :=
  Plus.Q.map (ObjectProperty.homMk (X := CochainComplex.Plus.single A 0)
    (Y := I.cochainComplexPlus) I.ι')

/-- The inclusion carries the bounded below augmentation to the localization of `I.ι'`. -/
@[simp]
lemma plusAugmentation_hom : I.plusAugmentation.hom = Q.map I.ι' := by
  rw [plusAugmentation]
  -- The underlying map of a bounded below localization is the unbounded localization.
  rfl

/-- The localized augmentation of any injective resolution is an isomorphism. -/
instance : IsIso I.plusAugmentation := by
  rw [← isIso_iff_of_reflects_iso I.plusAugmentation Plus.ι, ObjectProperty.ι_map,
    I.plusAugmentation_hom]
  -- `Plus.ι.obj (Plus.Q.obj K)` is `Q.obj K.obj` by definition, here at both ends of `I.ι'`.
  exact (isIso_Q_map_iff_quasiIso C I.ι').mpr inferInstance

end CategoryTheory.InjectiveResolution
