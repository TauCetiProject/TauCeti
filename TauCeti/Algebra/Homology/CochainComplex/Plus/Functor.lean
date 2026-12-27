/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus

/-!
# Composites of functors on bounded below cochain complexes

A functor `F : C ⥤ D` that preserves zero morphisms applies termwise to bounded below cochain
complexes, by Mathlib's `CategoryTheory.Functor.mapCochainComplexPlus`. For an isomorphism
`F ⋙ G ≅ H`, applying `F` and then `G` termwise is isomorphic to applying `H` termwise
(`CategoryTheory.Functor.mapCochainComplexPlusCompIso`). This is the analogue for bounded below
complexes of Mathlib's `CategoryTheory.Functor.mapHomologicalComplexCompIso`. For additive functors
this isomorphism commutes with the shift.
-/

public section

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}

section HasZeroMorphisms

variable [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] [Limits.HasZeroMorphisms E]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]

/-- An isomorphism `F ⋙ G ≅ H` of functors induces an isomorphism between the functors on bounded
below cochain complexes that apply `F` and then `G` termwise, and that apply `H` termwise. -/
def mapCochainComplexPlusCompIso (e : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
  ((CochainComplex.plus _).fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (CochainComplex.Plus.ι C) (mapHomologicalComplexCompIso e (.up ℤ)))

/-- On complexes, the map of `mapCochainComplexPlusCompIso` is that of
`mapHomologicalComplexCompIso`. -/
@[simp]
lemma mapCochainComplexPlusCompIso_hom_app_hom (e : F ⋙ G ≅ H) (K : CochainComplex.Plus C) :
    ((mapCochainComplexPlusCompIso e).hom.app K).hom =
      (mapHomologicalComplexCompIso e (.up ℤ)).hom.app K.obj :=
  (rfl)

/-- On complexes, the inverse map of `mapCochainComplexPlusCompIso` is that of
`mapHomologicalComplexCompIso`. -/
@[simp]
lemma mapCochainComplexPlusCompIso_inv_app_hom (e : F ⋙ G ≅ H) (K : CochainComplex.Plus C) :
    ((mapCochainComplexPlusCompIso e).inv.app K).hom =
      (mapHomologicalComplexCompIso e (.up ℤ)).inv.app K.obj :=
  (rfl)

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] [Preadditive D] [Preadditive E] [F.Additive] [G.Additive] [H.Additive]

/-- For additive functors, the isomorphism of `mapCochainComplexPlusCompIso` commutes with the
shift. -/
instance (e : F ⋙ G ≅ H) : NatTrans.CommShift (mapCochainComplexPlusCompIso e).hom ℤ :=
  NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι E) (by
    have : whiskerRight (mapCochainComplexPlusCompIso e).hom (CochainComplex.Plus.ι E) =
        (associator _ _ _).hom ≫ whiskerLeft _ G.mapCochainComplexPlusCompι.hom ≫
          (associator _ _ _).inv ≫ whiskerRight F.mapCochainComplexPlusCompι.hom _ ≫
          (associator _ _ _).hom ≫ whiskerLeft _ (mapHomologicalComplexCompIso e (.up ℤ)).hom ≫
          H.mapCochainComplexPlusCompι.inv := by cat_disch
    rw [this]
    infer_instance)

end Preadditive

end CategoryTheory.Functor
