/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence

/-!
# Functors on bounded below cochain complexes

A functor `F : C ⥤ D` that preserves zero morphisms applies termwise to bounded below cochain
complexes, by Mathlib's `CategoryTheory.Functor.mapCochainComplexPlus`. For an isomorphism
`F ⋙ G ≅ H`, applying `F` and then `G` termwise is isomorphic to applying `H` termwise
(`CategoryTheory.Functor.mapCochainComplexPlusCompIso`). This is the analogue for bounded below
complexes of Mathlib's `CategoryTheory.Functor.mapHomologicalComplexCompIso`. For additive functors
this isomorphism commutes with the shift, and applying `F` termwise to shifted morphisms commutes
with inclusion into the category of cochain complexes.

A complex `F₁ ⟶ F₂ ⟶ F₃` of additive functors gives, for every bounded below complex `K`, a complex
`F₁(K) ⟶ F₂(K) ⟶ F₃(K)` of bounded below complexes
(`CategoryTheory.ShortComplex.mapCochainComplexPlus`). It is a short exact sequence of complexes if
`0 ⟶ F₁(Kⁿ) ⟶ F₂(Kⁿ) ⟶ F₃(Kⁿ) ⟶ 0` is exact for every `n`
(`CategoryTheory.ShortComplex.shortExact_mapCochainComplexPlus_obj`).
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

/-- Applying an additive functor termwise to shifted morphisms commutes with the inclusion of
bounded below cochain complexes. -/
@[simp]
lemma shiftedHom_map_mapCochainComplexPlus_map_ι [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {K L : CochainComplex.Plus C} {i : ℤ} (f : ShiftedHom K L i) :
    (f.map F.mapCochainComplexPlus).map (CochainComplex.Plus.ι D) =
      (f.map (CochainComplex.Plus.ι C)).map (F.mapHomologicalComplex _) := by
  have h := f.map_naturality F.mapCochainComplexPlusCompι.hom
  simpa [ShiftedHom.comp_map, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using h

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

namespace CategoryTheory.ShortComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C]

/-- For a complex `F₁ ⟶ F₂ ⟶ F₃` of additive functors, the complex `F₁(K) ⟶ F₂(K) ⟶ F₃(K)` of
bounded below complexes, as a functor of the bounded below complex `K`. -/
@[expose, simps! obj_X₁ obj_X₂ obj_X₃ obj_f obj_g map_τ₁ map_τ₂ map_τ₃]
def mapCochainComplexPlus [Preadditive D] (S : ShortComplex (C ⥤ D)) [S.X₁.Additive]
    [S.X₂.Additive] [S.X₃.Additive] :
    CochainComplex.Plus C ⥤ ShortComplex (CochainComplex.Plus D) :=
  (functorEquivalence _ _).functor.obj
    (.mk (NatTrans.mapCochainComplexPlus S.f) (NatTrans.mapCochainComplexPlus S.g) (by
      rw [← NatTrans.mapCochainComplexPlus_comp, S.zero]
      ext K n
      simp))

/-- If `0 ⟶ F₁(Kⁿ) ⟶ F₂(Kⁿ) ⟶ F₃(Kⁿ) ⟶ 0` is exact for every term `Kⁿ` of a bounded below complex
`K`, then `0 ⟶ F₁(K) ⟶ F₂(K) ⟶ F₃(K) ⟶ 0` is an exact sequence of complexes. -/
lemma shortExact_mapCochainComplexPlus_obj [Abelian D] {S : ShortComplex (C ⥤ D)} [S.X₁.Additive]
    [S.X₂.Additive] [S.X₃.Additive] {K : CochainComplex.Plus C}
    (hK : ∀ n, (S.map ((evaluation C D).obj (K.obj.X n))).ShortExact) :
    ((S.mapCochainComplexPlus.obj K).map (CochainComplex.Plus.ι D)).ShortExact :=
  -- in degree `n` the two short complexes agree by definition
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ hK n

end CategoryTheory.ShortComplex
