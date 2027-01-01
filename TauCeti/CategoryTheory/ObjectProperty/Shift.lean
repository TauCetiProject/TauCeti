/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.ShiftSequence
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Shifts of objects and functors that commute with shifts

The image of the shift closure of a property of objects under a functor commuting with shifts is
the shift closure of the image (`CategoryTheory.ObjectProperty.map_shiftClosure`), and the image of
a property stable under shifts is stable under shifts
(`CategoryTheory.ObjectProperty.isStableUnderShift_map`). In particular, the essential image of a
functor commuting with shifts is stable under shifts
(`CategoryTheory.Functor.essImage_isStableUnderShift`). No fullness is needed, unlike for the
triangulated subcategory structure on the essential image of a full triangle functor. It is enough
that an adjoint of the functor commutes with shifts by an additive group.

For a functor `G` with a shift sequence and a property `P` closed under isomorphisms, `P` holds for
`(G.shift n).obj (X⟦a⟧)` if and only if it holds for `(G.shift (a + n)).obj X`
(`CategoryTheory.Functor.prop_shift_obj_shift_iff`).

## Main results

* `CategoryTheory.ObjectProperty.map_shiftClosure`: images commute with shift closures.
* `CategoryTheory.ObjectProperty.isStableUnderShift_map`: the image of a property stable under
  shifts is stable under shifts.
* `CategoryTheory.Functor.essImage_isStableUnderShift`: the essential image of a functor
  commuting with shifts is stable under shifts.
* `CategoryTheory.Functor.prop_shift_obj_shift_iff` and
  `CategoryTheory.Functor.prop_shift_zero_obj_iff`: a property of the values of a shift sequence,
  for a shifted object and in degree `0`.
* `CategoryTheory.Adjunction.essImage_leftAdjoint_isStableUnderShift`,
  `CategoryTheory.Adjunction.essImage_rightAdjoint_isStableUnderShift`: the essential image of an
  adjoint of such a functor is stable under shifts.
* `CategoryTheory.Adjunction.bijective_map_comp_shift_map_counit`: for an adjunction whose left
  adjoint is the restriction of a functor `Φ` commuting with shifts to full subcategories, the
  source one stable under shifts, `Φ` followed by the shifted counit is a bijection on morphisms
  into shifts.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A] (P : ObjectProperty C) (F : C ⥤ D) [F.CommShift A]

/-- The image of the shift closure is the shift closure of the image, for a functor that commutes
with the shifts. -/
theorem map_shiftClosure : (P.shiftClosure A).map F = (P.map F).shiftClosure A := by
  apply le_antisymm
  · rw [map_le_iff, shiftClosure_le_iff, ← map_le_iff]
    exact (P.map F).le_shiftClosure
  · rintro Y ⟨Z, a, i, hZ⟩
    obtain ⟨X, hX, ⟨e⟩⟩ := (P.prop_map_iff F Z).mp hZ
    exact (prop_map_iff _ _ _).mpr ⟨X⟦a⟧, ⟨X, a, Iso.refl _, hX⟩,
      ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e ≪≫ i.symm⟩⟩

/-- The image of a property stable under shifts by a functor commuting with shifts is stable under
shifts: if `P X` and `F.obj X ≅ Y`, then `P (X⟦a⟧)` and `F.obj (X⟦a⟧) ≅ (F.obj X)⟦a⟧ ≅ Y⟦a⟧`. -/
instance isStableUnderShift_map [P.IsStableUnderShift A] : (P.map F).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨by
    rintro Y ⟨X, hX, ⟨e⟩⟩
    exact ⟨X⟦a⟧, P.le_shift a X hX, ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e⟩⟩⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A]

/-- The essential image of a functor commuting with shifts is stable under shifts: it is the image
of `⊤`, so this is the case `P = ⊤` of `CategoryTheory.ObjectProperty.isStableUnderShift_map`. -/
instance essImage_isStableUnderShift (F : C ⥤ D) [F.CommShift A] :
    F.essImage.IsStableUnderShift A := by
  rw [← ObjectProperty.map_top]
  infer_instance

section ShiftSequence

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  (G : C ⥤ D) [G.ShiftSequence A] (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms]

/-- For a functor `G` with a shift sequence, the value of `G.shift n` at `X⟦a⟧` satisfies a property
closed under isomorphisms if and only if the value of `G.shift (a + n)` at `X` does. -/
lemma prop_shift_obj_shift_iff {a n n' : A} (h : a + n = n') (X : C) :
    P ((G.shift n).obj (X⟦a⟧)) ↔ P ((G.shift n').obj X) :=
  -- `(shiftFunctor C a ⋙ G.shift n).obj X` is `(G.shift n).obj (X⟦a⟧)` by definition.
  P.prop_iff_of_iso ((G.shiftIso a n n' h).app X)

/-- For a functor `G` with a shift sequence, the value of `G.shift 0` at `X` satisfies a property
closed under isomorphisms if and only if the value of `G` does. -/
lemma prop_shift_zero_obj_iff (X : C) : P ((G.shift (0 : A)).obj X) ↔ P (G.obj X) :=
  P.prop_iff_of_iso ((G.isoShiftZero A).app X)

end ShiftSequence

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddGroup A] [HasShift C A]
  [HasShift D A] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- If a right adjoint commutes with shifts by an additive group, the essential image of its left
adjoint is stable under shifts. -/
theorem essImage_leftAdjoint_isStableUnderShift [G.CommShift A] :
    F.essImage.IsStableUnderShift A :=
  let _ := adj.leftAdjointCommShift A
  inferInstance

/-- If a left adjoint commutes with shifts by an additive group, the essential image of its right
adjoint is stable under shifts. -/
theorem essImage_rightAdjoint_isStableUnderShift [F.CommShift A] :
    G.essImage.IsStableUnderShift A :=
  let _ := adj.rightAdjointCommShift A
  inferInstance

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddGroup A] [HasShift C A]
  [HasShift D A] {Φ : C ⥤ D} [Φ.CommShift A] {P : ObjectProperty C} {P' : ObjectProperty D}
  [P.IsStableUnderShift A]
  {hΦ : ∀ X : P.FullSubcategory, P' (Φ.obj X.obj)} {G : P'.FullSubcategory ⥤ P.FullSubcategory}

/-- Let `Φ` be a functor commuting with the shifts that restricts to a functor between full
subcategories `P` and `P'`, with `P` stable under the shifts, and let `G` be a right adjoint of the
restriction. Then composing `Φ g` for `g : L ⟶ (G K)⟦n⟧` with the counit at `K`, shifted by `n`,
is a bijection `(L ⟶ (G K)⟦n⟧) ≃ (Φ L ⟶ K⟦n⟧)` of morphisms in the ambient categories. -/
theorem bijective_map_comp_shift_map_counit (adj : P'.lift (P.ι ⋙ Φ) hΦ ⊣ G)
    (L : P.FullSubcategory) (K : P'.FullSubcategory) (n : A) :
    Function.Bijective fun g : L.obj ⟶ (G.obj K).obj⟦n⟧ ↦
      Φ.map g ≫ (Φ.commShiftIso n).hom.app _ ≫ (P'.ι.map (adj.counit.app K))⟦n⟧' := by
  -- Desuspend: `L ⟶ (G K)⟦n⟧` is `L⟦-n⟧ ⟶ G K`, where the adjunction applies since `P` is stable
  -- under the shifts.
  let L' : P.FullSubcategory := ⟨L.obj⟦-n⟧, P.le_shift (-n) _ L.property⟩
  have h₁ : Function.Bijective fun g : L.obj ⟶ (G.obj K).obj⟦n⟧ ↦
      g⟦-n⟧' ≫ (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app (G.obj K).obj :=
    ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app _).homToEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C (-n))).map_bijective _ _)
  have h₂ : Function.Bijective fun u : L.obj⟦-n⟧ ⟶ (G.obj K).obj ↦
      Φ.map u ≫ P'.ι.map (adj.counit.app K) := by
    refine (Function.Bijective.of_comp_iff _ (P.fullyFaithfulι.map_bijective L' (G.obj K))).1 ?_
    refine (congrArg Function.Bijective (funext fun v ↦ ?_)).mpr
      ((P'.fullyFaithfulι.map_bijective _ _).comp (adj.homEquiv L' K).symm.bijective)
    simp only [Function.comp_apply, homEquiv_counit, Functor.map_comp,
      ObjectProperty.ι_obj_lift_map, Functor.comp_map]
  -- Shift back: `Φ (L⟦-n⟧) ⟶ K` is `(Φ L)⟦-n⟧ ⟶ K`, which is `Φ L ⟶ K⟦n⟧`.
  have h₃ : Function.Bijective fun u : Φ.obj (L.obj⟦-n⟧) ⟶ K.obj ↦
      (shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).inv.app (Φ.obj L.obj) ≫
        ((Φ.commShiftIso (-n)).inv.app L.obj ≫ u)⟦n⟧' :=
    ((shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).app
      (Φ.obj L.obj)).homFromEquiv.bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).map_bijective _ _).comp
        ((Φ.commShiftIso (-n)).app L.obj).homFromEquiv.bijective)
  -- The composite of the three bijections is the given map, by the compatibility of `Φ` with the
  -- isomorphisms `X⟦n⟧⟦-n⟧ ≅ X`.
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr (h₃.comp (h₂.comp h₁))
  simp only [Function.comp_apply, Functor.map_comp, Category.assoc,
    Functor.map_shiftFunctorCompIsoId_hom_app]
  rw [← Functor.map_comp_assoc (shiftFunctor D n) (Φ.map (g⟦-n⟧')),
    Functor.commShiftIso_hom_naturality, Functor.map_comp_assoc,
    ← Functor.map_comp_assoc (shiftFunctor D n), Iso.inv_hom_id_app]
  have hs := (shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).hom.naturality
  simp only [Functor.comp_map, Functor.id_map] at hs
  dsimp only [Functor.comp_obj]
  simp only [Functor.map_id, Category.id_comp, shift_shiftFunctorCompIsoId_add_neg_cancel_hom_app,
    reassoc_of% hs, Iso.inv_hom_id_app_assoc]

end CategoryTheory.Adjunction
