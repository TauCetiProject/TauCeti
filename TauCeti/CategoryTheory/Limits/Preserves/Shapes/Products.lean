/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Product comparisons and preservation of coproducts

The product comparison for the identity functor is the identity morphism.

A functor preserves the colimit of a diagram that has no colimit, because there is no colimit
cocone to preserve. So a functor preserves all colimits of shape `Discrete J` as soon as it
preserves the coproducts of shape `J` that exist. This reduces a proof of coproduct preservation
to the case of an existing coproduct, where its cofan and the comparison map are available.

A functor which is, objectwise and naturally, a coproduct of functors that preserve a colimit also
preserves it.

## Main results

* `CategoryTheory.Limits.piComparison_id`: the comparison for an existing product under
  the identity functor is the identity morphism.
* `CategoryTheory.Limits.piComparison_comp`, `CategoryTheory.Limits.sigmaComparison_comp`: the
  comparison for a composite functor is the composite of the comparisons.
* `CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_hasCoproduct`: a functor that
  preserves every existing coproduct of shape `J` preserves all colimits of shape `Discrete J`.
* `CategoryTheory.Limits.preservesColimit_of_isColimit_cofan`: a natural coproduct of functors
  that preserve a colimit preserves it.
-/

public section

universe w v v' u u'

namespace CategoryTheory.Limits

/-- The canonical product comparison for the identity functor is the identity. -/
@[simp]
lemma piComparison_id {C : Type u} [Category.{v} C] {J : Type w} (X : J → C) [HasProduct X] :
    letI : HasProduct (fun j ↦ (𝟭 C).obj (X j)) := ‹HasProduct X›
    piComparison (𝟭 C) X = 𝟙 _ := by
  let : HasProduct (fun j ↦ (𝟭 C).obj (X j)) := ‹HasProduct X›
  exact Pi.lift_π (f := X)

/-- The comparison for a composite factors through the image of the intermediate product. -/
lemma piComparison_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {J : Type w} (G : C ⥤ D) (H : D ⥤ E) (X : J → C) [HasProduct X]
    [HasProduct fun j ↦ G.obj (X j)] [HasProduct fun j ↦ H.obj (G.obj (X j))] :
    letI : HasProduct (fun j ↦ (G ⋙ H).obj (X j)) :=
      ‹HasProduct (fun j ↦ H.obj (G.obj (X j)))›
    piComparison (G ⋙ H) X = H.map (piComparison G X) ≫ piComparison H (fun j ↦ G.obj (X j)) := by
  let : HasProduct (fun j ↦ (G ⋙ H).obj (X j)) :=
    ‹HasProduct (fun j ↦ H.obj (G.obj (X j)))›
  exact (map_lift_piComparison H _ (G.obj (∏ᶜ X)) (fun j ↦ G.map (Pi.π X j))).symm

/-- Preservation of a selected product by two functors gives preservation by their composite. -/
lemma isIso_piComparison_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {J : Type w} (G : C ⥤ D) (H : D ⥤ E) (X : J → C) [HasProduct X]
    [HasProduct fun j ↦ G.obj (X j)] [HasProduct fun j ↦ H.obj (G.obj (X j))]
    [IsIso (piComparison G X)] [IsIso (piComparison H (fun j ↦ G.obj (X j)))] :
    letI : HasProduct (fun j ↦ (G ⋙ H).obj (X j)) :=
      ‹HasProduct (fun j ↦ H.obj (G.obj (X j)))›
    IsIso (piComparison (G ⋙ H) X) := by
  let : HasProduct (fun j ↦ (G ⋙ H).obj (X j)) :=
    ‹HasProduct (fun j ↦ H.obj (G.obj (X j)))›
  rw [piComparison_comp G H X]
  infer_instance

/-- The coproduct comparison for a composite factors through the image of the intermediate
coproduct. -/
lemma sigmaComparison_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {J : Type w} (G : C ⥤ D) (H : D ⥤ E) (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ G.obj (X j)] [HasCoproduct fun j ↦ H.obj (G.obj (X j))] :
    letI : HasCoproduct (fun j ↦ (G ⋙ H).obj (X j)) :=
      ‹HasCoproduct (fun j ↦ H.obj (G.obj (X j)))›
    sigmaComparison (G ⋙ H) X =
      sigmaComparison H (fun j ↦ G.obj (X j)) ≫ H.map (sigmaComparison G X) := by
  let : HasCoproduct (fun j ↦ (G ⋙ H).obj (X j)) :=
    ‹HasCoproduct (fun j ↦ H.obj (G.obj (X j)))›
  exact (sigmaComparison_map_desc H _ (G.obj (∐ X)) fun j ↦ G.map (Sigma.ι X j)).symm

/-- A functor preserves all coproducts of shape `Discrete J` once it preserves those that exist:
a missing coproduct has no colimit cocone to preserve. -/
lemma preservesColimitsOfShape_discrete_of_hasCoproduct {C : Type u'} [Category.{v'} C]
    {D : Type u} [Category.{v} D] {J : Type w} (F : C ⥤ D)
    (h : ∀ X : J → C, HasCoproduct X → PreservesColimit (Discrete.functor X) F) :
    PreservesColimitsOfShape (Discrete J) F := by
  have (X : J → C) : PreservesColimit (Discrete.functor X) F := by
    by_cases hX : HasCoproduct X
    · exact h X hX
    · exact ⟨fun hc ↦ (hX ⟨⟨_, hc⟩⟩).elim⟩
  exact preservesColimitsOfShape_of_discrete F

/-- A functor `F` whose values are, naturally, coproducts of the values of functors `G s` preserves
every colimit that all the `G s` preserve. -/
lemma preservesColimit_of_isColimit_cofan {J C D : Type*} [Category* J] [Category* C]
    [Category* D] {K : J ⥤ D} {F : D ⥤ C} {S : Type*} {G : S → D ⥤ C} (ι : ∀ s, G s ⟶ F)
    (hι : ∀ X, IsColimit (Cofan.mk (F.obj X) fun s ↦ (ι s).app X))
    [∀ s, PreservesColimit K (G s)] : PreservesColimit K F where
  preserves {c} hc := by
    let d (t : Cocone (K ⋙ F)) (s : S) : (G s).obj c.pt ⟶ t.pt :=
      (isColimitOfPreserves (G s) hc).desc
        ⟨t.pt, { app j := (ι s).app (K.obj j) ≫ t.ι.app j
                 naturality _ _ u := by simpa using (ι s).app _ ≫= t.ι.naturality u }⟩
    have hd (t : Cocone (K ⋙ F)) (s : S) (j : J) :
        (G s).map (c.ι.app j) ≫ d t s = (ι s).app (K.obj j) ≫ t.ι.app j :=
      (isColimitOfPreserves (G s) hc).fac _ j
    refine ⟨{ desc t := Cofan.IsColimit.desc (hι c.pt) (d t), fac t j := ?_, uniq t m hm := ?_ }⟩
    · refine Cofan.IsColimit.hom_ext (hι (K.obj j)) _ _ fun s ↦ ?_
      have h := Cofan.IsColimit.fac (hι c.pt) (d t) s
      simp only [Cofan.mk_ι_app, Cofan.inj, Functor.mapCocone_ι_app] at h ⊢
      rw [← NatTrans.naturality_assoc, h, hd]
    · refine Cofan.IsColimit.hom_ext (hι c.pt) _ _ fun s ↦ ?_
      refine (isColimitOfPreserves (G s) hc).hom_ext fun j ↦ ?_
      have h := Cofan.IsColimit.fac (hι c.pt) (d t) s
      have h' := hm j
      simp only [Cofan.mk_ι_app, Cofan.inj, Functor.mapCocone_ι_app] at h h' ⊢
      rw [h, hd, NatTrans.naturality_assoc, h']

end CategoryTheory.Limits
