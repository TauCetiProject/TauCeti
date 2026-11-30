/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import TauCeti.Algebra.Homology.TotalComplex.Colimit

/-!
# Totalization of a bifunctor and colimits in the left variable

Let `F : C₁ ⥤ C₂ ⥤ D` be a bifunctor and `K₂` a homological complex in `C₂`. Totalizing `F`
against `K₂` gives a functor `K₁ ↦ mapBifunctor K₁ K₂ F c` on complexes in `C₁`. In degree `n`
its value is the coproduct of the objects `F(K₁ₚ, K₂_q)` over the pairs `(p, q)` lying over `n`.

If every functor `F(-, X₂)` preserves colimits of shape `S`, then so does this totalization
(`HomologicalComplex.preservesColimitsOfShape_map₂HomologicalComplex_flip_obj`): the
totalization is the total complex of the double complex `F(K₁ₚ, K₂_q)`, and totalization sends a
cocone of double complexes which is a colimit cocone in each bidegree to a colimit cocone
(`CategoryTheory.Limits.Cocone.isColimitTotalComplexOfEval`).

For the tensor product of complexes this says that `- ⊗ L` commutes with every colimit that
`- ⊗ X` commutes with for the objects `X` of `C`. This is how colimits of K-flat complexes are
shown to be K-flat.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
  [∀ (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂), HasMapBifunctor K₁ K₂ F c]
  {S : Type*} [Category* S] [HasColimitsOfShape S C₁]
  [∀ X₂ : C₂, PreservesColimitsOfShape S (F.flip.obj X₂)]

/-- Totalizing a bifunctor `F` against a fixed right complex preserves the colimits of shape
`S` in the left variable, provided each functor `F(-, X₂)` does: the totalization is the total
complex of the double complex `F(K₁ₚ, K₂_q)`, whose term `(p, q)` is the image of the term `p` of
`K₁` under `F(-, K₂_q)`. -/
instance preservesColimitsOfShape_map₂HomologicalComplex_flip_obj
    (K₂ : HomologicalComplex C₂ c₂) :
    PreservesColimitsOfShape S ((F.map₂HomologicalComplex c₁ c₂ c).flip.obj K₂) :=
  ⟨fun {G} ↦ ⟨fun {s} hs ↦ by
    let B := (F.mapBifunctorHomologicalComplex c₁ c₂).flip.obj K₂
    have : ∀ j, ((G ⋙ B).obj j).HasTotal c := fun j ↦
      inferInstanceAs (HasMapBifunctor (G.obj j) K₂ F c)
    have : (B.mapCocone s).pt.HasTotal c := inferInstanceAs (HasMapBifunctor s.pt K₂ F c)
    have h := (B.mapCocone s).isColimitTotalComplexOfEval c fun p q ↦
      isColimitOfPreserves (eval C₁ c₁ p ⋙ F.flip.obj (K₂.X q)) hs
    -- the two diagrams agree, up to `F(K₁ₚ, -)` applied to the identity of `K₂`
    let α : (G ⋙ B).totalComplex c ≅ G ⋙ (F.map₂HomologicalComplex c₁ c₂ c).flip.obj K₂ :=
      NatIso.ofComponents (fun j ↦ Iso.refl _) fun f ↦ by
        dsimp [mapBifunctorMap]
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact ⟨IsColimit.equivOfNatIsoOfIso α ((B.mapCocone s).totalComplex c)
      (((F.map₂HomologicalComplex c₁ c₂ c).flip.obj K₂).mapCocone s)
      (Cocone.ext (Iso.refl _) fun j ↦ by
        dsimp [mapBifunctorMap]
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        exact (Category.comp_id _).trans (Category.id_comp _)) h⟩⟩⟩

end HomologicalComplex
