/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Fullness of a functor from the graphs of morphisms

Let `F : C ⥤ D` preserve binary products and reflect isomorphisms. A morphism `φ : F X ⟶ F Y`
is determined by its graph, the split monomorphism `F X ⟶ F (X ⨯ Y)` with components `𝟙` and `φ`.
If the graph is, up to isomorphism, the image of a morphism `V ⟶ X ⨯ Y`, then its first component
`V ⟶ X` is an isomorphism, because its image under `F` is, and `φ` is the image of the composite
`X ≅ V ⟶ Y`. So `F` is full as soon as every split monomorphism into an object `F Z` is the image
of a morphism into `Z` (`CategoryTheory.Functor.full_of_exists_iso_of_isSplitMono`).

For categories of covers this is the usual reduction of fullness to subobjects: a morphism of
covers is an open and closed subscheme of the fibre product which projects isomorphically onto the
source.
-/

public section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- **Fullness from graphs.** A functor `F` that preserves binary products and reflects
isomorphisms is full if every split monomorphism `j : W ⟶ F Z` is isomorphic over `F Z` to the
image `F i` of a morphism `i : V ⟶ Z`. -/
theorem full_of_exists_iso_of_isSplitMono [HasBinaryProducts C] (F : C ⥤ D)
    [PreservesLimitsOfShape (Discrete WalkingPair) F] [F.ReflectsIsomorphisms]
    (h : ∀ (Z : C) {W : D} (j : W ⟶ F.obj Z) [IsSplitMono j],
      ∃ (V : C) (i : V ⟶ Z) (e : F.obj V ≅ W), e.hom ≫ j = F.map i) : F.Full where
  map_surjective {X Y} φ := by
    -- `F (X ⨯ Y)` is a product of `F X` and `F Y`; let `γ` be the graph of `φ`.
    have : HasBinaryProduct (F.obj X) (F.obj Y) :=
      ⟨⟨_, isLimitOfHasBinaryProductOfPreservesLimit F X Y⟩⟩
    let γ : F.obj X ⟶ F.obj (X ⨯ Y) :=
      prod.lift (𝟙 _) φ ≫ CategoryTheory.inv (prodComparison F X Y)
    have hγ₁ : γ ≫ F.map prod.fst = 𝟙 _ := by simp [γ, inv_prodComparison_map_fst]
    have hγ₂ : γ ≫ F.map prod.snd = φ := by simp [γ, inv_prodComparison_map_snd]
    have : IsSplitMono γ := ⟨⟨F.map prod.fst, hγ₁⟩⟩
    obtain ⟨V, i, e, he⟩ := h (X ⨯ Y) γ
    have h₁ : F.map (i ≫ prod.fst) = e.hom := by
      rw [F.map_comp, ← he, Category.assoc, hγ₁, Category.comp_id]
    have h₂ : F.map (i ≫ prod.snd) = e.hom ≫ φ := by
      rw [F.map_comp, ← he, Category.assoc, hγ₂]
    have : IsIso (F.map (i ≫ prod.fst)) := h₁ ▸ inferInstance
    have : IsIso (i ≫ prod.fst) := isIso_of_reflects_iso _ F
    refine ⟨CategoryTheory.inv (i ≫ prod.fst) ≫ i ≫ prod.snd, ?_⟩
    rw [F.map_comp, F.map_inv, IsIso.inv_comp_eq, h₁, h₂]

end CategoryTheory.Functor
