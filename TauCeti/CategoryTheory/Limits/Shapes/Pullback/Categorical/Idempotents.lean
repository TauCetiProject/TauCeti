/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Idempotent completeness of categorical pullbacks

For functors `F : A ⥤ B` and `G : C ⥤ B` with `A` and `C` idempotent complete, the categorical
pullback `F ⊡ G` is idempotent complete, and idempotents split componentwise
(`CategoryTheory.Limits.CategoricalPullback.isIdempotentComplete`).
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] {F : A ⥤ B} {G : C ⥤ B}

/-- **Idempotents split componentwise in a categorical pullback.** If `(e₁, e₂)` is an idempotent
endomorphism of `(a, c, α)` and `e₁`, `e₂` split through `a'` and `c'`, then `(e₁, e₂)` splits
through `(a', c', α')`, where `α'` is the restriction of `α`. No condition on `B` is needed. -/
instance isIdempotentComplete [IsIdempotentComplete A] [IsIdempotentComplete C] :
    IsIdempotentComplete (F ⊡ G) where
  idempotents_split x p hp := by
    obtain ⟨a, i₁, r₁, h₁, h₁'⟩ :=
      IsIdempotentComplete.idempotents_split x.fst p.fst congr($(hp).fst)
    obtain ⟨c, i₂, r₂, h₂, h₂'⟩ :=
      IsIdempotentComplete.idempotents_split x.snd p.snd congr($(hp).snd)
    have w : F.map r₁ ≫ F.map i₁ ≫ x.iso.hom = x.iso.hom ≫ G.map r₂ ≫ G.map i₂ := by
      rw [← F.map_comp_assoc, ← G.map_comp, h₁', h₂', p.w]
    have w' : G.map r₂ ≫ G.map i₂ ≫ x.iso.inv = x.iso.inv ≫ F.map r₁ ≫ F.map i₁ := by
      rw [Iso.eq_inv_comp, ← reassoc_of% w, Iso.hom_inv_id, Category.comp_id]
    have hF : F.map i₁ ≫ F.map r₁ = 𝟙 _ := by rw [← F.map_comp, h₁, F.map_id]
    have hG : G.map i₂ ≫ G.map r₂ = 𝟙 _ := by rw [← G.map_comp, h₂, G.map_id]
    refine ⟨⟨a, c, ⟨F.map i₁ ≫ x.iso.hom ≫ G.map r₂, G.map i₂ ≫ x.iso.inv ≫ F.map r₁, ?_, ?_⟩⟩,
      ⟨i₁, i₂, ?_⟩, ⟨r₁, r₂, ?_⟩, hom_ext h₁ h₂, hom_ext h₁' h₂'⟩
    · simp [reassoc_of% w', hF]
    · simp [reassoc_of% w, hG]
    · simp [← w, reassoc_of% hF]
    · simp [reassoc_of% w, hG]

end CategoryTheory.Limits.CategoricalPullback
