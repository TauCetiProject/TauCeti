/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Comparisons and morphisms in categorical pullbacks

The fully faithful functor `toComma F G` remembers the comparison as an arrow. A square of functors
that commutes up to a natural isomorphism `e` gives a functor `patchingFunctor e` from its corner to
the categorical pullback of the other two sides. When `A` and `C` are idempotent complete, so is
`F ⊡ G`, and idempotents split componentwise.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

/-- Regard an invertible comparison as an arrow in the comma category. -/
-- The projections must reduce in the types of the comparison arrow and the morphism components.
@[expose] def toComma : F ⊡ G ⥤ Comma F G where
  obj x := ⟨x.fst, x.snd, x.iso.hom⟩
  map f := ⟨f.fst, f.snd, f.w⟩

@[simp] theorem toComma_obj_left (x : F ⊡ G) : ((toComma F G).obj x).left = x.fst := (rfl)

@[simp] theorem toComma_obj_right (x : F ⊡ G) : ((toComma F G).obj x).right = x.snd := (rfl)

/-- The arrow in the comma object is the forward comparison. -/
@[simp] theorem toComma_obj_hom (x : F ⊡ G) : ((toComma F G).obj x).hom = x.iso.hom :=
  (rfl)

/-- The left map in the comma category is the first component of the pullback morphism. -/
@[simp] theorem toComma_map_left {x y : F ⊡ G} (f : x ⟶ y) :
    ((toComma F G).map f).left = f.fst :=
  (rfl)

/-- The right map in the comma category is the second component of the pullback morphism. -/
@[simp] theorem toComma_map_right {x y : F ⊡ G} (f : x ⟶ y) :
    ((toComma F G).map f).right = f.snd :=
  (rfl)

/-- The left projection after the comma embedding is the first pullback projection. -/
@[simp] theorem toComma_comp_fst : toComma F G ⋙ Comma.fst F G = π₁ F G := (rfl)

/-- The right projection after the comma embedding is the second pullback projection. -/
@[simp] theorem toComma_comp_snd : toComma F G ⋙ Comma.snd F G = π₂ F G := (rfl)

/-- The functor `toComma F G` is fully faithful. -/
def fullyFaithfulToComma : (toComma F G).FullyFaithful where
  preimage f := ⟨f.left, f.right, f.w⟩
  map_preimage _ := (rfl)
  preimage_map _ := (rfl)

/-- The embedding of the categorical pullback into the comma category is full. -/
instance : (toComma F G).Full := (fullyFaithfulToComma F G).full

/-- The embedding of the categorical pullback into the comma category is faithful. -/
instance : (toComma F G).Faithful := (fullyFaithfulToComma F G).faithful

variable {F G} {D : Type u₄} [Category.{v₄} D] {P : D ⥤ A} {Q : D ⥤ C}

/-- The functor from `D` to the categorical pullback of `F` and `G` given by a square
`e : P ⋙ F ≅ Q ⋙ G`. It sends `X` to the patching datum `(P X, Q X, e_X)`. When it is fully
faithful, morphisms of `D` are obtained by patching morphisms of `A` and `C` that agree in `B`. -/
-- The projections must reduce in the types of the comparison and the morphism components.
@[expose] def patchingFunctor (e : P ⋙ F ≅ Q ⋙ G) : D ⥤ F ⊡ G :=
  (CatCommSqOver.toFunctorToCategoricalPullback F G D).obj ⟨P, Q, e⟩

section PatchingFunctor

variable (e : P ⋙ F ≅ Q ⋙ G)

@[simp] theorem patchingFunctor_obj_fst (X : D) : ((patchingFunctor e).obj X).fst = P.obj X := (rfl)

@[simp] theorem patchingFunctor_obj_snd (X : D) : ((patchingFunctor e).obj X).snd = Q.obj X := (rfl)

/-- The comparison in the patching datum of `X` is the component of the square at `X`. -/
@[simp] theorem patchingFunctor_obj_iso (X : D) : ((patchingFunctor e).obj X).iso = e.app X := (rfl)

/-- The first component of the image of a morphism is its image under the first side. -/
@[simp] theorem patchingFunctor_map_fst {X Y : D} (f : X ⟶ Y) :
    ((patchingFunctor e).map f).fst = P.map f := (rfl)

/-- The second component of the image of a morphism is its image under the second side. -/
@[simp] theorem patchingFunctor_map_snd {X Y : D} (f : X ⟶ Y) :
    ((patchingFunctor e).map f).snd = Q.map f := (rfl)

end PatchingFunctor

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
