/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Changing the common target of a categorical pullback

Postcomposition of both legs of a categorical pullback by a fully faithful functor induces an
equivalence of categorical pullbacks. The comparison keeps the two objects and maps their
structure isomorphism through the target functor.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  (F : A ⥤ B) (G : C ⥤ B) (K : B ⥤ D)

/-- Postcompose both legs of a categorical pullback by the same target functor. -/
@[expose]
def mapTarget : CategoricalPullback F G ⥤ CategoricalPullback (F ⋙ K) (G ⋙ K) where
  obj x := ⟨x.fst, x.snd, K.mapIso x.iso⟩
  map f := ⟨f.fst, f.snd, by
    simpa only [Functor.comp_map, Functor.map_comp, Functor.mapIso_hom] using
      congrArg K.map f.w⟩

/-- The object map of `mapTarget` keeps both pullback coordinates and maps the comparison
isomorphism through the target functor. -/
@[simp]
lemma mapTarget_obj (x : CategoricalPullback F G) :
    (mapTarget F G K).obj x = ⟨x.fst, x.snd, K.mapIso x.iso⟩ := rfl

/-- The first coordinate of a target-mapped pullback object is unchanged. -/
@[simp]
lemma mapTarget_obj_fst (x : CategoricalPullback F G) :
    ((mapTarget F G K).obj x).fst = x.fst := rfl

/-- The second coordinate of a target-mapped pullback object is unchanged. -/
@[simp]
lemma mapTarget_obj_snd (x : CategoricalPullback F G) :
    ((mapTarget F G K).obj x).snd = x.snd := rfl

/-- The structural isomorphism of a target-mapped object is sent through the target functor. -/
@[simp]
lemma mapTarget_obj_iso (x : CategoricalPullback F G) :
    ((mapTarget F G K).obj x).iso = K.mapIso x.iso := rfl

/-- The first component of a target-mapped morphism is unchanged. -/
@[simp]
lemma mapTarget_map_fst {x y : CategoricalPullback F G} (f : x ⟶ y) :
    ((mapTarget F G K).map f).fst = f.fst := rfl

/-- The second component of a target-mapped morphism is unchanged. -/
@[simp]
lemma mapTarget_map_snd {x y : CategoricalPullback F G} (f : x ⟶ y) :
    ((mapTarget F G K).map f).snd = f.snd := rfl

/-- The map on pullbacks is faithful because it keeps both morphism coordinates. -/
instance faithful_mapTarget : (mapTarget F G K).Faithful where
  map_injective := by
    intro x y f g h
    apply hom_ext
    · exact congrArg (fun k ↦ k.fst) h
    · exact congrArg (fun k ↦ k.snd) h

/-- A faithful target functor makes the pullback comparison full. -/
instance full_mapTarget [K.Faithful] : (mapTarget F G K).Full where
  map_surjective := by
    intro x y f
    let a : x.fst ⟶ y.fst := by simpa using f.fst
    let b : x.snd ⟶ y.snd := by simpa using f.snd
    have hw := f.w
    simp only [mapTarget_obj_iso, Functor.mapIso_hom] at hw
    refine ⟨⟨a, b, ?_⟩, ?_⟩
    · apply K.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      exact hw
    · apply hom_ext <;> simp [a, b]

/-- A fully faithful target functor makes the pullback comparison essentially surjective. -/
noncomputable instance essSurj_mapTarget [K.Full] [K.Faithful] :
    (mapTarget F G K).EssSurj where
  mem_essImage y := by
    let i : F.obj y.fst ≅ G.obj y.snd := K.preimageIso y.iso
    let z : CategoricalPullback F G := ⟨y.fst, y.snd, i⟩
    refine ⟨z, ⟨mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    simp [z, i, Functor.mapIso_hom]

/-- Postcomposition by a fully faithful functor induces an equivalence on categorical
pullbacks. -/
noncomputable instance isEquivalence_mapTarget [K.Full] [K.Faithful] :
    (mapTarget F G K).IsEquivalence where

end CategoryTheory.Limits.CategoricalPullback
