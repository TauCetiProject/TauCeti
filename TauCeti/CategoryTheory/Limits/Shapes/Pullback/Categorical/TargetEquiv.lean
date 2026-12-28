/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Changing the common target of a categorical pullback

Postcomposition of both legs of a categorical pullback gives a faithful comparison functor.
It is full when the target functor is faithful, and essentially surjective when that functor lifts
the isomorphisms between the relevant objects. With a faithful target functor, these conditions
give an equivalence of categorical pullbacks.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  (F : A ⥤ B) (G : C ⥤ B) (K : B ⥤ D)

/-- Postcompose both legs of a categorical pullback by the same target functor. -/
@[expose]
def mapTarget : CategoricalPullback F G ⥤ CategoricalPullback (F ⋙ K) (G ⋙ K) :=
  patchingFunctor (P := π₁ F G) (Q := π₂ F G) (Functor.isoWhiskerRight (catCommSq F G).iso K)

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

/-- The comparison map is faithful by cancelling the faithful comma embedding after it. -/
instance faithful_mapTarget : (mapTarget F G K).Faithful :=
  Functor.Faithful.of_comp_eq (F := mapTarget F G K)
    (G := toComma (F ⋙ K) (G ⋙ K)) (H := toComma F G ⋙ Comma.post F G K) rfl

/-- A faithful target functor makes the pullback comparison full by cancelling the comma
embedding. -/
instance full_mapTarget [K.Faithful] : (mapTarget F G K).Full :=
  Functor.Full.of_comp_faithful_iso (F := mapTarget F G K)
    (G := toComma (F ⋙ K) (G ⋙ K)) (H := toComma F G ⋙ Comma.post F G K) (Iso.refl _)

/-- If every isomorphism between values of `F` and `G` lifts along `K`, then `mapTarget` is
essentially surjective. -/
theorem essSurj_mapTarget_of_mapIso_surjective
    (hK : ∀ a c, Function.Surjective (fun i : F.obj a ≅ G.obj c ↦ K.mapIso i)) :
    (mapTarget F G K).EssSurj where
  mem_essImage y := by
    obtain ⟨i, hi⟩ := hK y.fst y.snd y.iso
    let z : CategoricalPullback F G := ⟨y.fst, y.snd, i⟩
    refine ⟨z, ⟨mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    simpa [z, Functor.mapIso_hom] using congrArg Iso.hom hi.symm

/-- A fully faithful target functor makes the pullback comparison essentially surjective. -/
noncomputable instance essSurj_mapTarget [K.Full] [K.Faithful] :
    (mapTarget F G K).EssSurj :=
  essSurj_mapTarget_of_mapIso_surjective F G K fun _ _ i =>
    ⟨K.preimageIso i, by
      apply Iso.ext
      change K.map (K.preimage i.hom) = i.hom
      exact K.map_preimage i.hom⟩

/-- If the target functor lifts every relevant isomorphism and is faithful, then the pullback
comparison is an equivalence. -/
theorem isEquivalence_mapTarget_of_mapIso_surjective
    (hK : ∀ a c, Function.Surjective (fun i : F.obj a ≅ G.obj c ↦ K.mapIso i)) [K.Faithful] :
    (mapTarget F G K).IsEquivalence :=
  { faithful := inferInstance
    full := inferInstance
    essSurj := essSurj_mapTarget_of_mapIso_surjective F G K hK }

/-- Postcomposition by a fully faithful functor induces an equivalence on categorical
pullbacks. -/
noncomputable instance isEquivalence_mapTarget [K.Full] [K.Faithful] :
    (mapTarget F G K).IsEquivalence :=
  isEquivalence_mapTarget_of_mapIso_surjective F G K fun _ _ i =>
    ⟨K.preimageIso i, by
      apply Iso.ext
      change K.map (K.preimage i.hom) = i.hom
      exact K.map_preimage i.hom⟩

end CategoryTheory.Limits.CategoricalPullback
