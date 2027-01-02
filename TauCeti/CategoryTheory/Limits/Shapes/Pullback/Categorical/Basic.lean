/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Comparisons and morphisms in categorical pullbacks

The fully faithful functor `toComma F G` remembers the comparison as an arrow. A square of functors
that commutes up to a natural isomorphism `e` gives a functor `patchingFunctor e` from its corner to
the categorical pullback of the other two sides, and every functor to the categorical pullback is
isomorphic to one of this form (`isoPatchingFunctor`). The lemma `mkNatIso_coherence` checks the
compatibility that Mathlib's `CategoricalPullback.mkNatIso` asks for objectwise.

Isomorphisms and morphisms of `F ⊡ G` are also described by their components: `nonempty_iso_iff`
says when two objects are isomorphic, and `mem_range_π₂_map_iff` and `mem_range_π₁_map_iff` say
which morphisms of one component come from morphisms of `F ⊡ G`.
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

variable {F G}

/-- The compatibility required by Mathlib's `CategoricalPullback.mkNatIso` holds when it holds at
each object, where it relates the comparisons of the images. -/
theorem mkNatIso_coherence {X : Type u₄} [Category.{v₄} X] (J K : X ⥤ F ⊡ G)
    (e₁ : J ⋙ π₁ F G ≅ K ⋙ π₁ F G) (e₂ : J ⋙ π₂ F G ≅ K ⋙ π₂ F G)
    (h : ∀ x, F.map (e₁.hom.app x) ≫ (K.obj x).iso.hom =
      (J.obj x).iso.hom ≫ G.map (e₂.hom.app x)) :
    Functor.whiskerRight e₁.hom F ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft K (CatCommSq.iso (π₁ F G) (π₂ F G) F G).hom ≫
        (Functor.associator _ _ _).inv =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft J (CatCommSq.iso (π₁ F G) (π₂ F G) F G).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e₂.hom G := by
  ext x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, catCommSq_iso_hom_app, Functor.associator_inv_app, Category.id_comp]
  -- The remaining identity lives over `G.obj ((π₂ F G).obj (K.obj x))`, which is
  -- `G.obj (K.obj x).snd` only by definition, so `simp` cannot remove it.
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (h x)

/-- Two objects of `F ⊡ G` are isomorphic exactly when there are isomorphisms between their first
and between their second components which are compatible with the structural isomorphisms. -/
theorem nonempty_iso_iff {x y : F ⊡ G} :
    Nonempty (x ≅ y) ↔ ∃ (f : x.fst ≅ y.fst) (g : x.snd ≅ y.snd),
      F.map f.hom ≫ y.iso.hom = x.iso.hom ≫ G.map g.hom :=
  ⟨fun ⟨e⟩ ↦ ⟨(π₁ F G).mapIso e, (π₂ F G).mapIso e, e.hom.w⟩, fun ⟨f, g, w⟩ ↦ ⟨mkIso f g w⟩⟩

/-- A morphism between the second components of two objects of `F ⊡ G` comes from a morphism of
`F ⊡ G` exactly when its transport along the structural isomorphisms is in the image of `F`. -/
theorem mem_range_π₂_map_iff {x y : F ⊡ G} {g : x.snd ⟶ y.snd} :
    g ∈ Set.range (fun m : x ⟶ y ↦ (π₂ F G).map m) ↔
      x.iso.hom ≫ G.map g ≫ y.iso.inv ∈ Set.range (fun f : x.fst ⟶ y.fst ↦ F.map f) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m.fst, by simp⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨f, g, by simp [hf]⟩, rfl⟩

/-- A morphism between the first components of two objects of `F ⊡ G` comes from a morphism of
`F ⊡ G` exactly when its transport along the structural isomorphisms is in the image of `G`. -/
theorem mem_range_π₁_map_iff {x y : F ⊡ G} {f : x.fst ⟶ y.fst} :
    f ∈ Set.range (fun m : x ⟶ y ↦ (π₁ F G).map m) ↔
      x.iso.inv ≫ F.map f ≫ y.iso.hom ∈ Set.range (fun g : x.snd ⟶ y.snd ↦ G.map g) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m.snd, by simp⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨f, g, by simp [hg]⟩, rfl⟩

variable {D : Type u₄} [Category.{v₄} D] {P : D ⥤ A} {Q : D ⥤ C}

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

/-- A functor `J` to a categorical pullback is isomorphic to the functor `patchingFunctor e` of a
square `e` on its two projections, if the components of `e` are the structural isomorphisms of the
objects `J X`. The components of the isomorphism are identities. -/
def isoPatchingFunctor (J : D ⥤ F ⊡ G) (e : (J ⋙ π₁ F G) ⋙ F ≅ (J ⋙ π₂ F G) ⋙ G)
    (h : ∀ X, e.hom.app X = (J.obj X).iso.hom) : J ≅ patchingFunctor e :=
  have w (X : D) : F.map (𝟙 (J.obj X).fst) ≫ (J.obj X).iso.hom =
      (J.obj X).iso.hom ≫ G.map (𝟙 (J.obj X).snd) := by simp
  mkNatIso (Iso.refl (J ⋙ π₁ F G)) (Iso.refl (J ⋙ π₂ F G))
    (mkNatIso_coherence J (patchingFunctor e) (Iso.refl _) (Iso.refl _) fun X ↦ by
      rw [patchingFunctor_obj_iso, Iso.app_hom, h X]
      -- The components of `Iso.refl (J ⋙ π₁ F G)` and `Iso.refl (J ⋙ π₂ F G)` are the identities in
      -- `w X`, at `(π₁ F G).obj (J.obj X)`, which is `(J.obj X).fst` only by definition, and
      -- similarly for `π₂`.
      exact w X)

section IsoPatchingFunctor

variable (J : D ⥤ F ⊡ G) (e : (J ⋙ π₁ F G) ⋙ F ≅ (J ⋙ π₂ F G) ⋙ G)
  (h : ∀ X, e.hom.app X = (J.obj X).iso.hom)

@[simp] theorem isoPatchingFunctor_hom_app_fst (X : D) :
    ((isoPatchingFunctor J e h).hom.app X).fst = 𝟙 (J.obj X).fst := (rfl)

@[simp] theorem isoPatchingFunctor_hom_app_snd (X : D) :
    ((isoPatchingFunctor J e h).hom.app X).snd = 𝟙 (J.obj X).snd := (rfl)

@[simp] theorem isoPatchingFunctor_inv_app_fst (X : D) :
    ((isoPatchingFunctor J e h).inv.app X).fst = 𝟙 (J.obj X).fst := (rfl)

@[simp] theorem isoPatchingFunctor_inv_app_snd (X : D) :
    ((isoPatchingFunctor J e h).inv.app X).snd = 𝟙 (J.obj X).snd := (rfl)

end IsoPatchingFunctor

end CategoryTheory.Limits.CategoricalPullback
