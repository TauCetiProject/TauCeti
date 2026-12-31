/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom

/-!
# The strict pullback of categories

For functors `F : A ⥤ B` and `G : C ⥤ B`, the strict pullback `StrictCategoricalPullback F G` is
the category whose objects are pairs of an object `a` of `A` and an object `c` of `C` with
`F.obj a = G.obj c`. A morphism is a pair of a morphism of `A` and a morphism of `C` whose images
in `B` agree up to the `eqToHom`s of these equalities. The categories `A`, `B` and `C` may live in
unrelated universes.

The categorical pullback `CategoricalPullback F G` replaces the equality `F.obj a = G.obj c` by a
chosen isomorphism `F.obj a ≅ G.obj c`.

The category of composable pairs of loose arrows of an internal pseudo double category
(`TauCeti.InternalPseudoDoubleCategory`) is the strict pullback of its target and source functors.

## Main declarations

* `TauCeti.StrictCategoricalPullback`: the strict pullback of `F` and `G`, with morphisms
  `TauCeti.StrictCategoricalPullback.Hom`.
* `TauCeti.StrictCategoricalPullback.π₁` and `TauCeti.StrictCategoricalPullback.π₂`: the
  projections to `A` and `C`.
* `TauCeti.StrictCategoricalPullback.π₁_comp_eq_π₂_comp`: the strict pullback square commutes on
  the nose.
* `TauCeti.StrictCategoricalPullback.lift`: the functor to the strict pullback induced by functors
  `H : X ⥤ A` and `K : X ⥤ C` with `H ⋙ F = K ⋙ G`. It is the unique functor with projections `H`
  and `K` (`StrictCategoricalPullback.lift_comp_π₁`, `StrictCategoricalPullback.lift_comp_π₂`,
  `StrictCategoricalPullback.functor_ext`).
* `TauCeti.StrictCategoricalPullback.mkIso`: an isomorphism in the strict pullback from compatible
  isomorphisms in `A` and `C`.
-/

public section

namespace TauCeti

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  {F : A ⥤ B} {G : C ⥤ B}

/-- The strict pullback of `F : A ⥤ B` and `G : C ⥤ B`: pairs of an object of `A` and an object
of `C` with equal images in `B`. -/
@[ext]
structure StrictCategoricalPullback (F : A ⥤ B) (G : C ⥤ B) where
  /-- The object of `A`. -/
  fst : A
  /-- The object of `C`. -/
  snd : C
  /-- The two objects have the same image in `B`. -/
  eq : F.obj fst = G.obj snd

/-- A morphism of the strict pullback: a morphism of `A` and a morphism of `C` whose images in `B`
agree up to the identifications of their endpoints. -/
@[ext]
structure StrictCategoricalPullback.Hom (X Y : StrictCategoricalPullback F G) where
  /-- The morphism of `A`. -/
  fst : X.fst ⟶ Y.fst
  /-- The morphism of `C`. -/
  snd : X.snd ⟶ Y.snd
  /-- The images of the two morphisms in `B` agree up to `eqToHom`. -/
  eq : F.map fst ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map snd := by cat_disch

attribute [reassoc (attr := simp)] StrictCategoricalPullback.Hom.eq

namespace StrictCategoricalPullback

/-- The category structure on the strict pullback, with componentwise identities and
composition. -/
instance category : Category.{max v₁ v₃} (StrictCategoricalPullback F G) where
  Hom X Y := StrictCategoricalPullback.Hom X Y
  id X := ⟨𝟙 X.fst, 𝟙 X.snd, by simp⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, by simp⟩

/-- Two morphisms in `StrictCategoricalPullback F G` are equal when their components agree. -/
@[ext]
theorem hom_ext {X Y : StrictCategoricalPullback F G} {φ ψ : X ⟶ Y}
    (hf : φ.fst = ψ.fst) (hs : φ.snd = ψ.snd) : φ = ψ :=
  StrictCategoricalPullback.Hom.ext hf hs

/-- The image under `F` of the first component of a morphism is the image under `G` of its second
component, conjugated by the identifications of the endpoints. -/
theorem map_fst_eq {X Y : StrictCategoricalPullback F G} (φ : X ⟶ Y) :
    F.map φ.fst = eqToHom X.eq ≫ G.map φ.snd ≫ eqToHom Y.eq.symm :=
  ((comp_eqToHom_iff Y.eq _ _).mp φ.eq).trans (Category.assoc _ _ _)

/-- The first component of an identity morphism is an identity. -/
@[simp]
theorem id_fst (X : StrictCategoricalPullback F G) :
    (𝟙 X : X ⟶ X).fst = 𝟙 X.fst := (rfl)

/-- The second component of an identity morphism is an identity. -/
@[simp]
theorem id_snd (X : StrictCategoricalPullback F G) :
    (𝟙 X : X ⟶ X).snd = 𝟙 X.snd := (rfl)

/-- The first component of a composite is the composite of the first components. -/
@[simp]
theorem comp_fst {X Y Z : StrictCategoricalPullback F G} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).fst = φ.fst ≫ ψ.fst := (rfl)

/-- The second component of a composite is the composite of the second components. -/
@[simp]
theorem comp_snd {X Y Z : StrictCategoricalPullback F G} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).snd = φ.snd ≫ ψ.snd := (rfl)

/-- The first component of an equality morphism is the equality morphism of first components. -/
@[simp]
theorem eqToHom_fst {P Q : StrictCategoricalPullback F G} (h : P = Q) :
    (eqToHom h).fst = eqToHom (congrArg StrictCategoricalPullback.fst h) := by
  subst h; rfl

/-- The second component of an equality morphism is the equality morphism of second components. -/
@[simp]
theorem eqToHom_snd {P Q : StrictCategoricalPullback F G} (h : P = Q) :
    (eqToHom h).snd = eqToHom (congrArg StrictCategoricalPullback.snd h) := by
  subst h; rfl

variable (F G) in
/-- The first projection from the strict pullback `StrictCategoricalPullback F G` to `A`. -/
-- The body is exposed: the types in `π₁_map` depend on its action on objects.
@[expose]
def π₁ : StrictCategoricalPullback F G ⥤ A where
  obj X := X.fst
  map φ := φ.fst

variable (F G) in
/-- The second projection from the strict pullback `StrictCategoricalPullback F G` to `C`. -/
-- The body is exposed: the types in `π₂_map` depend on its action on objects.
@[expose]
def π₂ : StrictCategoricalPullback F G ⥤ C where
  obj X := X.snd
  map φ := φ.snd

/-- The first projection sends an object to its first component. -/
@[simp]
theorem π₁_obj (X : StrictCategoricalPullback F G) :
    (π₁ F G).obj X = X.fst := (rfl)

/-- The first projection sends a morphism to its first component. -/
@[simp]
theorem π₁_map {X Y : StrictCategoricalPullback F G} (φ : X ⟶ Y) :
    (π₁ F G).map φ = φ.fst := (rfl)

/-- The second projection sends an object to its second component. -/
@[simp]
theorem π₂_obj (X : StrictCategoricalPullback F G) :
    (π₂ F G).obj X = X.snd := (rfl)

/-- The second projection sends a morphism to its second component. -/
@[simp]
theorem π₂_map {X Y : StrictCategoricalPullback F G} (φ : X ⟶ Y) :
    (π₂ F G).map φ = φ.snd := (rfl)

/-- The strict pullback square commutes. -/
theorem π₁_comp_eq_π₂_comp :
    π₁ F G ⋙ F = π₂ F G ⋙ G :=
  Functor.ext (fun X => X.eq) fun _ _ φ => map_fst_eq φ

/-! ### The universal property -/

section lift

variable {X : Type u₄} [Category.{v₄} X]

/-- The functor to the strict pullback induced by functors `H : X ⥤ A` and `K : X ⥤ C` with
`H ⋙ F = K ⋙ G`, sending `x` to the pair `(H x, K x)`. -/
-- The body is exposed and reducible for instances: the types in `lift_map_fst` and `lift_map_snd`
-- depend on the action on objects, which `simp` has to unfold to compose their right-hand sides.
@[expose, implicit_reducible, simps obj_fst obj_snd map_fst map_snd]
def lift (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) : X ⥤ StrictCategoricalPullback F G where
  obj x := ⟨H.obj x, K.obj x, Functor.congr_obj w x⟩
  map f := ⟨H.map f, K.map f, by simpa [eqToHom_app] using (eqToHom w).naturality f⟩

/-- The composite of `lift H K w` with the first projection is `H`. -/
@[simp]
theorem lift_comp_π₁ (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) :
    lift H K w ⋙ π₁ F G = H := (rfl)

/-- The composite of `lift H K w` with the second projection is `K`. -/
@[simp]
theorem lift_comp_π₂ (H : X ⥤ A) (K : X ⥤ C) (w : H ⋙ F = K ⋙ G) :
    lift H K w ⋙ π₂ F G = K := (rfl)

/-- Two functors to the strict pullback are equal if their composites with both projections are. -/
theorem functor_ext {S T : X ⥤ StrictCategoricalPullback F G}
    (h₁ : S ⋙ π₁ F G = T ⋙ π₁ F G)
    (h₂ : S ⋙ π₂ F G = T ⋙ π₂ F G) : S = T :=
  Functor.ext
    (fun x ↦ StrictCategoricalPullback.ext (Functor.congr_obj h₁ x) (Functor.congr_obj h₂ x))
    fun _ _ f ↦ hom_ext
      (by simpa [π₁] using Functor.congr_hom h₁ f)
      (by simpa [π₂] using Functor.congr_hom h₂ f)

end lift

/-! ### Isomorphisms -/

/-- Isomorphisms `e₁` in `A` and `e₂` in `C` whose images in `B` agree up to the `eqToHom`s of the
two objects define an isomorphism in the strict pullback. This is modelled on Mathlib's constructor
`CategoryTheory.Limits.CategoricalPullback.mkIso` for the pseudopullback. -/
def mkIso {X Y : StrictCategoricalPullback F G} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd)
    (w : F.map e₁.hom ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map e₂.hom) : X ≅ Y where
  hom := ⟨e₁.hom, e₂.hom, w⟩
  inv := ⟨e₁.inv, e₂.inv, by simpa using F.map e₁.inv ≫= w.symm =≫ G.map e₂.inv⟩
  hom_inv_id := hom_ext e₁.hom_inv_id e₂.hom_inv_id
  inv_hom_id := hom_ext e₁.inv_hom_id e₂.inv_hom_id

/-- The morphism of `mkIso e₁ e₂ w` has first component `e₁.hom`. -/
@[simp]
lemma mkIso_hom_fst {X Y : StrictCategoricalPullback F G} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd)
    (w : F.map e₁.hom ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map e₂.hom) :
    (mkIso e₁ e₂ w).hom.fst = e₁.hom :=
  (rfl)

/-- The morphism of `mkIso e₁ e₂ w` has second component `e₂.hom`. -/
@[simp]
lemma mkIso_hom_snd {X Y : StrictCategoricalPullback F G} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd)
    (w : F.map e₁.hom ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map e₂.hom) :
    (mkIso e₁ e₂ w).hom.snd = e₂.hom :=
  (rfl)

/-- The inverse of `mkIso e₁ e₂ w` has first component `e₁.inv`. -/
@[simp]
lemma mkIso_inv_fst {X Y : StrictCategoricalPullback F G} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd)
    (w : F.map e₁.hom ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map e₂.hom) :
    (mkIso e₁ e₂ w).inv.fst = e₁.inv :=
  (rfl)

/-- The inverse of `mkIso e₁ e₂ w` has second component `e₂.inv`. -/
@[simp]
lemma mkIso_inv_snd {X Y : StrictCategoricalPullback F G} (e₁ : X.fst ≅ Y.fst) (e₂ : X.snd ≅ Y.snd)
    (w : F.map e₁.hom ≫ eqToHom Y.eq = eqToHom X.eq ≫ G.map e₂.hom) :
    (mkIso e₁ e₂ w).inv.snd = e₂.inv :=
  (rfl)

end StrictCategoricalPullback

end TauCeti
