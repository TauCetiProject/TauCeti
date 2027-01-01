/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Basic lemmas for functors

This module provides `CategoryTheory.Functor.comp_square` for horizontally composing strictly
commuting squares of functors, `CategoryTheory.Functor.map_id_comp_eq_comp_map_id` for
composing with images of identities, `CategoryTheory.Functor.comp_eq_map_comp_of_eq_id` for
composing with endomorphisms equal to identities,
`CategoryTheory.Functor.map_comp_map_comp_eq_of_eq_id` for the image of a commutative square, up to
an identity, `CategoryTheory.Functor.map_comp_map_comp_map_eq` for the images of two equal triple
composites, and
`CategoryTheory.Functor.map_eq_map_iff_of_iso`: naturally isomorphic functors identify the same
pairs of parallel morphisms.
`CategoryTheory.Functor.map_natTrans_naturality` expresses naturality on presheaf sections.
`CategoryTheory.Functor.FullyFaithful.nonempty_iso_obj_iff`: a fully faithful functor preserves and
reflects whether two objects are isomorphic.
`CategoryTheory.Functor.isIso_map_iff_exists_inverse` characterizes invertibility under a full
functor by inverse identities after applying the functor.
The preimages of isomorphisms under a full and faithful functor are compatible with identities,
inverses and composition (`CategoryTheory.Functor.preimageIso_refl`,
`CategoryTheory.Functor.preimageIso_symm`, `CategoryTheory.Functor.preimageIso_trans`).
`CategoryTheory.NatIso.comp_map_conj_iff` transports a commutative square along natural
isomorphisms, in particular a naturality square (`CategoryTheory.NatIso.naturality_conj_iff`).
-/

public section

namespace CategoryTheory.Functor

open Opposite

/-- Presheaf restriction commutes with the components of a natural transformation. -/
theorem map_natTrans_naturality {C D : Type*} [Category* C] [Category* D]
    (P : Dᵒᵖ ⥤ Type*) {F G : C ⥤ D} (η : F ⟶ G) {U V : C} (g : U ⟶ V)
    (x : P.obj (op (G.obj V))) :
    P.map (F.map g).op (P.map (η.app V).op x) = P.map (η.app U).op (P.map (G.map g).op x) := by
  rw [← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun k ↦ P.map k.op x) (η.naturality g)

/-- Equal morphisms between images of two functors remain equal after composing with the
image of the source identity on the left and the image of the target identity on the right. -/
lemma map_id_comp_eq_comp_map_id {D₁ D₂ E : Type*} [Category D₁] [Category D₂] [Category E]
    (F : D₁ ⥤ E) (G : D₂ ⥤ E) {X : D₁} {Y : D₂} {f g : F.obj X ⟶ G.obj Y}
    (h : f = g) : F.map (𝟙 X) ≫ f = g ≫ G.map (𝟙 Y) := by
  simp [h]

/-- A functor carries a commutative square to a commutative square, also after composing one side
with an endomorphism equal to the identity. That hypothesis is an equation, so that the lemma
applies by unification when the sources and targets agree only up to unfolding. -/
theorem map_comp_map_comp_eq_of_eq_id {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X X₁ X₁' X₂ : C} {a : X ⟶ X₁} {b : X₁ ⟶ X₂} {a' : X ⟶ X₁'} {b' : X₁' ⟶ X₂}
    (h : a ≫ b = a' ≫ b') {e : F.obj X₂ ⟶ F.obj X₂} (he : e = 𝟙 _) :
    F.map a ≫ F.map b ≫ e = F.map a' ≫ F.map b' := by
  rw [he, Category.comp_id, ← F.map_comp, h, F.map_comp]

/-- A functor carries an equality of two triple composites to the equality of the composites of the
images. Unlike rewriting with `CategoryTheory.Functor.map_comp`, applying it only unifies the
intermediate objects, so it also applies when these agree with those of the images only up to
unfolding. -/
theorem map_comp_map_comp_map_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X X₁ X₂ X₁' X₂' X₃ : C} {a : X ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {a' : X ⟶ X₁'}
    {b' : X₁' ⟶ X₂'} {c' : X₂' ⟶ X₃} (h : a ≫ b ≫ c = a' ≫ b' ≫ c') :
    F.map a ≫ F.map b ≫ F.map c = F.map a' ≫ F.map b' ≫ F.map c' := by
  simp only [← F.map_comp, h]

/-- Endomorphisms equal to identities commute with a morphism `e : F.obj X ⟶ Y`, one of them being
applied through `F`. The hypotheses are equations, so that the lemma applies by unification when the
sources and targets agree only up to unfolding. -/
lemma comp_eq_map_comp_of_eq_id {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X : C}
    {Y : D} (e : F.obj X ⟶ Y) {u : X ⟶ X} {v : Y ⟶ Y} (hu : u = 𝟙 X) (hv : v = 𝟙 Y) :
    e ≫ v = F.map u ≫ e := by
  simp [hu, hv]

/-- Horizontally compose two strictly commuting squares of functors. -/
lemma comp_square {𝒮 𝒯 𝒰 𝒳 𝒴 𝒵 : Type*}
    [Category* 𝒮] [Category* 𝒯] [Category* 𝒰]
    [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
    {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {r : 𝒵 ⥤ 𝒰}
    {F₁ : 𝒳 ⥤ 𝒴} {F₂ : 𝒴 ⥤ 𝒵} {f₁ : 𝒮 ⥤ 𝒯} {f₂ : 𝒯 ⥤ 𝒰}
    (w₁ : F₁ ⋙ q = p ⋙ f₁) (w₂ : F₂ ⋙ r = q ⋙ f₂) :
    (F₁ ⋙ F₂) ⋙ r = p ⋙ (f₁ ⋙ f₂) := by
  calc (F₁ ⋙ F₂) ⋙ r
    _ = F₁ ⋙ (F₂ ⋙ r) := rfl
    _ = F₁ ⋙ (q ⋙ f₂) := congrArg (F₁ ⋙ ·) w₂
    _ = (F₁ ⋙ q) ⋙ f₂ := rfl
    _ = (p ⋙ f₁) ⋙ f₂ := congrArg (· ⋙ f₂) w₁
    _ = p ⋙ (f₁ ⋙ f₂) := rfl

/-- Naturally isomorphic functors identify the same pairs of parallel morphisms. -/
lemma map_eq_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (e : F ≅ G) {X Y : C} {f g : X ⟶ Y} : F.map f = F.map g ↔ G.map f = G.map g where
  mp h := by rw [← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g, h]
  mpr h := by rw [← NatIso.naturality_2 e f, ← NatIso.naturality_2 e g, h]

/-- Under a fully faithful functor, two objects have isomorphic images exactly when they are
isomorphic. -/
theorem FullyFaithful.nonempty_iso_obj_iff {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    (hF : F.FullyFaithful) {X Y : C} : Nonempty (F.obj X ≅ F.obj Y) ↔ Nonempty (X ≅ Y) :=
  hF.isoEquiv.nonempty_congr.symm

/-- A full functor sends a morphism to an isomorphism exactly when some morphism in the
opposite direction satisfies both inverse identities after applying the functor. -/
theorem isIso_map_iff_exists_inverse {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.Full] {X Y : C} (f : X ⟶ Y) :
    IsIso (F.map f) ↔ ∃ g : Y ⟶ X,
      F.map (f ≫ g) = F.map (𝟙 X) ∧ F.map (g ≫ f) = F.map (𝟙 Y) := by
  simp only [map_comp, map_id]
  constructor
  · intro h
    exact ⟨F.preimage (CategoryTheory.inv (F.map f)), by simp, by simp⟩
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨F.map g, hfg, hgf⟩⟩

section PreimageIso

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.Full] [F.Faithful] {X Y Z : C}

/-- The preimage of an identity isomorphism under a full and faithful functor is the identity. -/
@[simp]
theorem preimageIso_refl : F.preimageIso (Iso.refl (F.obj X)) = Iso.refl X :=
  Iso.ext preimage_id

/-- Preimages of isomorphisms under a full and faithful functor are compatible with inverses. -/
@[simp]
theorem preimageIso_symm (e : F.obj X ≅ F.obj Y) :
    F.preimageIso e.symm = (F.preimageIso e).symm :=
  Iso.ext <| by simp

/-- Preimages of isomorphisms under a full and faithful functor are compatible with composition. -/
@[simp]
theorem preimageIso_trans (e : F.obj X ≅ F.obj Y) (e' : F.obj Y ≅ F.obj Z) :
    F.preimageIso (e ≪≫ e') = F.preimageIso e ≪≫ F.preimageIso e' :=
  Iso.ext <| by simp

end PreimageIso

end CategoryTheory.Functor

namespace CategoryTheory

/-- A square with horizontal sides `L₁.map f` and `L₂.map f'` commutes if and only if the square
obtained from it along natural isomorphisms `K₁ ≅ L₁` and `L₂ ≅ K₂` does. -/
lemma NatIso.comp_map_conj_iff {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {K₁ L₁ : C ⥤ D} {K₂ L₂ : C' ⥤ D} (α : K₁ ≅ L₁) (β : L₂ ≅ K₂) {E F : C} {E' F' : C'}
    (φ : L₁.obj E ⟶ L₂.obj E') (ψ : L₁.obj F ⟶ L₂.obj F') (f : E ⟶ F) (f' : E' ⟶ F') :
    (α.hom.app E ≫ φ ≫ β.hom.app E') ≫ K₂.map f' =
        K₁.map f ≫ (α.hom.app F ≫ ψ ≫ β.hom.app F') ↔
      φ ≫ L₂.map f' = L₁.map f ≫ ψ := by
  simp only [Category.assoc]
  rw [← β.hom.naturality f', α.hom.naturality_assoc f]
  simp only [← Category.assoc]
  rw [cancel_mono (β.hom.app F')]
  simp only [Category.assoc]
  rw [cancel_epi (α.hom.app E)]

/-- Transporting two components along natural isomorphisms preserves their naturality square. -/
lemma NatIso.naturality_conj_iff {C D : Type*} [Category C] [Category D]
    {K₁ K₂ L₁ L₂ : C ⥤ D} (α : K₁ ≅ L₁) (β : L₂ ≅ K₂) {E F : C}
    (φE : L₁.obj E ⟶ L₂.obj E) (φF : L₁.obj F ⟶ L₂.obj F) (f : E ⟶ F) :
    (α.hom.app E ≫ φE ≫ β.hom.app E) ≫ K₂.map f =
        K₁.map f ≫ (α.hom.app F ≫ φF ≫ β.hom.app F) ↔
      φE ≫ L₂.map f = L₁.map f ≫ φF :=
  comp_map_conj_iff α β φE φF f f

end CategoryTheory
