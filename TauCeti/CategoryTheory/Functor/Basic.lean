/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Combinatorics.Quiver.Cast

/-!
# Basic lemmas for functors

This module provides `CategoryTheory.Functor.comp_square` for horizontally composing strictly
commuting squares of functors, `CategoryTheory.Functor.cast_map_eq_of_eq` for comparing equal
functors on morphisms after casting endpoints, and `Prefunctor.map_id_of_cast_rightInverse` and
`Prefunctor.map_comp_of_cast_rightInverse` for inferring identity and composition preservation
of a right-inverse prefunctor up to `Quiver.Hom.cast`.
-/

public section

namespace CategoryTheory.Functor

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

/-- Equal functors map a morphism equally after casting along the induced endpoint equalities. -/
theorem cast_map_eq_of_eq {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F G : C ⥤ D} (h : F = G) {a b : C} (f : a ⟶ b) :
    (F.map f).cast (congrArg (fun K ↦ K.obj a) h) (congrArg (fun K ↦ K.obj b) h) = G.map f := by
  subst h
  rfl

end CategoryTheory.Functor

namespace Prefunctor

open CategoryTheory

section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [CategoryStruct.{v₁} C] {D : Type u₂} [CategoryStruct.{v₂} D]

/-- A prefunctor `G` that is a right inverse up to `Quiver.Hom.cast` to an identity-preserving
prefunctor `F` injective on `G.obj a ⟶ G.obj a` preserves the identity at `a`. -/
theorem map_id_of_cast_rightInverse (G : D ⥤q C) (F : C ⥤q D) {a : D}
    (hF_inj : Function.Injective
      (F.map : (G.obj a ⟶ G.obj a) → (F.obj (G.obj a) ⟶ F.obj (G.obj a))))
    (hF_id : F.map (𝟙 (G.obj a)) = 𝟙 (F.obj (G.obj a)))
    (ha : F.obj (G.obj a) = a)
    (hmap : (F.map (G.map (𝟙 a))).cast ha ha = 𝟙 a) :
    G.map (𝟙 a) = 𝟙 (G.obj a) := by
  apply hF_inj
  rw [hF_id]
  apply eq_of_heq
  exact ((Quiver.Hom.cast_eq_iff_heq ha ha _ _).1 hmap).trans
    (congr_arg_heq (fun x : D ↦ (𝟙 x : x ⟶ x)) ha).symm

/-- A prefunctor `G` that is a right inverse up to `Quiver.Hom.cast` to a composition-preserving
prefunctor `F` injective on `G.obj a ⟶ G.obj c` preserves the composite `f ≫ g`. -/
theorem map_comp_of_cast_rightInverse (G : D ⥤q C) (F : C ⥤q D) {a b c : D}
    (f : a ⟶ b) (g : b ⟶ c)
    (hF_inj : Function.Injective
      (F.map : (G.obj a ⟶ G.obj c) → (F.obj (G.obj a) ⟶ F.obj (G.obj c))))
    (hF_comp : F.map (G.map f ≫ G.map g) = F.map (G.map f) ≫ F.map (G.map g))
    (ha : F.obj (G.obj a) = a) (hb : F.obj (G.obj b) = b) (hc : F.obj (G.obj c) = c)
    (hf : (F.map (G.map f)).cast ha hb = f)
    (hg : (F.map (G.map g)).cast hb hc = g)
    (hfg : (F.map (G.map (f ≫ g))).cast ha hc = f ≫ g) :
    G.map (f ≫ g) = G.map f ≫ G.map g := by
  apply hF_inj
  rw [hF_comp]
  have hcast : ∀ {a' b' c' : D} (ha' : a' = a) (hb' : b' = b) (hc' : c' = c)
      {f' : a' ⟶ b'} {g' : b' ⟶ c'},
      f'.cast ha' hb' = f → g'.cast hb' hc' = g → (f' ≫ g').cast ha' hc' = f ≫ g := by
    rintro _ _ _ rfl rfl rfl _ _ rfl rfl
    rfl
  have h' := hfg.trans (hcast ha hb hc hf hg).symm
  exact eq_of_heq (((Quiver.Hom.cast_eq_iff_heq ha hc _ _).1 h').trans
    (Quiver.Hom.cast_heq ha hc _))

end

end Prefunctor
