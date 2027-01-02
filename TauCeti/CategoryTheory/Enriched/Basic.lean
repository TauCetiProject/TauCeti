/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Enriched categories and enriched functors: transport and lifting

This file provides transport lemmas along object equalities for enriched identities, enriched
composition, and enriched functors, together with a general lifting construction for enriched
functors along an enriched functor that is an isomorphism on every hom object.

## Main definitions

* `CategoryTheory.EnrichedFunctor.lift`: lift an enriched functor `G : EnrichedFunctor V A D` along
  `F : EnrichedFunctor V C D` with isomorphisms on hom objects, given a prescribed object map
  `obj : A → C` compatible with `F.obj`.
* `CategoryTheory.EnrichedFunctor.liftOfMap`: the same lift with prescribed hom maps, which are then
  its hom maps by definition.

## Main results

* `CategoryTheory.eId_comp_eqToHom`, `CategoryTheory.tensorHom_eqToHom_comp_eComp`: compatibility of
  enriched identities and composition with `eqToHom` transports on hom objects.
* `CategoryTheory.eId_tensorHom_eId_comp_eComp`: the enriched composite of two identities is the
  identity.
* `CategoryTheory.EnrichedFunctor.map_comp_eqToHom`: compatibility of `F.map` with `eqToHom`
  transports on hom objects.
* `CategoryTheory.EnrichedFunctor.forget_map_homOf`: the forgetful functor maps an underlying
  enriched morphism by the enriched hom map.
* `CategoryTheory.EnrichedFunctor.lift_obj`, `CategoryTheory.EnrichedFunctor.lift_map`:
  object and hom-map computation rules for `lift`.
* `CategoryTheory.EnrichedFunctor.liftOfMap_comp`: postcomposing `liftOfMap` with `F` recovers `G`.
* `CategoryTheory.EnrichedFunctor.lift_comp`, `CategoryTheory.EnrichedFunctor.lift_unique`:
  postcomposing `lift` with `F` recovers `G`, and `lift` is the unique lift with the prescribed
  object map.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u₁ u₂ u₃

namespace CategoryTheory

section Transport

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] {C : Type u₁} [EnrichedCategory V C]

/-- Transporting an enriched identity along an equality of objects gives the enriched identity
at the target object. -/
@[reassoc]
lemma eId_comp_eqToHom {c c' : C} (h : c = c') :
    eId V c ≫ eqToHom (by rw [h]) = eId V c' := by
  subst h
  simp

/-- Enriched composition is compatible with transporting hom objects along equalities of
objects. -/
@[reassoc]
lemma tensorHom_eqToHom_comp_eComp {a a' b b' c c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    (eqToHom (by rw [ha, hb]) ⊗ₘ eqToHom (by rw [hb, hc])) ≫ eComp V a' b' c' =
      eComp V a b c ≫ eqToHom (by rw [ha, hc]) := by
  subst ha hb hc
  simp

end Transport

section Identity

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] {C : Type u₁} [EnrichedCategory V C]

/-- The enriched composite of the identity of `x` with itself is the identity of `x`, after
removing one of the two tensor units. -/
@[reassoc (attr := simp)]
lemma eId_tensorHom_eId_comp_eComp (x : C) :
    (eId V x ⊗ₘ eId V x) ≫ eComp V x x x = (λ_ (𝟙_ V)).hom ≫ eId V x := by
  rw [← cancel_epi (λ_ (𝟙_ V)).inv, Iso.inv_hom_id_assoc, leftUnitor_inv_comp_tensorHom_assoc,
    e_id_comp, Category.comp_id]

end Identity

namespace EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {A : Type u₁} {C : Type u₂} {D : Type u₃}
  [EnrichedCategory V A] [EnrichedCategory V C] [EnrichedCategory V D]

/-- An enriched functor commutes with transporting hom objects along equalities of objects. -/
@[reassoc]
lemma map_comp_eqToHom (F : EnrichedFunctor V C D) {a a' b b' : C}
    (ha : a = a') (hb : b = b') :
    F.map a b ≫ eqToHom (by rw [ha, hb]) = eqToHom (by rw [ha, hb]) ≫ F.map a' b' := by
  subst ha hb
  simp

/-- The forgetful functor maps an underlying enriched morphism by the enriched hom map. -/
theorem forget_map_homOf (F : EnrichedFunctor V C D) {X Y : C}
    (f : 𝟙_ V ⟶ X ⟶[V] Y) :
    F.forget.map (ForgetEnrichment.homOf V f) =
      ForgetEnrichment.homOf V (f ≫ F.map X Y) := by
  simp only [EnrichedFunctor.forget_map, ForgetEnrichment.to_of,
    ForgetEnrichment.homTo_homOf]

/-- Lift an enriched functor `G : EnrichedFunctor V A D` along `F : EnrichedFunctor V C D`
with monomorphic hom maps, a prescribed object map `obj : A → C` satisfying
`F.obj (obj a) = G.obj a`, and prescribed hom maps `g`: each `g i j` followed by `F.map` must be
`G.map i j`, transported along `hobj`. The hom maps of the lift are `g` by definition; `lift` is
the case where `g` is `G.map` followed by the inverse of `F.map`. -/
@[expose]
def liftOfMap (F : EnrichedFunctor V C D) [∀ a b : C, Mono (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a)
    (g : ∀ i j : A, (i ⟶[V] j) ⟶ (obj i ⟶[V] obj j))
    (hg : ∀ i j : A,
      g i j ≫ F.map (obj i) (obj j) = G.map i j ≫ eqToHom (by rw [hobj i, hobj j])) :
    EnrichedFunctor V A C where
  obj := obj
  map := g
  map_id i := by
    rw [← cancel_mono (F.map _ _)]
    simp only [Category.assoc, hg, F.map_id, G.map_id_assoc, eId_comp_eqToHom (hobj i).symm]
  map_comp i j k := by
    rw [← cancel_mono (F.map _ _)]
    simp only [Category.assoc, hg, F.map_comp, tensorHom_comp_tensorHom_assoc, G.map_comp_assoc]
    rw [← tensorHom_comp_tensorHom_assoc,
      tensorHom_eqToHom_comp_eComp (hobj i).symm (hobj j).symm (hobj k).symm]

/-- The enriched functor `liftOfMap` acts on objects by the prescribed object map. -/
@[simp]
lemma liftOfMap_obj (F : EnrichedFunctor V C D) [∀ a b : C, Mono (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a)
    (g : ∀ i j : A, (i ⟶[V] j) ⟶ (obj i ⟶[V] obj j))
    (hg : ∀ i j : A,
      g i j ≫ F.map (obj i) (obj j) = G.map i j ≫ eqToHom (by rw [hobj i, hobj j])) (a : A) :
    (liftOfMap F G obj hobj g hg).obj a = obj a :=
  rfl

/-- The enriched functor `liftOfMap` acts on hom objects by the prescribed hom maps. -/
@[simp]
lemma liftOfMap_map (F : EnrichedFunctor V C D) [∀ a b : C, Mono (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a)
    (g : ∀ i j : A, (i ⟶[V] j) ⟶ (obj i ⟶[V] obj j))
    (hg : ∀ i j : A,
      g i j ≫ F.map (obj i) (obj j) = G.map i j ≫ eqToHom (by rw [hobj i, hobj j])) (i j : A) :
    (liftOfMap F G obj hobj g hg).map i j = g i j :=
  rfl

/-- Postcomposing `liftOfMap F G obj hobj g hg` with `F` recovers `G`. -/
@[simp]
lemma liftOfMap_comp (F : EnrichedFunctor V C D) [∀ a b : C, Mono (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a)
    (g : ∀ i j : A, (i ⟶[V] j) ⟶ (obj i ⟶[V] obj j))
    (hg : ∀ i j : A,
      g i j ≫ F.map (obj i) (obj j) = G.map i j ≫ eqToHom (by rw [hobj i, hobj j])) :
    (liftOfMap F G obj hobj g hg).comp V F = G := by
  refine EnrichedFunctor.ext V hobj fun i j ↦ ?_
  rw [EnrichedFunctor.comp_map, liftOfMap_map]
  exact (comp_eqToHom_iff _ _ _).mpr (hg i j)

/-- Lift an enriched functor `G : EnrichedFunctor V A D` along `F : EnrichedFunctor V C D`
inducing isomorphisms on all hom objects, with a prescribed object map `obj : A → C` satisfying
`F.obj (obj a) = G.obj a`: the hom maps are `G.map` followed by the inverse of `F.map`. -/
noncomputable def lift (F : EnrichedFunctor V C D) [∀ a b : C, IsIso (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a) :
    EnrichedFunctor V A C :=
  liftOfMap F G obj hobj
    (fun i j ↦ G.map i j ≫ eqToHom (by rw [hobj i, hobj j]) ≫ inv (F.map (obj i) (obj j)))
    fun i j ↦ by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The lifted enriched functor acts on objects by the prescribed object map. -/
@[simp]
lemma lift_obj (F : EnrichedFunctor V C D) [∀ a b : C, IsIso (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a)
    (a : A) :
    (lift F G obj hobj).obj a = obj a :=
  (rfl)

/-- The lifted enriched functor acts on hom objects by composing `G.map`, equality transport along
`hobj`, and the inverse of `F.map`, up to the object identification `lift_obj`. -/
@[simp, reassoc]
lemma lift_map (F : EnrichedFunctor V C D) [∀ a b : C, IsIso (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a)
    (i j : A) :
    (lift F G obj hobj).map i j =
      G.map i j ≫ eqToHom (by rw [hobj i, hobj j]) ≫ inv (F.map (obj i) (obj j)) ≫
        eqToHom (by rw [lift_obj, lift_obj]) := by
  simp [lift, liftOfMap]

/-- Postcomposing `lift F G obj hobj` with `F` recovers `G`. -/
@[simp]
lemma lift_comp (F : EnrichedFunctor V C D) [∀ a b : C, IsIso (F.map a b)]
    (G : EnrichedFunctor V A D) (obj : A → C) (hobj : ∀ a : A, F.obj (obj a) = G.obj a) :
    (lift F G obj hobj).comp V F = G :=
  liftOfMap_comp F G obj hobj _ _

/-- Uniqueness of the lift of `G` along `F` for a prescribed object map `obj`. -/
lemma lift_unique {F : EnrichedFunctor V C D} [∀ a b : C, IsIso (F.map a b)]
    {G : EnrichedFunctor V A D} {obj : A → C} {hobj : ∀ a : A, F.obj (obj a) = G.obj a}
    (H : EnrichedFunctor V A C) (hH_obj : ∀ a : A, H.obj a = obj a)
    (hH_comp : H.comp V F = G) :
    H = lift F G obj hobj := by
  subst hH_comp
  refine EnrichedFunctor.ext V hH_obj fun i j ↦ ?_
  rw [← cancel_mono (F.map ((lift F (H.comp V F) obj hobj).obj i)
      ((lift F (H.comp V F) obj hobj).obj j)),
    lift_map, EnrichedFunctor.comp_map]
  -- `EnrichedFunctor.comp` and `lift` are semireducible, so `(H.comp V F).obj` and
  -- `(lift F _ obj hobj).obj` in the `eqToHom` endpoints do not unify with `F.obj (H.obj _)` and
  -- `obj _` at `reducible` transparency.
  change (H.map i j ≫ eqToHom (by rw [hH_obj i, hH_obj j, lift_obj, lift_obj])) ≫
      F.map ((lift F (H.comp V F) obj hobj).obj i) ((lift F (H.comp V F) obj hobj).obj j) =
    ((H.map i j ≫ F.map (H.obj i) (H.obj j)) ≫
      eqToHom (by simp only [EnrichedFunctor.comp_obj, hobj]) ≫
      inv (F.map (obj i) (obj j)) ≫ eqToHom (by rw [lift_obj, lift_obj])) ≫
      F.map ((lift F (H.comp V F) obj hobj).obj i) ((lift F (H.comp V F) obj hobj).obj j)
  simp only [Category.assoc,
    ← F.map_comp_eqToHom (lift_obj F (H.comp V F) obj hobj i).symm
      (lift_obj F (H.comp V F) obj hobj j).symm,
    IsIso.inv_hom_id_assoc,
    ← F.map_comp_eqToHom ((hH_obj i).trans (lift_obj F (H.comp V F) obj hobj i).symm)
      ((hH_obj j).trans (lift_obj F (H.comp V F) obj hobj j).symm),
    eqToHom_trans]

end EnrichedFunctor

end CategoryTheory
