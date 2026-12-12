/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-!
# Factorization of scheme morphisms after flat base change

A morphism out of the source of an effective epimorphism of schemes descends uniquely
if it factors through the new base after a flat surjective base change. The base-changed
factorization gives the compatibility for effective descent because flat surjections
are epimorphisms.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A morphism factors uniquely through an effective epimorphism if its pullback along a
flat surjection factors through the new base. -/
theorem existsUnique_comp_eq_of_pullback_fst_comp_eq_snd_comp
    {S X Y S' : Scheme.{u}} (p : X ⟶ S) (e : S' ⟶ S) (f : X ⟶ Y)
    [EffectiveEpi p] [Flat e] [Surjective e] (c : S' ⟶ Y)
    (h : pullback.fst p e ≫ f = pullback.snd p e ≫ c) :
    ∃! d : S ⟶ Y, p ≫ d = f := by
  have he : ∀ {Z : Scheme.{u}} (a b : Z ⟶ X), a ≫ p = b ≫ p → a ≫ f = b ≫ f := by
    intro Z a b hab
    let s : Z ⟶ S := a ≫ p
    let k : pullback s e ⟶ Z := pullback.fst s e
    let t : pullback s e ⟶ S' := pullback.snd s e
    have ha : (k ≫ a) ≫ p = t ≫ e := by
      rw [Category.assoc]
      exact pullback.condition
    have hb : (k ≫ b) ≫ p = t ≫ e := by
      rw [Category.assoc, ← hab]
      exact pullback.condition
    have eq (g : Z ⟶ X) (hg : (k ≫ g) ≫ p = t ≫ e) : k ≫ g ≫ f = t ≫ c := by
      calc
        _ = pullback.lift (k ≫ g) t hg ≫ (pullback.fst p e ≫ f) := by simp
        _ = _ := by rw [h]; simp
    have : Epi k := Flat.epi_of_flat_of_surjective (pullback.fst s e)
    exact (cancel_epi k).mp ((eq a ha).trans (eq b hb).symm)
  exact ⟨EffectiveEpi.desc p f he, EffectiveEpi.fac p f he,
    fun d hd ↦ EffectiveEpi.uniq p f he d hd⟩

end AlgebraicGeometry.Scheme.Hom
