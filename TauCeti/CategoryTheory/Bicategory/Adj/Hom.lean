/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj

/-!
# Units and counits under conjugate pairs

A 2-cell in Mathlib's bicategory of specified adjunctions is a pair of conjugate maps.
The two conjugacy equations say that this pair intertwines the specified units and counits.
These equations allow comparisons of composite adjunctions to act on their full data.

The bicategory of adjunctions and its conjugate pairs are due to Joël Riou in Mathlib.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adj.Hom₂

variable {B : Type u} [Bicategory.{w, v} B] {a b : Adj B}
  {F G : a ⟶ b}

/-- A conjugate pair intertwines the specified units. -/
@[reassoc]
theorem unit (φ : Hom₂ F G) :
    F.adj.unit ≫ φ.τl ▷ F.r = G.adj.unit ≫ G.l ◁ φ.τr := by
  have h : G.adj.homEquiv₁ (F.adj.unit ≫ φ.τl ▷ F.r) =
      (ρ_ G.r).hom ≫ φ.τr := by
    rw [← φ.conjugateEquiv_τl, conjugateEquiv_apply', Adjunction.homEquiv₁_apply]
    bicategory
  have h' := congrArg G.adj.homEquiv₁.symm h
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv₁_symm_apply] at h'
  calc
    _ = _ := h'
    _ = _ := by bicategory

/-- A conjugate pair intertwines the specified counits. -/
@[reassoc]
theorem counit (φ : Hom₂ F G) :
    φ.τr ▷ F.l ≫ F.adj.counit = G.r ◁ φ.τl ≫ G.adj.counit := by
  have h : F.adj.homEquiv₂ (G.r ◁ φ.τl ≫ G.adj.counit) =
      φ.τr ≫ (λ_ F.r).inv := by
    rw [← φ.conjugateEquiv_τl, conjugateEquiv_apply', Adjunction.homEquiv₂_apply]
    bicategory
  have h' := congrArg F.adj.homEquiv₂.symm h
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv₂_symm_apply] at h'
  calc
    _ = _ := by bicategory
    _ = _ := h'.symm

end CategoryTheory.Bicategory.Adj.Hom₂
