/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Involutions of a scheme over a base

Let `w : Z ⟶ X` be a morphism of schemes. This file defines involutions `σ` of `Z` over `X`, for
instance the nontrivial automorphism of a double cover, and the involution `id_S × σ` of a product
`S × Z`. The graph of `σ ∘ x`, for a point `x : S ⟶ Z`, is the image of the graph of `x` under
`id_S × σ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvolutionOver`: involutions of a scheme over a base;
* `TauCeti.AlgebraicGeometry.InvolutionOver.baseChange`: the involution `id_S × σ` of `S × Z`;
* `TauCeti.AlgebraicGeometry.InvolutionOver.overHom`: an involution as an endomorphism over any
  base of `X`, with `TauCeti.AlgebraicGeometry.InvolutionOver.graphSection_comp_overHom` for graphs.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- An involution of a scheme `Z` over `X`: an endomorphism `σ` of `Z` with `σ ∘ σ = id` that
commutes with the structure morphism `w : Z ⟶ X`. -/
@[ext]
structure InvolutionOver {Z X : Scheme.{u}} (w : Z ⟶ X) where
  /-- The underlying endomorphism. -/
  hom : Z ⟶ Z
  hom_comp_hom : hom ≫ hom = 𝟙 Z
  hom_comp : hom ≫ w = w

attribute [reassoc (attr := simp)] InvolutionOver.hom_comp_hom InvolutionOver.hom_comp

namespace InvolutionOver

noncomputable section

variable {B X Z : Scheme.{u}} {w : Z ⟶ X}

/-- An involution is an isomorphism. -/
instance (σ : InvolutionOver w) : IsIso σ.hom :=
  ⟨σ.hom, σ.hom_comp_hom, σ.hom_comp_hom⟩

/-- The involution `id_S × σ` of `S × Z` over `X`, for an involution `σ` of `Z` over `X` and schemes
`S` and `X` over a base. -/
@[expose]
def baseChange {S : Scheme.{u}} (σ : InvolutionOver w) (s : S ⟶ B) (f : X ⟶ B) :
    InvolutionOver (Limits.pullback.snd s (w ≫ f) ≫ w) where
  hom := Limits.pullback.mapSnd s (w ≫ f) (w ≫ f) σ.hom (σ.hom_comp_assoc f)
  hom_comp_hom := by ext <;> simp
  hom_comp := by simp

/-- The endomorphism underlying `baseChange` is `id_S × σ`. -/
@[simp]
theorem baseChange_hom {S : Scheme.{u}} (σ : InvolutionOver w) (s : S ⟶ B) (f : X ⟶ B) :
    (σ.baseChange s f).hom =
      Limits.pullback.mapSnd s (w ≫ f) (w ≫ f) σ.hom (σ.hom_comp_assoc f) :=
  (rfl)

/-- An involution `σ` of `Z` over `X`, as an endomorphism of `Z` over a base `B` of `X`. -/
def overHom (σ : InvolutionOver w) (f : X ⟶ B) : Over.mk (w ≫ f) ⟶ Over.mk (w ≫ f) :=
  Over.homMk σ.hom (σ.hom_comp_assoc f)

/-- The underlying morphism of `overHom` is the involution. -/
@[simp]
theorem overHom_left (σ : InvolutionOver w) (f : X ⟶ B) : (σ.overHom f).left = σ.hom := (rfl)

/-- As an endomorphism over the base, an involution composed with itself is the identity. -/
@[reassoc (attr := simp)]
theorem overHom_comp_overHom (σ : InvolutionOver w) (f : X ⟶ B) :
    σ.overHom f ≫ σ.overHom f = 𝟙 (Over.mk (w ≫ f)) := by
  ext
  simp

/-- The graph of the conjugate `σ ∘ x` of a point `x` is the image of the graph of `x` under
`id_S × σ`. -/
theorem graphSection_comp_overHom (σ : InvolutionOver w) (f : X ⟶ B) {S : Over B}
    (x : S ⟶ Over.mk (w ≫ f)) :
    graphSection (x ≫ σ.overHom f) = graphSection x ≫ (σ.baseChange S.hom f).hom := by
  simp only [← graphSection_comp_mapSnd, overHom_left, baseChange_hom]

end

end InvolutionOver

end TauCeti.AlgebraicGeometry
