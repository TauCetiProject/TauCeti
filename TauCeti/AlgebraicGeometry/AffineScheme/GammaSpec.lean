/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Morphisms to `Spec R` from ring maps into global sections

Under the Γ–Spec adjunction, a ring map `φ : R ⟶ Γ(Y, ⊤)` corresponds to the morphism
`Y.toSpecΓ ≫ Spec.map φ : Y ⟶ Spec R`. This file records that this morphism is natural in `Y`.

## Main results

* `AlgebraicGeometry.Scheme.toSpecΓ_SpecMap_comp_appTop`: along `g : Y' ⟶ Y`, the morphism of
  `φ ≫ g.appTop` is `g` followed by the morphism of `φ`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The morphism `Y ⟶ Spec R` of a ring map `φ : R ⟶ Γ(Y, ⊤)` is natural in `Y`: along
`g : Y' ⟶ Y`, the morphism of `φ ≫ g.appTop` is `g` followed by the morphism of `φ`. -/
theorem toSpecΓ_SpecMap_comp_appTop {R : CommRingCat.{u}} {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (φ : R ⟶ Γ(Y, ⊤)) : Y'.toSpecΓ ≫ Spec.map (φ ≫ g.appTop) = g ≫ Y.toSpecΓ ≫ Spec.map φ := by
  rw [Spec.map_comp, toSpecΓ_naturality_assoc]

end AlgebraicGeometry.Scheme
