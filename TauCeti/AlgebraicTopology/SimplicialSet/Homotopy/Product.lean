/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Homotopies of maps into a product

A simplicial homotopy between maps into a product of simplicial sets is a family of homotopies
between their components, since a map out of the cylinder into the product is a family of maps out
of the cylinder.

## Main definitions

* `SSet.Homotopy.piLift`: homotopies between the components of two maps into a product assemble to
  a homotopy between the maps.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet.Homotopy

variable {X : SSet.{u}}

/-- Let `f g : X ⟶ ∏ᶜ B` be maps into a product with components `f' i` and `g' i`. Homotopies from
`f' i` to `g' i` assemble to a homotopy from `f` to `g`. -/
noncomputable def piLift {ι : Type*} {B : ι → SSet.{u}} [HasProduct B] {f g : X ⟶ ∏ᶜ B}
    {f' g' : ∀ i, X ⟶ B i} (H : ∀ i, SSet.Homotopy (f' i) (g' i))
    (hf : ∀ i, f ≫ Pi.π B i = f' i) (hg : ∀ i, g ≫ Pi.π B i = g' i) : SSet.Homotopy f g :=
  mk' (Pi.lift fun i ↦ (H i).h)
    (Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Pi.lift_comp_π, (H i).h₀, hf])
    (Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, Pi.lift_comp_π, (H i).h₁, hg])

/-- The map on the cylinder underlying `SSet.Homotopy.piLift H` has components `(H i).h`. -/
@[simp]
lemma piLift_h {ι : Type*} {B : ι → SSet.{u}} [HasProduct B] {f g : X ⟶ ∏ᶜ B}
    {f' g' : ∀ i, X ⟶ B i} (H : ∀ i, SSet.Homotopy (f' i) (g' i))
    (hf : ∀ i, f ≫ Pi.π B i = f' i) (hg : ∀ i, g ≫ Pi.π B i = g' i) :
    (piLift H hf hg).h = Pi.lift fun i ↦ (H i).h :=
  (rfl)

end SSet.Homotopy
