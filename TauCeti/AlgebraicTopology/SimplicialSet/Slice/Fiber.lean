/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Maps of fibres of simplicial slices

A map of simplicial sets sends cones over a diagram with specified apex to cones over
the image diagram with the image apex.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.slice

variable {K C D : SSet.{u}} {p : K ⟶ C}

/-- Applying a map of simplicial sets restricts to a map on the cone spaces with specified
apex. -/
noncomputable def pushforward (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q) (x : C _⦋0⦌) :
    (fiber (π p) x : SSet) ⟶ fiber (π q) (g.app _ x) :=
  fiber.lift ((fiber (π p) x).ι ≫ map (𝟙 K) g (by rw [Category.id_comp, h])) _ _
    (by rw [Category.assoc, map_π, fiber.ι_comp_assoc, const_comp])

@[reassoc (attr := simp)]
lemma pushforward_ι (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q) (x : C _⦋0⦌) :
    pushforward g h x ≫ (fiber (π q) (g.app _ x)).ι =
      (fiber (π p) x).ι ≫ map (𝟙 K) g (by rw [Category.id_comp, h]) :=
  fiber.lift_ι _ _ _ _

end SSet.slice
