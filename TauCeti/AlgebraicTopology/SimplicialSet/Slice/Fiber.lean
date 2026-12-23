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
the image diagram with the image apex (`SSet.slice.pushforward`). This is functorial in the map and
commutes with restriction of the diagram.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet.slice

variable {K L C D E : SSet.{u}} {p : K ⟶ C}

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

/-- Applying the identity map to cones is the identity on cone spaces. -/
@[simp]
lemma pushforward_id (h : p ≫ 𝟙 C = p) (x : C _⦋0⦌) :
    pushforward (𝟙 C) h x = 𝟙 (fiber (π p) x : SSet) := by
  rw [← cancel_mono (fiber (π p) x).ι, Category.id_comp]
  -- The two apexes agree by the definition of the components of the identity.
  exact (pushforward_ι (𝟙 C) h x).trans (by rw [map_id, Category.comp_id])

/-- Applying two maps to cones in succession is applying their composite. -/
@[reassoc]
lemma pushforward_comp (g : C ⟶ D) {q : K ⟶ D} (h : p ≫ g = q) (k : D ⟶ E) {r : K ⟶ E}
    (h' : q ≫ k = r) (x : C _⦋0⦌) :
    pushforward g h x ≫ pushforward k h' (g.app _ x) =
      pushforward (g ≫ k) (by rw [← Category.assoc, h, h']) x := by
  rw [← cancel_mono (fiber (π r) (k.app _ (g.app _ x))).ι, Category.assoc,
    pushforward_ι, pushforward_ι_assoc, map_comp]
  simp only [Category.id_comp]
  -- The two apexes agree by the definition of the components of a composite.
  exact (pushforward_ι (g ≫ k) _ x).symm

/-- Applying a map to cones commutes with restriction of the diagram. -/
@[reassoc]
lemma fiber_map_comp_pushforward (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q) (g : C ⟶ D)
    {p' : K ⟶ D} (hp : p ≫ g = p') {q' : L ⟶ D} (hq : q ≫ g = q') (x : C _⦋0⦌) :
    fiber.map (map i (𝟙 C) (by rw [Category.comp_id, h]))
        (by rw [map_π, Category.comp_id]) x ≫ pushforward g hq x =
      pushforward g hp x ≫ fiber.map (map i (𝟙 D)
        (by rw [Category.comp_id, ← hp, ← Category.assoc, h, hq]))
        (by rw [map_π, Category.comp_id]) (g.app _ x) := by
  rw [← cancel_mono (fiber (π q') (g.app _ x)).ι]
  simp only [Category.assoc, pushforward_ι, fiber.map_ι, pushforward_ι_assoc,
    fiber.map_ι_assoc, map_comp, Category.id_comp, Category.comp_id]

end SSet.slice
