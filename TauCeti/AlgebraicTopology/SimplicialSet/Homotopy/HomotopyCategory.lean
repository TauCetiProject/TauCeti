/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Simplicial homotopies and homotopy categories

A simplicial homotopy `H` from `f` to `g`, for maps `f g : X ⟶ Y`, has a component at every vertex
`x` of `X`: the edge `f x ⟶ g x` of `Y` along which `H` moves `x` (`SSet.Homotopy.component`). In
the homotopy category of `Y` the components are natural in the edges of `X`.

## Main results

* `SSet.Homotopy.homMk_map_comp_homMk_component`,
  `SSet.Homotopy.mapHomotopyCategory_map_comp_homMk_component`: naturality of the components in the
  homotopy category, for edges and for arbitrary morphisms.

## References

* J. Lurie, *Kerodon*, §1.5.1 (natural transformations of functors of `∞`-categories).
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.Homotopy

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

open HomotopyCategory in
/-- **Naturality of the components of a homotopy.** For a homotopy `H` from `f` to `g` and an edge
`e : x ⟶ x'`, the square formed by `f e`, `g e` and the components of `H` at `x` and `x'` commutes
in the homotopy category. -/
theorem homMk_map_comp_homMk_component (H : SSet.Homotopy f g) {x x' : X _⦋0⦌} (e : Edge x x') :
    homMk (e.map f) ≫ homMk (H.component x') = homMk (H.component x) ≫ homMk (e.map g) := by
  rw [component_eq, component_eq]
  exact (homMk_comp_homMk (.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy e)).trans
    (homMk_comp_homMk (.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy e)).symm

open HomotopyCategory in
/-- **Naturality of the components of a homotopy**, for arbitrary morphisms of the homotopy
category: a homotopy from `f` to `g` gives a natural transformation between the functors of homotopy
categories induced by `f` and `g`. -/
theorem mapHomotopyCategory_map_comp_homMk_component (H : SSet.Homotopy f g) {x x' : X _⦋0⦌}
    (θ : mk x ⟶ mk x') :
    (mapHomotopyCategory f).map θ ≫ homMk (H.component x') =
      homMk (H.component x) ≫ (mapHomotopyCategory g).map θ := by
  have key := (Truncated.HomotopyCategory.mkNatTrans (F := mapHomotopyCategory f)
    (G := mapHomotopyCategory g) (fun x ↦ homMk (H.component x)) (fun _ _ e ↦ by
      -- The homotopy category of a simplicial set is by definition that of its `2`-truncation, so
      -- the class of an edge `e` of the truncation is that of the edge `Edge.ofTruncated e`.
      change (mapHomotopyCategory f).map (homMk (Edge.ofTruncated e)) ≫ _ =
        _ ≫ (mapHomotopyCategory g).map (homMk (Edge.ofTruncated e))
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact H.homMk_map_comp_homMk_component _)).naturality θ
  -- Likewise `mk x` is by definition the object of the truncation at `x`, where the transformation
  -- is evaluated by `mkNatTrans_app_mk`.
  exact key

end SSet.Homotopy
