/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Simplicial homotopies and homotopy categories

A simplicial homotopy `H` from `f` to `g`, for maps `f g : X ⟶ Y`, has a component at every vertex
`x` of `X`: the edge `f x ⟶ g x` of `Y` along which `H` moves `x` (`SSet.Homotopy.component`). In
the homotopy category of `Y` the components are natural in the edges of `X`. Homotopies also induce
homotopies of the maps of functor simplicial sets given by postcomposition and precomposition, with
components at constant functors described here.

## Main definitions and results

* `SSet.Homotopy.homMk_map_comp_homMk_component`,
  `SSet.Homotopy.mapHomotopyCategory_map_comp_homMk_component`: naturality of the components in the
  homotopy category, for edges and for arbitrary morphisms.
* `SSet.Homotopy.ihomMap K H`: the induced homotopy from `(ihom K).map f` to `(ihom K).map g`.
* `SSet.Homotopy.preApp H Z`: the induced homotopy from `(pre f).app Z` to `(pre g).app Z`.

## References

* J. Lurie, *Kerodon*, §1.5.1 (natural transformations of functors of `∞`-categories).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet.Homotopy

variable {X Y Z : SSet.{u}} {f g : X ⟶ Y}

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
      homMk (H.component x) ≫ (mapHomotopyCategory g).map θ :=
  (Truncated.HomotopyCategory.mkNatTrans (F := mapHomotopyCategory f) (G := mapHomotopyCategory g)
    (fun x ↦ homMk (H.component x))
    (fun _ _ e ↦ H.homMk_map_comp_homMk_component (Edge.ofTruncated e))).naturality θ

/-- The homotopy between the maps `(ihom K).map f` and `(ihom K).map g` of functor simplicial sets
induced by a homotopy from `f` to `g`. -/
noncomputable def ihomMap (K : SSet.{u}) (H : SSet.Homotopy f g) :
    SSet.Homotopy ((ihom K).map f) ((ihom K).map g) :=
  .mk' (H.precomp ((ihom.ev K).app X)).curry.h
    (by rw [(H.precomp ((ihom.ev K).app X)).curry.h₀, curry_natural_right, ← uncurry_id_eq_ev,
      curry_uncurry, Category.id_comp])
    (by rw [(H.precomp ((ihom.ev K).app X)).curry.h₁, curry_natural_right, ← uncurry_id_eq_ev,
      curry_uncurry, Category.id_comp])

/-- The map underlying `H.ihomMap K` evaluates at a point of `K` and then applies `H`. -/
@[simp]
lemma ihomMap_h (K : SSet.{u}) (H : SSet.Homotopy f g) :
    (H.ihomMap K).h = MonoidalClosed.curry ((α_ _ _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ H.h) := by
  rw [ihomMap, mk'_h, curry_h, precomp_h]

/-- The component of the homotopy `H.ihomMap K` at the constant functor at `x` is the constant edge
at the component of `H` at `x`. -/
lemma component_ihomMap_constMaps_edge (K : SSet.{u}) (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    ((H.ihomMap K).component ((constMaps K X).app _ x)).edge =
      ((H.component x).map (constMaps K Y)).edge := by
  have h : constMaps K X ▷ Δ[1] ≫ (H.ihomMap K).h = H.h ≫ constMaps K Y := by
    rw [ihomMap_h, constMaps_whiskerRight_curry]
  rw [← component_precomp_edge, ← component_postcomp_edge, component_edge, component_edge,
    precomp_h, postcomp_h, h]

/-- The homotopy between the precomposition maps `(pre f).app Z` and `(pre g).app Z` of functor
simplicial sets induced by a homotopy from `f` to `g`. -/
noncomputable def preApp (H : SSet.Homotopy f g) (Z : SSet.{u}) :
    SSet.Homotopy ((pre f).app Z) ((pre g).app Z) :=
  .mk' (preCylinder H.h Z)
    (by rw [ι₀_preCylinder, H.h₀]) (by rw [ι₁_preCylinder, H.h₁])

/-- The map underlying `H.preApp Z` precomposes with `H` (`SSet.preCylinder`). -/
@[simp]
lemma preApp_h (H : SSet.Homotopy f g) (Z : SSet.{u}) : (H.preApp Z).h = preCylinder H.h Z := by
  rw [preApp]
  exact mk'_h (preCylinder H.h Z) _ _

/-- The component of the homotopy `H.preApp Z` at the constant functor at `z` is degenerate. -/
lemma component_preApp_constMaps_edge (H : SSet.Homotopy f g) (z : Z _⦋0⦌) :
    ((H.preApp Z).component ((constMaps Y Z).app _ z)).edge =
      (Edge.id ((constMaps X Z).app _ z)).edge := by
  have h : constMaps Y Z ▷ Δ[1] ≫ (H.preApp Z).h = fst _ _ ≫ constMaps X Z :=
    constMaps_whiskerRight_preCylinder H.h Z
  rw [← component_precomp_edge, component_edge, precomp_h, h, NatTrans.comp_app_apply]
  exact (congrArg ((constMaps X Z).app _) (verticalEdge_fst z)).trans
    (σ_naturality_apply (constMaps X Z) 0 z)

end SSet.Homotopy
