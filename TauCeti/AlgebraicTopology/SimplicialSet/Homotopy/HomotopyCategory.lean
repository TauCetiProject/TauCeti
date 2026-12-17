/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Components of simplicial homotopies

A simplicial homotopy `H` from `f` to `g`, for maps `f g : X ⟶ Y`, has a component at every vertex
`x` of `X`: the edge `f x ⟶ g x` of `Y` along which `H` moves `x`. In the homotopy category of `Y`
the components are natural in the edges of `X`. Homotopies also induce homotopies of the maps of
functor simplicial sets given by postcomposition and precomposition, with components at constant
functors described here.

## Main definitions and results

* `SSet.Homotopy.component H x`: the component of a homotopy at a vertex. It is Mathlib's edge
  `SSet.Edge.ofSimplicialObjectHomotopy` of the combinatorial homotopy
  (`SSet.Homotopy.component_eq_ofSimplicialObjectHomotopy`).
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

variable {W X Y Z : SSet.{u}} {f g : X ⟶ Y}

/-- The component at a vertex `x` of a homotopy from `f` to `g`: the edge of `Y` from `f x` to `g x`
which is the image of `{x} × Δ[1]`. -/
noncomputable def component (H : SSet.Homotopy f g) (x : X _⦋0⦌) : Edge (f.app _ x) (g.app _ x) :=
  Edge.mk (H.h.app _ (verticalEdge x))
    (by rw [← δ_naturality_apply, δ_one_verticalEdge, ← NatTrans.comp_app_apply, H.h₀])
    (by rw [← δ_naturality_apply, δ_zero_verticalEdge, ← NatTrans.comp_app_apply, H.h₁])

/-- The `1`-simplex underlying a component is the image of the vertical edge of the cylinder. -/
@[simp]
lemma component_edge (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    (H.component x).edge = H.h.app _ (verticalEdge x) :=
  (rfl)

/-- The component at `x` of a homotopy restricted along `e : W ⟶ X` is its component at `e x`. -/
lemma component_precomp_edge (H : SSet.Homotopy f g) (e : W ⟶ X) (w : W _⦋0⦌) :
    ((H.precomp e).component w).edge = (H.component (e.app _ w)).edge := by
  rw [component_edge, component_edge, precomp_h, NatTrans.comp_app_apply,
    whiskerRight_app_verticalEdge]

/-- The components of a homotopy composed with `e : Y ⟶ Z` are the images of its components. -/
lemma component_postcomp_edge (H : SSet.Homotopy f g) (e : Y ⟶ Z) (x : X _⦋0⦌) :
    ((H.postcomp e).component x).edge = ((H.component x).map e).edge := by
  rw [component_edge, postcomp_h, NatTrans.comp_app_apply, Edge.map_edge, component_edge]

/-- At a vertex `x`, Mathlib's combinatorial homotopy `H.toSimplicialObjectHomotopy` is the value of
`H` at the edge of the cylinder over the degenerate edge at `x` and the edge `0 ⟶ 1` of `Δ[1]`. -/
private lemma toSimplicialObjectHomotopy_h_zero_apply (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    H.toSimplicialObjectHomotopy.h 0 x =
      H.h.app _ ((yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm (SimplexCategory.σ 0)),
        stdSimplex.objMk₁ 1) :=
  -- This unfolds Mathlib's definition, which has no lemma for its values: it evaluates `H` on the
  -- first nondegenerate edge `prodStdSimplex₁.nonDegenerateEquiv 0` of `Δ[0] ⊗ Δ[1]`.
  rfl

/-- The component of a homotopy `H` at `x` is the edge of `Y` that Mathlib attaches to the
combinatorial homotopy `H.toSimplicialObjectHomotopy` at `x`. -/
lemma component_eq_ofSimplicialObjectHomotopy (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    H.component x = Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x := by
  ext
  rw [component_edge, Edge.ofSimplicialObjectHomotopy_edge,
    toSimplicialObjectHomotopy_h_zero_apply]
  refine congrArg (H.h.app _) (Prod.ext ?_ ?_)
  · rw [verticalEdge_fst, yonedaEquiv_symm_zero]
    -- Both sides are images of `x` under operators `⦋1⦌ ⟶ ⦋0⦌`, which agree as `⦋0⦌` is terminal.
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map k.op x) (Subsingleton.elim _ _)
  · rw [verticalEdge_snd]
    -- Both sides are the edge `0 ⟶ 1` of `Δ[1]`; compare them at its two vertices.
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

open HomotopyCategory in
/-- **Naturality of the components of a homotopy.** For a homotopy `H` from `f` to `g` and an edge
`e : x ⟶ x'`, the square formed by `f e`, `g e` and the components of `H` at `x` and `x'` commutes
in the homotopy category. -/
theorem homMk_map_comp_homMk_component (H : SSet.Homotopy f g) {x x' : X _⦋0⦌} (e : Edge x x') :
    homMk (e.map f) ≫ homMk (H.component x') = homMk (H.component x) ≫ homMk (e.map g) := by
  rw [component_eq_ofSimplicialObjectHomotopy, component_eq_ofSimplicialObjectHomotopy,
    homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy _ e),
    homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' _ e)]

open HomotopyCategory in
/-- **Naturality of the components of a homotopy**, for arbitrary morphisms of the homotopy
category: a homotopy from `f` to `g` gives a natural transformation between the functors of homotopy
categories induced by `f` and `g`. -/
theorem mapHomotopyCategory_map_comp_homMk_component (H : SSet.Homotopy f g) {x x' : X _⦋0⦌}
    (θ : mk x ⟶ mk x') :
    (mapHomotopyCategory f).map θ ≫ homMk (H.component x') =
      homMk (H.component x) ≫ (mapHomotopyCategory g).map θ := by
  let c (a : X.HomotopyCategory) : (mapHomotopyCategory f).obj a ⟶ (mapHomotopyCategory g).obj a :=
    homMk (H.component (objEquiv a))
  exact hom_rec (motive := fun {a b} θ ↦
    (mapHomotopyCategory f).map θ ≫ c b = c a ≫ (mapHomotopyCategory g).map θ)
    (fun e ↦ H.homMk_map_comp_homMk_component e)
    (fun φ ψ hφ hψ ↦ by
      rw [Functor.map_comp, Category.assoc, hψ, reassoc_of% hφ, Functor.map_comp]) θ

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
    ((lift_const_preCylinder H.h Z _).trans (congrArg (fun k ↦ (pre k).app Z) H.h₀))
    ((lift_const_preCylinder H.h Z _).trans (congrArg (fun k ↦ (pre k).app Z) H.h₁))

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
