/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.ConstMaps
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Homotopies between maps of functor simplicial sets

A simplicial homotopy from `f` to `g`, for maps `f g : X ⟶ Y`, induces homotopies between the maps
`Fun(K, X) ⟶ Fun(K, Y)` given by postcomposition and between the maps `Fun(Y, Z) ⟶ Fun(X, Z)` given
by precomposition. This file constructs them and computes their components at constant functors.

## Main definitions and results

* `SSet.Homotopy.ihomMap K H`: the induced homotopy from `(ihom K).map f` to `(ihom K).map g`. Its
  component at the constant functor at `x` is constant at the component of `H` at `x`
  (`SSet.Homotopy.component_ihomMap_constMaps_edge`).
* `SSet.Homotopy.preApp H Z`: the induced homotopy from `(pre f).app Z` to `(pre g).app Z`. Its
  components at constant functors are degenerate
  (`SSet.Homotopy.component_preApp_constMaps_edge`).

## References

* J. Lurie, *Kerodon*, §1.5.1 (natural transformations of functors of `∞`-categories).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet.Homotopy

variable {X Y Z : SSet.{u}} {f g : X ⟶ Y}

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
  rw [← component_precomp_edge, component_edge, precomp_h, h, NatTrans.comp_app_apply,
    Functor.Monoidal.fst_app_apply, verticalEdge_fst, σ_naturality_apply, Edge.id_edge]

end SSet.Homotopy
