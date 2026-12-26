/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The homotopy given by an edge

An edge `e` of a simplicial set `S` from `s` to `t` gives a map `X ⊗ Δ[1] ⟶ Δ[1] ⟶ S` for each
simplicial set `X`, that is a homotopy between constant maps `X ⟶ S`.

* `SSet.Edge.ι₀_snd_yonedaEquiv_symm_edge`, `SSet.Edge.ι₁_snd_yonedaEquiv_symm_edge`: this homotopy
  starts at the constant map at `s` and ends at the constant map at `t`.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace SSet

/-- The homotopy `X ⊗ Δ[1] ⟶ Δ[1] ⟶ S` given by an edge `e` of `S` starts at the source of `e`. -/
@[reassoc]
lemma Edge.ι₀_snd_yonedaEquiv_symm_edge {X S : SSet.{u}} {s t : S _⦋0⦌} (e : Edge s t) :
    ι₀ ≫ snd X _ ≫ yonedaEquiv.symm e.edge = const s := by
  rw [ι₀_snd_assoc, const_comp, e.yonedaEquiv_symm_edge_app_zero]

/-- The homotopy `X ⊗ Δ[1] ⟶ Δ[1] ⟶ S` given by an edge `e` of `S` ends at the target of `e`. -/
@[reassoc]
lemma Edge.ι₁_snd_yonedaEquiv_symm_edge {X S : SSet.{u}} {s t : S _⦋0⦌} (e : Edge s t) :
    ι₁ ≫ snd X _ ≫ yonedaEquiv.symm e.edge = const t := by
  rw [ι₁_snd_assoc, const_comp, e.yonedaEquiv_symm_edge_app_one]

end SSet
