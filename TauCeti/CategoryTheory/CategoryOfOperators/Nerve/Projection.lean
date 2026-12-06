/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.CategoryTheory.CategoryOfOperators.LM

/-!
# Projection edges of the Assoc and LM operator nerves

The functors from the associative and left-module categories of operators to finite pointed sets
send the designated projections `ρ i` to the designated projections. This file records the
corresponding equalities of edges of nerves.

## Main results

* `TauCeti.Assoc.edgeMk_ρ_map_toFinPointed`, `TauCeti.LM.edgeMk_ρ_map_toFinPointed`: the nerve of
  the projection to finite pointed sets preserves the edges of the designated projections.

## References

* J. Lurie, *Higher Algebra*, §§4.1.1 and 4.2.1.
-/

public section

universe u

open CategoryTheory SSet

namespace TauCeti

/-- The associative operator projection maps to the designated finite pointed projection. -/
@[simp]
lemma Assoc.edgeMk_ρ_map_toFinPointed (a : Assoc.{u}) (i : Fin a.len) :
    (nerve.edgeMk (Assoc.ρ i)).map (nerveMap Assoc.toFinPointed) =
      nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i) := by
  rw [nerve.edgeMk_map_nerveMap]
  have h : Assoc.toFinPointed.map (Assoc.ρ i) = FinPointed.ρ (n := FinPointed.mk a.len) i :=
    (Assoc.toFinPointed_map _).trans (Assoc.ρ_base i)
  exact Edge.ext ((Edge.ofEq_edge _ _ _).trans (congrArg (fun g ↦ (nerve.edgeMk g).edge) h))

/-- The left-module operator projection maps to the designated finite pointed projection. -/
@[simp]
lemma LM.edgeMk_ρ_map_toFinPointed (a : LM.{u}) (i : Fin a.len) :
    (nerve.edgeMk (LM.ρ i)).map (nerveMap LM.toFinPointed) =
      nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i) := by
  rw [nerve.edgeMk_map_nerveMap]
  have h : LM.toFinPointed.map (LM.ρ i) = FinPointed.ρ (n := FinPointed.mk a.len) i :=
    (LM.toFinPointed_map _).trans ((congrArg (·.base) (LM.ρ_toAssoc i)).trans (Assoc.ρ_base _))
  exact Edge.ext ((Edge.ofEq_edge _ _ _).trans (congrArg (fun g ↦ (nerve.edgeMk g).edge) h))

end TauCeti
