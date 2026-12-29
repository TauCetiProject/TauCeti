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
* `TauCeti.Assoc.edge_eq_edgeMk_ρ_of_map_edge`, `TauCeti.LM.edge_eq_edgeMk_ρ_of_map_edge`: an edge
  over a designated projection is itself the designated projection edge.

## References

* J. Lurie, *Higher Algebra*, §§4.1.1 and 4.2.1.
-/

public section

universe u

open CategoryTheory Simplicial SSet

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

/-- An edge of `N(Assoc^⊗)` starting at `⟨n⟩` and lying over the inert projection `ρ i` is the edge
of `Assoc.ρ i`. -/
lemma Assoc.edge_eq_edgeMk_ρ_of_map_edge {a : Assoc.{u}} {x : (nerve Assoc.{u}) _⦋0⦌}
    (i : Fin a.len)
    (e : SSet.Edge (nerveEquiv.symm a) x)
    (he : (e.map (nerveMap toFinPointed.{u})).edge =
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i)).edge) :
    e.edge = (nerve.edgeMk (Assoc.ρ i)).edge := by
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  have h := ComposableArrows.mk₁_eq_mk₁_iff.1 ((nerveMap_app_mk₁ toFinPointed φ).symm.trans he)
  obtain rfl : b = mk 1 := Assoc.ext (congrArg (fun f ↦ f.right.len) h)
  have hφ : φ.base = FinPointed.ρ i := (Arrow.mk_inj _ _).1 h
  obtain rfl : φ = ρ i := Assoc.Hom.ext_of_isInert (hφ.trans (Assoc.ρ_base i).symm)
    (by rw [hφ]; exact FinPointed.isInert_ρ (n := FinPointed.mk a.len) i)
  rfl

/-- The left-module operator projection maps to the designated finite pointed projection. -/
@[simp]
lemma LM.edgeMk_ρ_map_toFinPointed (a : LM.{u}) (i : Fin a.len) :
    (nerve.edgeMk (LM.ρ i)).map (nerveMap LM.toFinPointed) =
      nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i) := by
  rw [nerve.edgeMk_map_nerveMap]
  have h : LM.toFinPointed.map (LM.ρ i) = FinPointed.ρ (n := FinPointed.mk a.len) i :=
    (LM.toFinPointed_map _).trans ((congrArg (·.base) (LM.ρ_toAssoc i)).trans (Assoc.ρ_base _))
  exact Edge.ext ((Edge.ofEq_edge _ _ _).trans (congrArg (fun g ↦ (nerve.edgeMk g).edge) h))

/-- An edge of `N(LM^⊗)` starting at a word `a` and lying over the inert projection `ρ i` is the
edge of `LM.ρ i`: in particular its target is the word of length one of the color of `i`. -/
lemma LM.edge_eq_edgeMk_ρ_of_map_edge {a : LM.{u}} {x : (nerve LM.{u}) _⦋0⦌} (i : Fin a.len)
    (e : SSet.Edge (nerveEquiv.symm a) x)
    (he : (e.map (nerveMap toFinPointed.{u})).edge =
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i)).edge) :
    e.edge = (nerve.edgeMk (LM.ρ i)).edge := by
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  have h := ComposableArrows.mk₁_eq_mk₁_iff.1 ((nerveMap_app_mk₁ toFinPointed φ).symm.trans he)
  obtain ⟨c, rfl⟩ := len_eq_one_iff.1 (congrArg (fun f ↦ f.right.len) h)
  have hφ : φ.toAssoc.base = FinPointed.ρ i := (Arrow.mk_inj _ _).1 h
  have hφ' : φ.toAssoc = Assoc.ρ (Y := a.toAssocObj) i :=
    Assoc.Hom.ext_of_isInert (hφ.trans (Assoc.ρ_base (Y := a.toAssocObj) i).symm)
      (by rw [hφ]; exact FinPointed.isInert_ρ (n := FinPointed.mk a.len) i)
  -- The color of the target is the color of `i`, the only letter of the word of `φ`.
  obtain rfl : c = a.color i :=
    φ.color_eq_of_word_eq_singleton (j := 0) (by rw [hφ', Assoc.ρ_word])
  obtain rfl : φ = ρ i := hom_ext (hφ'.trans (ρ_toAssoc i).symm)
  rfl

end TauCeti
