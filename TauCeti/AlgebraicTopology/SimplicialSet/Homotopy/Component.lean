/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Edge

/-!
# The component edges of a simplicial homotopy

A simplicial homotopy from `f` to `g` traces at each vertex `x` of its source an edge from `f x` to
`g x`. When the target is a quasicategory and the homotopy is viewed as a natural transformation of
functors, this edge is its component at `x`.

## Main declarations

* `SSet.Homotopy.component`: the edge traced by a homotopy at a vertex, with underlying `1`-simplex
  given by `SSet.Homotopy.component_edge`.
* `SSet.Homotopy.component_precomp`, `SSet.Homotopy.component_postcomp`: components are compatible
  with composition of a homotopy with a map.
* `SSet.Homotopy.component_eq_id`: the components of a constant homotopy are degenerate edges.
* `SSet.Homotopy.component_op`: reversing a homotopy reverses its components.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.Homotopy

variable {A B E : SSet.{u}} {f g : A ⟶ B}

/-- The edge traced by a homotopy from `f` to `g` at a vertex `x` of its source, from `f x` to
`g x`: the component at `x` of the homotopy, viewed as a natural transformation. -/
noncomputable def component (H : Homotopy f g) (x : A _⦋0⦌) :
    Edge (f.app _ x) (g.app _ x) :=
  Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x

/-- The component is the edge of the associated combinatorial homotopy. -/
lemma component_def (H : Homotopy f g) (x : A _⦋0⦌) :
    H.component x = Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x := by rfl

@[simp]
lemma component_edge (H : Homotopy f g) (x : A _⦋0⦌) :
    (H.component x).edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) := by
  rw [component_def, ofSimplicialObjectHomotopy_edge_eq, ← yonedaEquiv_lift_const_id,
    yonedaEquiv_comp]

/-- The components of a constant homotopy are degenerate edges. -/
lemma component_eq_id (H : Homotopy f f) (hH : H.h = fst A Δ[1] ≫ f) (x : A _⦋0⦌) :
    H.component x = Edge.id (f.app _ x) := by
  ext
  rw [component_edge, hH, lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]

/-- The homotopy given by a degenerate edge of the internal hom has degenerate components. -/
@[simp]
lemma component_ihomEdgeEquiv_id (f : A ⟶ B) (x : A _⦋0⦌) :
    (ihomEdgeEquiv f f (Edge.id _)).component x = Edge.id (f.app _ x) :=
  component_eq_id _ (ihomEdgeEquiv_id_h f) x

@[simp]
lemma component_postcomp (H : Homotopy f g) (k : B ⟶ E) (x : A _⦋0⦌) :
    (H.postcomp k).component x = (H.component x).map k := by
  ext
  rw [component_edge, Edge.map_edge, component_edge, postcomp_h,
    ← yonedaEquiv_comp, Category.assoc]

@[simp]
lemma component_precomp (H : Homotopy f g) (k : E ⟶ A) (x : E _⦋0⦌) :
    (H.precomp k).component x = H.component (k.app _ x) := by
  ext
  rw [component_edge, component_edge, precomp_h,
    lift_whiskerRight_assoc, const_comp]

/-- Reversing the homotopy reverses each of its component edges. -/
@[simp]
lemma component_op (H : Homotopy f g) (x : A.op _⦋0⦌) :
    H.op.component x = (H.component (A.opObjEquiv x)).op := by
  -- The vertical edge of the opposite cylinder is the reversal of the vertical edge.
  have h : lift (const x) (𝟙 Δ[1]) ≫ H.op.h = (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (lift (const (A.opObjEquiv x)) (𝟙 Δ[1]) ≫ H.h) := by
    have h := lift_const_id_comp_opIso_inv_assoc (A.opObjEquiv x) (opFunctor.map H.h)
    rw [Equiv.symm_apply_apply] at h
    rw [op_h, opFunctor.map_comp]
    -- The composite passes through `(A ⊗ Δ[1]).op`, which is by definition `A.op ⊗ Δ[1].op`, so
    -- `h` is applied up to this identification instead of by rewriting.
    exact h
  ext
  rw [component_edge, h, stdSimplex.yonedaEquiv_opIso_inv_comp_opFunctor_map,
    ← component_edge]
  -- The endpoints of the reversed edge agree by the pointwise definition of opposite.
  exact (Edge.op_edge _).symm

end SSet.Homotopy
