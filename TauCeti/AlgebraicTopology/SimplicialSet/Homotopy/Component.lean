/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Components of simplicial homotopies

A simplicial homotopy `H` from `f` to `g`, for maps `f g : X ⟶ Y`, has a component at every vertex
`x` of `X`: the edge `f x ⟶ g x` of `Y` along which `H` moves `x`.

This is separate from `TauCeti/AlgebraicTopology/SimplicialSet/Homotopy/Basic.lean` because
Mathlib's edge of a combinatorial homotopy is defined together with the fundamental groupoid, whose
import makes every category a reflexive quiver by a global instance.

## Main definitions and results

* `SSet.Homotopy.component H x`: the component of a homotopy at a vertex, defined as Mathlib's edge
  `SSet.Edge.ofSimplicialObjectHomotopy` of the combinatorial homotopy. Its `1`-simplex is the
  image of `{x} × Δ[1]` (`SSet.Homotopy.component_edge`).
* `SSet.Homotopy.component_precomp_edge`, `SSet.Homotopy.component_postcomp_edge`: the components
  of the composites of a homotopy with a map.

## References

* J. Lurie, *Kerodon*, §1.5.1 (natural transformations of functors of `∞`-categories).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.Homotopy

variable {W X Y Z : SSet.{u}} {f g : X ⟶ Y}

/-- The component at a vertex `x` of a homotopy from `f` to `g`: the edge of `Y` from `f x` to `g x`
which is the image of `{x} × Δ[1]` (`SSet.Homotopy.component_edge`). It is Mathlib's edge
`SSet.Edge.ofSimplicialObjectHomotopy` of the combinatorial homotopy
`H.toSimplicialObjectHomotopy`. -/
noncomputable def component (H : SSet.Homotopy f g) (x : X _⦋0⦌) : Edge (f.app _ x) (g.app _ x) :=
  Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x

/-- The component of `H` at `x` is Mathlib's edge of the combinatorial homotopy of `H`. -/
lemma component_eq (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    H.component x = Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x :=
  (rfl)

/-- The `1`-simplex underlying a component is the image of the vertical edge of the cylinder. -/
@[simp]
lemma component_edge (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    (H.component x).edge = H.h.app _ (verticalEdge x) := by
  rw [component_eq, Edge.ofSimplicialObjectHomotopy_edge, toSimplicialObjectHomotopy_h_apply]
  refine congrArg (H.h.app _) (Prod.ext ?_ ?_)
  · rw [verticalEdge_fst, SimplicialObject.σ_def]
  · rw [verticalEdge_snd]
    -- Both sides are the edge `0 ⟶ 1` of `Δ[1]`; compare them at its two vertices.
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

/-- The component at `x` of a homotopy restricted along `e : W ⟶ X` is its component at `e x`. -/
lemma component_precomp_edge (H : SSet.Homotopy f g) (e : W ⟶ X) (w : W _⦋0⦌) :
    ((H.precomp e).component w).edge = (H.component (e.app _ w)).edge := by
  rw [component_edge, component_edge, precomp_h, NatTrans.comp_app_apply,
    whiskerRight_app_verticalEdge]

/-- The components of a homotopy composed with `e : Y ⟶ Z` are the images of its components. -/
lemma component_postcomp_edge (H : SSet.Homotopy f g) (e : Y ⟶ Z) (x : X _⦋0⦌) :
    ((H.postcomp e).component x).edge = ((H.component x).map e).edge := by
  rw [component_edge, postcomp_h, NatTrans.comp_app_apply, Edge.map_edge, component_edge]

end SSet.Homotopy
