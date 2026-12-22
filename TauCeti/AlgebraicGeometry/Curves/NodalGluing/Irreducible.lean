/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Leaf

/-!
# Stable maps whose marks have distinct images on a tree of components

Let `u` be a map out of the normalization of a marked nodal curve whose Serre graph
(`TauCeti.NodalGluing.serreGraph`) is a finite tree, as for a curve of genus zero with rational
components. Suppose that `u` is constant on every component other than `i₀`, that every such
component carries at least three special points, the stability condition of a contracted component
of a stable map, and that `u` takes pairwise distinct values at the marks. This file proves that the
curve is then smooth and irreducible: `i₀` is its only component
(`NodalGluing.eq_of_isTree_of_injective_comp_point`) and it has no node
(`NodalGluing.isEmpty_of_isTree_of_injective_comp_point`).

Indeed, `u` takes a single value on a contracted component, so such a component carries at most one
mark, and its at least three special points include at least two flag points: it has degree at least
two in the Serre graph (`NodalGluing.Marking.two_le_degree_of_forall_apply_eq`). A finite tree in
which every vertex other than `i₀` has degree at least two has no vertex other than `i₀`
(`TauCeti.SerreGraph.IsTree.eq_of_two_le_degree`), since a vertex farthest from `i₀` is a leaf,
and a tree with one vertex has no dart.

This is the situation of a genus-zero stable map in a class indecomposable into classes of
nonconstant spheres, such as the line class of complex projective space, whose marks are constrained
to pairwise disjoint cycles: no stable map with a contracted component satisfies the constraints, so
the constrained stable maps are maps from the Riemann sphere.

## Main results

* `NodalGluing.Marking.two_le_degree_of_forall_apply_eq`: a stable component on which `u` is
  constant has degree at least two in the Serre graph when the marks have distinct images.
* `NodalGluing.eq_of_isTree_of_injective_comp_point`,
  `NodalGluing.isEmpty_of_isTree_of_injective_comp_point`: under the hypotheses above, the curve
  has the single component `i₀` and no node.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §1 and §10, for
  stable maps, their contracted components and the stable maps of degree one to projective space.
-/

public section

namespace TauCeti

namespace NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}
  {m : Marking d L} {Y : Type*} {u : (Σ i, X i) → Y} {i₀ : ι}

/-- **Contracted components with marks of distinct images.** If `u` takes pairwise distinct values
at the marks and is constant on the component `i`, then `i` carries at most one mark, so if it has
at least three special points, it has degree at least two in the Serre graph. -/
theorem Marking.two_le_degree_of_forall_apply_eq (hm : Function.Injective (u ∘ m.point)) {i : ι}
    (hconst : ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩) (hstab : 2 < (m.specialPoints i).encard) :
    2 ≤ (serreGraph d).degree i := by
  -- Two marks on the component `i` have the same image, so they are the same mark.
  have hmarks : {l | (m.point l).1 = i}.encard ≤ 1 := by
    refine Set.encard_le_one_iff.2 fun l l' hl hl' ↦ hm ?_
    have key : ∀ σ τ : Σ i, X i, σ.1 = i → τ.1 = i → u σ = u τ := by
      rintro ⟨_, x⟩ ⟨_, y⟩ rfl rfl
      exact hconst x y
    exact key _ _ hl hl'
  have h3 : 2 + 1 ≤ (serreGraph d).degree i + 1 :=
    (Order.add_one_le_of_lt hstab).trans ((m.encard_specialPoints_le_degree_add i).trans
      (add_le_add_right hmarks _))
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h3

variable [Finite ι]

/-- **A tree of components with marks of distinct images is irreducible.** Let a marked nodal curve
have finitely many components and a tree as Serre graph, and let `u` be a map out of its
normalization taking pairwise distinct values at the marks and constant on every component other
than `i₀`, each of which carries at least three special points. Then `i₀` is the only component. -/
theorem eq_of_isTree_of_injective_comp_point (hT : (serreGraph d).IsTree)
    (hm : Function.Injective (u ∘ m.point))
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) (i : ι) : i = i₀ :=
  hT.eq_of_two_le_degree (a := i₀)
    (fun j hj ↦ m.two_le_degree_of_forall_apply_eq hm (hconst j hj) (hstab j hj)) i

/-- **A tree of components with marks of distinct images has no node.** Under the hypotheses of
`NodalGluing.eq_of_isTree_of_injective_comp_point`, the curve has no flag pair. -/
theorem isEmpty_of_isTree_of_injective_comp_point (hT : (serreGraph d).IsTree)
    (hm : Function.Injective (u ∘ m.point))
    (hconst : ∀ i ≠ i₀, ∀ x y : X i, u ⟨i, x⟩ = u ⟨i, y⟩)
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) : IsEmpty Flag := by
  have hV : Subsingleton (serreGraph d).V :=
    ⟨fun i j ↦ (eq_of_isTree_of_injective_comp_point hT hm hconst hstab i).trans
      (eq_of_isTree_of_injective_comp_point hT hm hconst hstab j).symm⟩
  have hE : IsEmpty (Flag × Bool) := hT.isAcyclic.isEmpty_dart_of_subsingleton
  exact ⟨fun f ↦ hE.false (f, true)⟩

end NodalGluing

end TauCeti
