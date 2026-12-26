/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Set.Card
import TauCeti.Analysis.Convex.KnasterKuratowskiMazurkiewicz
import TauCeti.Analysis.Convex.StdSimplex.Faces

/-!
# Lebesgue's covering theorem for the standard simplex

This file proves two theorems on closed covers of the standard simplex
`Convexity.StdSimplex ℝ ι` over a nonempty finite type `ι`, whose facets are the sets
`{x | x.weights i = 0}`.

* **The lemma of Knaster, Kuratowski and Mazurkiewicz on the simplex**
  (`TauCeti.stdSimplex_exists_forall_mem_of_isClosed`): let `C i` be closed sets such that every
  point `x` lies in some `C i` with `x.weights i ≠ 0`. Then the sets `C i` have a common point.
  The hypothesis says that the face spanned by any set `S` of vertices is covered by the sets
  `C i` with `i ∈ S`.
* **Lebesgue's covering theorem** (`TauCeti.stdSimplex_exists_le_ncard_setOf_mem`): let a finite
  family of closed sets cover the simplex, each disjoint from one of the facets. Then some point
  lies in at least `Nat.card ι` members of the family, that is, in `n + 1` members for the
  `n`-dimensional simplex.

The covering theorem is the topological input of the lower bound on the asymptotic dimension of a
finite-dimensional real normed space: a finite closed cover of a large simplex by sets of small
diameter, none of which meets all the facets, has a point of multiplicity `n + 1`.

The first theorem is the lemma of Knaster, Kuratowski and Mazurkiewicz for points of a normed
space, `TauCeti.knaster_kuratowski_mazurkiewicz`, applied to the vertices `Pi.single i 1` of the
simplex of weight vectors; Tau Ceti's description of the faces of that simplex,
`TauCeti.mem_convexHull_pi_single_iff`, translates the covering hypothesis. For the covering
theorem, label each member `A` of the family by an index `i` with `A` disjoint from the facet
`{x | x.weights i = 0}`, and let `C i` be the union of the members with label `i`. A common point
of the sets `C i` lies in members with pairwise different labels, one for each index.

Examples showing that closedness, finiteness and the hypothesis on facets are needed are in
`TauCeti.Examples.Analysis.Convex.StdSimplex.LebesgueCovering`.

## Main results

* `TauCeti.stdSimplex_exists_forall_mem_of_isClosed`: the lemma of Knaster, Kuratowski and
  Mazurkiewicz on the standard simplex.
* `TauCeti.stdSimplex_exists_le_ncard_setOf_mem`: Lebesgue's covering theorem for the standard
  simplex.

## References

* R. Engelking, *Dimension Theory*, North-Holland (1978): Lebesgue's covering theorem, there for
  the cube.
* B. Knaster, C. Kuratowski, S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe*, Fund. Math. 14 (1929), 132–137.
* G. Bell, *Asymptotic dimension*, Office Hour 11 in M. Clay and D. Margalit (eds.), *Office Hours
  with a Geometric Group Theorist*, Princeton University Press (2017).
-/

public section

open Set

namespace TauCeti

open Convexity

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- **The lemma of Knaster, Kuratowski and Mazurkiewicz on the standard simplex**: let `C i`,
for `i : ι`, be closed subsets of the standard simplex such that every point `x` lies in some
`C i` with `x.weights i ≠ 0`. Then the sets `C i` have a common point.

Equivalently, for every set `S` of indices, the face of the simplex spanned by the vertices in
`S` is covered by the sets `C i` with `i ∈ S`. -/
theorem stdSimplex_exists_forall_mem_of_isClosed {C : ι → Set (StdSimplex ℝ ι)}
    (hC : ∀ i, IsClosed (C i)) (h : ∀ x, ∃ i, x.weights i ≠ 0 ∧ x ∈ C i) : ∃ x, ∀ i, x ∈ C i := by
  classical
  have := Fintype.ofFinite ι
  let w : StdSimplex ℝ ι → ι → ℝ := fun t ↦ t.weights
  have hw := StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι
  -- Apply the lemma for points of `ι → ℝ` to the vertices `Pi.single i 1` and the closed images
  -- `w '' C i`; the face spanned by `S` consists of the weight vectors vanishing off `S`.
  obtain ⟨y, -, hy⟩ := TauCeti.knaster_kuratowski_mazurkiewicz
    (a := fun i : ι ↦ (Pi.single i 1 : ι → ℝ)) (F := fun i ↦ w '' C i)
    (fun i ↦ hw.isClosedMap _ (hC i)) fun S y hy ↦ by
      obtain ⟨⟨t, rfl⟩, hS⟩ := TauCeti.mem_convexHull_pi_single_iff.1 hy
      obtain ⟨i, hti, hi⟩ := h t
      exact mem_iUnion₂.2 ⟨i, by_contra fun hiS ↦ hti (hS i hiS), t, hi, rfl⟩
  -- The point `y` is the weight vector of one point `x`, which lies in every `C i`.
  obtain ⟨x, -, rfl⟩ := hy (Classical.arbitrary ι)
  refine ⟨x, fun i ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := hy i
  rwa [← hw.injective hxx']

/-- **Lebesgue's covering theorem for the standard simplex**: let a finite family `𝒜` of closed
subsets cover the standard simplex `StdSimplex ℝ ι`, each member disjoint from one of the facets
`{x | x.weights i = 0}`. Then some point lies in at least `Nat.card ι` members of `𝒜`; for the
`n`-dimensional simplex, `ι = Fin (n + 1)`, this is `n + 1` members. -/
theorem stdSimplex_exists_le_ncard_setOf_mem {𝒜 : Set (Set (StdSimplex ℝ ι))} (h𝒜 : 𝒜.Finite)
    (hclosed : ∀ A ∈ 𝒜, IsClosed A) (hcover : ⋃₀ 𝒜 = univ)
    (hfacet : ∀ A ∈ 𝒜, ∃ i, Disjoint A {x | x.weights i = 0}) :
    ∃ x, Nat.card ι ≤ {A ∈ 𝒜 | x ∈ A}.ncard := by
  -- Label each member by a facet it misses, and unite the members with a common label.
  choose! ℓ hℓ using hfacet
  obtain ⟨x, hx⟩ := stdSimplex_exists_forall_mem_of_isClosed
    (C := fun i ↦ ⋃₀ {A ∈ 𝒜 | ℓ A = i})
    (fun i ↦ (h𝒜.subset (sep_subset _ _)).isClosed_sUnion fun A hA ↦ hclosed A hA.1) fun x ↦ by
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.1 (hcover ▸ mem_univ x)
      exact ⟨ℓ A, fun h0 ↦ (hℓ A hA).notMem_of_mem_left hxA h0, A, ⟨hA, rfl⟩, hxA⟩
  -- A common point lies in a member of each label, and members with distinct labels differ.
  choose A hA using fun i ↦ mem_sUnion.1 (hx i)
  have hinj : Function.Injective A := fun i j hij ↦ by
    rw [← (hA i).1.2, ← (hA j).1.2, hij]
  refine ⟨x, ?_⟩
  rw [← ncard_range_of_injective hinj]
  exact ncard_le_ncard (range_subset_iff.2 fun i ↦ ⟨(hA i).1.1, (hA i).2⟩)
    (h𝒜.subset (sep_subset _ _))

end TauCeti
