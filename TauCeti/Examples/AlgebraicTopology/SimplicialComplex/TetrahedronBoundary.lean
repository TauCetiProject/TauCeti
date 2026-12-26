/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Ridge

/-!
# The boundary of the tetrahedron as a closed combinatorial surface

The boundary of the standard `3`-simplex on `Fin 4` is a combinatorial `2`-manifold with void
boundary (`PreAbstractSimplicialComplex.isCombinatorialManifold_simplexBoundary`,
`PreAbstractSimplicialComplex.manifoldBoundary_simplexBoundary`). Hence each of its edges lies in
exactly two triangles, and its edges and triangles satisfy `2E = 3F`; here `E = 6` and `F = 4`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Section 2.1.2, the example after
  Definition 2.13: in the hollow tetrahedron the link of an edge consists of the two vertices not
  on that edge.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.TetrahedronBoundary

/-- The boundary of the tetrahedron, a closed combinatorial surface. -/
abbrev tetrahedronBoundary : _root_.PreAbstractSimplicialComplex (Fin 4) :=
  simplexBoundary Finset.univ

/-- The tetrahedron boundary is a combinatorial `2`-manifold. -/
theorem isCombinatorialManifold : IsCombinatorialManifold tetrahedronBoundary 2 :=
  isCombinatorialManifold_simplexBoundary (by simp)

/-- Every edge of the tetrahedron boundary lies in exactly two of its triangles. -/
theorem ncard_triangles_containing_edge {σ : Finset (Fin 4)} (hcard : σ.card = 2) :
    {τ | τ ∈ tetrahedronBoundary ∧ σ ⊆ τ ∧ τ.card = 2 + 1}.ncard = 2 := by
  have hσ : σ ∈ tetrahedronBoundary := by
    refine mem_simplexBoundary.mpr ⟨Finset.card_pos.mp (by omega),
      Finset.ssubset_univ_iff.mpr ?_⟩
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  exact isCombinatorialManifold.ncard_cofaces_eq_two hσ hcard
    (by rw [manifoldBoundary_simplexBoundary]; exact notMem_bot)

/-- The tetrahedron boundary satisfies `2E = 3F`. -/
theorem two_mul_ncard_edges :
    2 * {σ | σ ∈ tetrahedronBoundary ∧ σ.card = 2}.ncard =
      3 * {τ | τ ∈ tetrahedronBoundary ∧ τ.card = 3}.ncard :=
  isCombinatorialManifold.two_mul_ncard_edges_eq
    (manifoldBoundary_simplexBoundary _)

end TauCeti.TetrahedronBoundary
