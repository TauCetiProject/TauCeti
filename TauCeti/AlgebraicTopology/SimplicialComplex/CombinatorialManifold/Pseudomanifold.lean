/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pseudomanifold
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Ridge

/-!
# The ridge condition for combinatorial manifolds

In a combinatorial `n`-manifold every face with `n` vertices lies in one or two faces with `n + 1`
vertices: in one if it is in the combinatorial boundary
(`PreAbstractSimplicialComplex.IsCombinatorialManifold.ncard_cofaces_eq_one`), and in two otherwise
(`PreAbstractSimplicialComplex.IsCombinatorialManifold.ncard_cofaces_eq_two`). So a combinatorial
manifold of positive dimension whose combinatorial boundary is void satisfies the ridge condition of
a pseudomanifold. Strong connectivity, which is also part of the usual definition, is not claimed.

## Main results

In the namespace `PreAbstractSimplicialComplex.IsCombinatorialManifold`:

* `ncard_cofaces_eq_one_or_eq_two`: every face with `n` vertices lies in one or two faces with
  `n + 1` vertices.
* `isPseudomanifoldOfDim`: a combinatorial manifold of positive dimension with void boundary
  satisfies the pseudomanifold condition `PreAbstractSimplicialComplex.IsPseudomanifoldOfDim`.
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {n : ℕ}

/-- **In a combinatorial `n`-manifold every face with `n` vertices lies in one or two faces with
`n + 1` vertices.** -/
theorem IsCombinatorialManifold.ncard_cofaces_eq_one_or_eq_two (hK : IsCombinatorialManifold K n)
    (hσ : σ ∈ K) (hcard : σ.card = n) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 1 ∨
      {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 2 :=
  (em (σ ∈ manifoldBoundary K)).imp (hK.ncard_cofaces_eq_one hcard)
    (hK.ncard_cofaces_eq_two hσ hcard)

/-- **A combinatorial manifold without boundary satisfies the ridge condition of a pseudomanifold.**
If the combinatorial boundary of a combinatorial `n`-manifold is void and `n ≠ 0`, then every face
with `n` vertices lies in exactly two faces with `n + 1` vertices. The manifold need not be
connected, so it need not be a pseudomanifold in the usual sense. In dimension zero the ridge
condition fails in general: any set of points is a combinatorial `0`-manifold. -/
theorem IsCombinatorialManifold.isPseudomanifoldOfDim [NeZero n] (hK : IsCombinatorialManifold K n)
    (h : manifoldBoundary K = ⊥) : IsPseudomanifoldOfDim K n :=
  isPseudomanifoldOfDim_iff.2 fun ρ hρ hcard ↦ hK.ncard_cofaces_eq_two
    (hρ.resolve_left fun h ↦ NeZero.ne n (by simpa [h] using hcard.symm)) hcard
    (h ▸ notMem_bot)

end PreAbstractSimplicialComplex
