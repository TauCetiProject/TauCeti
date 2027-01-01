/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Signed.Hypercube.Comparison
public import TauCeti.LowDimTopology.Plumbing.Signed.OneBadVertex

/-!
# The surgery hypercubes of a plumbing tree with at most one bad vertex

Let `H` be a hypercube of chain complexes over `R[[U]]` on the subsets of the vertices of a plumbing
graph, which contracts vertex by vertex onto the towers `R[[U]]` over the points of the lattice, and
whose transferred edge maps are the face maps of the lattice, multiplied by units. The link surgery
complexes of Manolescu and Ozsváth for connected sums of Hopf links have this shape. Besides the
edge maps there are the transferred arrows along the faces of the cube of dimension at least two,
and to identify the total complex of `H` with the completed oriented lattice complex one has to
dispose of these.

For a plumbing tree with at most one bad vertex, no information on them is needed: the total complex
of `H` is homotopy equivalent to the completed oriented lattice complex whatever they are. The
lattice complex contracts onto chains on cubes of dimension zero and one, by a homotopy which raises
the dimension of the cubes by at most one, by the reduction theorem
(`TauCeti.PlumbingGraph.exists_linearSpecialContraction_completedSignedLatticeDifferential`), and
the higher arrows lower the dimension of the cubes by at least two. So by the perturbation lemma
they do not change the homotopy type
(`TauCeti.PlumbingCube.HasUnitFaceMaps.nonempty_linearHomotopyEquiv_of_contraction`).

There is no bound on the number of vertices, no condition on the commutative coefficient ring, and
no condition on the framing of the exceptional vertex. Surgery hypercubes are not constructed here:
they enter as an arbitrary hypercube with the given edge maps.

## Main results

* `nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_weight_add_degree_nonpos`,
  in the namespace `TauCeti.PlumbingGraph`: the comparison for plumbing trees in which every vertex
  but one has framing at most minus its degree, that is, with at most one bad vertex. The vertex
  complexes of the hypercube contract onto the functions from the lattice to `R[[U]]` with zero
  differential, and the transferred edge maps are the face maps of the characteristic cube weight,
  which is face monotone, multiplied by units.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962) (the comparison over `𝔽₂[[U]]` for plumbing
  trees).
* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317) (the link surgery hypercube).
* T. László and A. Némethi, *Reduction theorem for lattice cohomology*,
  [arXiv:1302.4716](https://arxiv.org/abs/1302.4716).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {R : Type*} [CommRing R] (P : PlumbingGraph V)
  {v₀ : V} {C : Finset V → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module (PowerSeries R) (C S)]
  {H : ChainHypercube (PowerSeries R) C}
  {dN : Finset V → Module.End (PowerSeries R) ((V → ℤ) → PowerSeries R)}
  {c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S)}
  {a b : V → PlumbingCube V → (PowerSeries R)ˣ}

/-- **The comparison for plumbing trees with at most one bad vertex.** Let `P` be a plumbing tree in
which every vertex other than `v₀` has framing at most minus its degree, and let `R` be a
commutative ring. Let `H` be a hypercube of chain complexes over `R[[U]]` on the subsets of the
vertices, whose vertex complexes contract onto the functions from the lattice to `R[[U]]` with zero
differential. If along the edges the transferred arrows are the face maps of the characteristic cube
weight of `k`, multiplied by arbitrary units of `R[[U]]`, then the total complex of `H` is homotopy
equivalent to the completed oriented lattice complex.

There is no condition on the transferred arrows of length at least two, on the number of vertices,
or on the framing of `v₀`. -/
theorem
    nonempty_linearHomotopyEquiv_completedSignedLatticeDifferential_of_weight_add_degree_nonpos
    (hT : P.toSimpleGraph.IsTree)
    (hP : ∀ v ≠ v₀, P.weight v + P.toSimpleGraph.degree v ≤ 0) (k : P.characteristicVectors)
    (hdN : ∀ S, dN S = 0)
    (h : PlumbingCube.HasUnitFaceMaps (PlumbingCube.characteristicWeight P k) (H.transfer c) a b) :
    Nonempty (LinearHomotopyEquiv H.total (P.completedSignedLatticeDifferential R k)) := by
  have hred := P.exists_linearSpecialContraction_completedSignedLatticeDifferential R hT hP k
  rw [completedSignedLatticeDifferential_eq_completedSignedWeightedBoundary] at hred ⊢
  obtain ⟨_, _, dK, κ, hκ, hi⟩ := hred
  obtain ⟨E⟩ := h.nonempty_linearHomotopyEquiv_of_contraction
    (P.isFaceMonotone_plumbingCube_characteristicWeight k)
    (fun S ↦ (H.arrow_transfer_self c S).trans (hdN S)) κ hκ hi
  exact ⟨(H.transferContraction c).toLinearContraction.toLinearHomotopyEquiv.symm.trans E⟩

end PlumbingGraph

end TauCeti
