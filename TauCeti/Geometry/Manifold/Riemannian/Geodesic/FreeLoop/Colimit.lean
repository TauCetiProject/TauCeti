/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Coherence
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation

/-!
# The colimit of the distance cuts is weakly equivalent to the free loop space

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a
radius such that the tangent ball of radius `r` at every point is a normal domain. For cut-offs
`δ n i < r` which grow from each stage to the next and start positive, the distance cuts

`𝓛ⁿM = {q ∈ Mⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δ n i}`

form a sequence `𝓛⁰M → 𝓛¹M → ⋯` whose maps repeat the first vertex
(`TauCeti.cyclicDistanceCutFunctor`), and the closed broken geodesics `geoⁿ : 𝓛ⁿM → 𝓛M` through
the tuples form a cocone over it (`TauCeti.Manifold.cyclicDistanceCutCocone`). This file shows
that the map

`colim geoⁿ : colimₙ 𝓛ⁿM → 𝓛M`

from the colimit of the sequence in `TopCat`, with its final topology, to the free Moore loop space
is a weak homotopy equivalence
(`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_cyclicDistanceCutCocone`). This is Abouzaid's
comparison of the broken-geodesic approximation with the free loop space, in its weak form. The
same holds for a union `S` of path components of the free loop space, such as the contractible
loops `𝓛₀M`, with the parts `(geoⁿ)⁻¹(S)` of the distance cuts in place of the `𝓛ⁿM`
(`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDistanceCutCocone`).

Both statements combine two facts. The cocone of broken geodesics approximates the free loop
space coherently on compact sets
(`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`), by sampling loops,
straightening their arcs into geodesic segments and sliding the vertices of a broken geodesic
along it. The maps of the sequence of distance cuts are closed embeddings of
Hausdorff spaces (`TauCeti.isClosedEmbedding_cyclicDistanceCutFunctor_map_succ`), so the colimit
approximates itself coherently, every compact subset of it lying in a single stage
(`TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`). A morphism between two coherent
approximations of the same diagram is a weak homotopy equivalence
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence`).

## Main results

* `TauCeti.Manifold.isWeakHomotopyEquivalence_desc_cyclicDistanceCutCocone`: the map from the
  colimit of the distance cuts to the free loop space is a weak homotopy equivalence.
* `TauCeti.Manifold.isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDistanceCutCocone`: the
  same over a union of path components of the free loop space.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle CategoryTheory Limits Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ}

include hr in
/-- **The colimit of the distance cuts is weakly equivalent to the free loop space.** Let the
cut-offs `δ n i < r` grow from each stage to the next and start positive. For every colimit `c` of
the sequence of distance cuts `𝓛⁰M → 𝓛¹M → ⋯` in `TopCat`, the map `colim geoⁿ : c → 𝓛M` induced
by the broken geodesics is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_desc_cyclicDistanceCutCocone (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    {c : Cocone (cyclicDistanceCutFunctor M hpos.le hδ)} (hc : IsColimit c) :
    (hc.desc (cyclicDistanceCutCocone hr hlt hpos.le hδ)).hom.IsWeakHomotopyEquivalence :=
  -- The stages are `TopCat.of` bundles assembled by `Functor.ofSequence`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying cut is supplied by hand.
  have (n : ℕ) : T1Space ((cyclicDistanceCutFunctor M hpos.le hδ).obj n) :=
    inferInstanceAs (T1Space (cyclicDistanceCut (X := M) (δ n)))
  TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit hc
    (fun n ↦ (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
      (isClosedEmbedding_cyclicDistanceCutFunctor_map_succ M hpos.le hδ) hc n).isEmbedding)
    (isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ)

include hr in
/-- **The colimit of the distance cuts over a union of path components is weakly equivalent to
it.** Let the cut-offs `δ n i < r` grow from each stage to the next and start positive, and let
`S` be a union of path components of the free loop space, such as the contractible loops. For
every colimit `c` in `TopCat` of the sequence of the parts `(geoⁿ)⁻¹(S)` of the distance cuts over
`S`, the map `c → S` induced by the broken geodesics is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDistanceCutCocone
    {S : Set (MooreFreeLoopSpace M)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    {c : Cocone ((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S)}
    (hc : IsColimit c) :
    ContinuousMap.IsWeakHomotopyEquivalence
      (hc.desc ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S)).hom :=
  -- The stages are `TopCat.of` bundles assembled by `preimageFunctor`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying preimage is supplied by hand.
  have (n : ℕ) : T1Space (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).obj n) :=
    inferInstanceAs (T1Space (cyclicDistanceCutBrokenGeodesic hr (hlt n) ⁻¹' S))
  TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit hc
    (fun n ↦ (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
      (fun k ↦ (cyclicDistanceCutCocone hr hlt hpos.le hδ).isClosedEmbedding_preimageFunctor_map S
        (isClosedEmbedding_cyclicDistanceCutFunctor_map_succ M hpos.le hδ k)) hc n).isEmbedding)
    ((isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ).restrictPreimage hS)

end TauCeti.Manifold
