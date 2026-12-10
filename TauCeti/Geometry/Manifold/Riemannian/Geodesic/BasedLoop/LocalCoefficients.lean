/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactApproximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.BasedLoop.Coherence

/-!
# The homology of the based loop space with local coefficients from broken geodesics

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a radius
such that the tangent ball of radius `r` at every point is a normal domain. The closed broken
geodesics through the tuples of the based distance cuts `𝓛ⁿ_x M` at a point `x` form a cocone
`geoⁿ : 𝓛ⁿ_x M → Ω_x M` with apex the Moore loops based at `x`
(`TauCeti.Manifold.basedCyclicDistanceCutCocone`), and singular homology with constant
coefficients turns it into a colimit cocone
(`TauCeti.Manifold.isColimitMapCoconeSingularHomologyBasedCyclicDistanceCutCocone`). This file
proves the same with local coefficients: for every local system `L` on the based loop space,

`Hₖ(Ω_x M; L) = colimₙ Hₖ(𝓛ⁿ_x M; (geoⁿ)^* L)`

(`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyBasedCyclicDistanceCutCocone`). The same
holds over a union `S` of path components of the based loop space, such as the contractible loops
based at `x`, for every local system `L` on `S`, with the parts `(geoⁿ)⁻¹(S)` of the based
distance cuts: `Hₖ(S; L) = colimₙ Hₖ((geoⁿ)⁻¹(S); (geoⁿ)^* L)`, in `TauCeti.Manifold`
(`isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone`).
These are the based forms of
`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone` and
`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone`.

It is the compact-approximation criterion with local coefficients for a coherent approximation,
`TauCeti.LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox`:
the based broken geodesics approximate the based loop space coherently on compact sets
(`TauCeti.Manifold.isCoherentCompactApprox_basedCyclicDistanceCutCocone`), and so do their
restrictions over `S` (`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.restrictPreimage`).

## Main results

* `TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyBasedCyclicDistanceCutCocone`: the homology
  of the based loop space with local coefficients is the colimit of the homology of the based
  distance cuts.
* `isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone`, in
  `TauCeti.Manifold`: the same for a union of path components of the based loop space.

## References

* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16 (the approximation of the based path space by broken geodesics).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2, Propositions 13.2.2 and
  13.2.3.
* A. Hatcher, *Algebraic Topology*, Section 3.H, for homology with local coefficients.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Limits Manifold Metric Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace TauCeti.Manifold

universe u w

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ}

/-- **The homology of the based loop space with local coefficients is the colimit of the homology
of the based distance cuts.** For cut-offs `δ n i < r` which grow from each stage to the next,
`δ n i ≤ δ (n + 1) j`, and with `δ 0 0` positive, a point `x` of `M` and a local system `L` on
the Moore loop space based at `x`, the based broken-geodesic maps `geoⁿ : 𝓛ⁿ_x M → Ω_x M` induce
an isomorphism `colimₙ Hₖ(𝓛ⁿ_x M; (geoⁿ)^* L) ≅ Hₖ(Ω_x M; L)`. -/
def isColimitWhiskerOverTwistedHomologyBasedCyclicDistanceCutCocone {R : Type*} [Ring R]
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) (x : M)
    (L : LocalCoefficientSystem.{_, u, max u w} R
      (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      ((basedCyclicDistanceCutFunctor M hpos.le hδ x).toOver _
        (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).ι.app
        (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    (isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ x) k

/-- **The homology of a union of components of the based loop space with local coefficients is the
colimit of the homology of its parts of the based distance cuts.** Let `x` be a point of `M` and
`S` a union of path components of the Moore loop space based at `x`, such as the contractible
loops. For cut-offs `δ n i < r` which grow from each stage to the next, `δ n i ≤ δ (n + 1) j`, and
with `δ 0 0` positive, and for a local system `L` on `S`, the restrictions of the based
broken-geodesic maps to the parts `(geoⁿ)⁻¹(S)` of the based distance cuts
(`CategoryTheory.Limits.Cocone.restrictPreimage`) induce an isomorphism
`colimₙ Hₖ((geoⁿ)⁻¹(S); (geoⁿ)^* L) ≅ Hₖ(S; L)`. -/
def isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone {R : Type*}
    [Ring R] {x : M} {S : Set (MooreLoopSpace M x)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    (L : LocalCoefficientSystem.{_, u, max u w} R
      ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      (((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).preimageFunctor S).toOver _
        ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S).ι.app
        ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    ((isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ x).restrictPreimage hS) k

end TauCeti.Manifold
