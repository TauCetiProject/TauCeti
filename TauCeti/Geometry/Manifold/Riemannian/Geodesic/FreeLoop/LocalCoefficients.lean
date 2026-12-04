/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactApproximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Coherence

/-!
# The homology of the free loop space with local coefficients from broken geodesics

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a radius
such that the tangent ball of radius `r` at every point is a normal domain. The closed broken
geodesics through the tuples of the distance cuts `𝓛ⁿM` form a cocone `geoⁿ : 𝓛ⁿM → 𝓛M` over
the sequence of distance cuts (`TauCeti.Manifold.cyclicDistanceCutCocone`), and singular homology
with constant coefficients turns it into a colimit cocone
(`TauCeti.Manifold.isColimitMapCoconeSingularHomologyCyclicDistanceCutCocone`). This file proves
the same with local coefficients: for every local system `L` on the free loop space,

`Hₖ(𝓛M; L) = colimₙ Hₖ(𝓛ⁿM; (geoⁿ)^* L)`

(`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone`). The same holds
over a union `S` of path components of the free loop space, such as the contractible loops `𝓛₀M`,
for every local system `L` on `S`, with the parts `(geoⁿ)⁻¹(S)` of the distance cuts:
`Hₖ(S; L) = colimₙ Hₖ((geoⁿ)⁻¹(S); (geoⁿ)^* L)`
(`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone`).
Local systems pulled back from `M` along the evaluation of a loop at its base point, such as the
orientation system of `M`, are examples, but `L` need not be of this form: its monodromy along a
loop of loops, such as the rotation of a loop, need not be seen at the base points.

It is the compact-approximation criterion with local coefficients for a coherent approximation,
`TauCeti.LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox`:
the broken geodesics approximate the free loop space coherently on compact sets
(`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`), and so do their restrictions
over `S` (`TauCeti.Manifold.isCoherentCompactApprox_restrictPreimage_cyclicDistanceCutCocone`),
both from `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Coherence`.

## Main results

* `TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone`: the homology of
  the free loop space with local coefficients is the colimit of the homology of the distance cuts.
* `TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone`:
  the same for a union of path components of the free loop space.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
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

/-! ### The colimit with local coefficients -/

section Colimit

variable {δ : (n : ℕ) → Fin (n + 1) → ℝ}

/-- **The homology of the free loop space with local coefficients is the colimit of the homology
of the distance cuts.** For cut-offs `δ n i < r` which grow from each stage to the next,
`δ n i ≤ δ (n + 1) j`, and with `δ 0 0` positive, and for a local system `L` on the free loop
space, the broken-geodesic maps `geoⁿ : 𝓛ⁿM → 𝓛M` induce an isomorphism
`colimₙ Hₖ(𝓛ⁿM; (geoⁿ)^* L) ≅ Hₖ(𝓛M; L)`. -/
def isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone {R : Type*} [Ring R]
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    (L : LocalCoefficientSystem.{_, u, max u w} R (cyclicDistanceCutCocone hr hlt hpos.le hδ).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      ((cyclicDistanceCutFunctor M hpos.le hδ).toOver _
        (cyclicDistanceCutCocone hr hlt hpos.le hδ).ι.app
        (cyclicDistanceCutCocone hr hlt hpos.le hδ).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    (isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ) k

/-! ### Unions of components of the free loop space -/

section Component

variable {S : Set (MooreFreeLoopSpace M)}

/-- **The homology of a union of components of the free loop space with local coefficients is the
colimit of the homology of its parts of the distance cuts.** Let `S` be a union of path components
of the free loop space, such as the contractible loops `𝓛₀M`. For cut-offs `δ n i < r` which grow
from each stage to the next, `δ n i ≤ δ (n + 1) j`, and with `δ 0 0` positive, and for a local
system `L` on `S`, the restrictions of the broken-geodesic maps to the parts `(geoⁿ)⁻¹(S)` of the
distance cuts (`CategoryTheory.Limits.Cocone.restrictPreimage`) induce an isomorphism
`colimₙ Hₖ((geoⁿ)⁻¹(S); (geoⁿ)^* L) ≅ Hₖ(S; L)`. -/
def isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone {R : Type*}
    [Ring R] (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r)
    (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    (L : LocalCoefficientSystem.{_, u, max u w} R
      ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).toOver _
        ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).ι.app
        ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    (isCoherentCompactApprox_restrictPreimage_cyclicDistanceCutCocone hr hS hpos hlt hδ) k

end Component

end Colimit

end TauCeti.Manifold
