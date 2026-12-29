/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.Fibration
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Basic

/-!
# The fibration theorem on the finite approximations of the free loop space

Let `M` be a closed Riemannian manifold. The finite-dimensional approximations of the free loop
space `𝓛M` are the energy carriers `{E < c} ⊆ Mⁿ⁺¹`, which map to `𝓛M` by the closed broken geodesic
through a tuple. The part of the carrier over a union `S` of path components of `𝓛M`, such as the
contractible loops, has DG Morse data
(`TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`). For each such datum and each map
`p : Z → 𝓛M`, for instance an evaluation fibration over `𝓛M`, this file identifies the DG Morse
homology with coefficients in the DG local system of `p` with the homology of the homotopy pullback
of `p` to the approximation. This is the fibration theorem at each stage of the DG Morse homology of
`𝓛M`, which is defined as a colimit over the approximations.

## Main results

* `TauCeti.Manifold.nonempty_homology_complexFunctor_fibrationLocalSystem_iso_freeLoopRegion`: the
  DG Morse homology of a finite approximation of `𝓛M`, with coefficients in the DG local system of a
  map over `𝓛M`, is the homology of the homotopy pullback.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {k : Type} [CommRing k] [Subsingleton kˣ]

open Classical in
/-- **The fibration theorem on a finite approximation of the free loop space.** Let `S` be a union
of path components of `𝓛M`, and `D` a DG Morse datum on the part of the energy carrier `{E < c}`
over `S`, whose Morse function has the energy carrier as strict sublevel at some level. Over a ring
whose only unit is `1`, the DG Morse homology of `D` with coefficients in the DG local system of a
map `p : Z → 𝓛M` is the homology of the homotopy pullback of `p` and the evaluation map of `D`,
which is homotopic to the closed broken geodesic map. -/
theorem nonempty_homology_complexFunctor_fibrationLocalSystem_iso_freeLoopRegion {c : ℝ}
    (hc : √(2 * c) < r) {n : ℕ} {S : Set (MooreFreeLoopSpace M)}
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) {γ₀ : MooreFreeLoopSpace M}
    (D : DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n S) γ₀ k) {b : ℝ}
    (hD : {q | D.morseFunction q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c)
    {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (m : ℕ) :
    Nonempty ((D.complexFunctor.obj (fibrationLocalSystem k p γ₀)).homology (-m) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology m) :=
  D.nonempty_homology_complexFunctor_fibrationLocalSystem_iso
    (hD ▸ fun _ hq ↦ ((mem_freeLoopRegion hr hc).1 hq).choose)
    (fun _ hq _ hq' ↦ mem_freeLoopRegion_of_joinedIn hr hc hS (hD ▸ hq') hq) p m

end TauCeti.Manifold
