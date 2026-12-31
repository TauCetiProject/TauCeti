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

Let `M` be a closed Riemannian manifold, `r` a radius at which every tangent ball of `M` is a normal
domain, and `c` a cut-off with `√(2c) < r`. The finite-dimensional approximations of the free loop
space `𝓛M` are the energy carriers `{E < c} ⊆ Mⁿ⁺¹`. The bound on `c` makes each tuple in the
carrier the tuple of vertices of a closed broken geodesic, which maps the carrier to `𝓛M`. When `c`
is moreover a regular value of the energy, and over a ring whose only unit is `1`, the part of the
carrier over the path component of a loop `γ₀`, such as the contractible loops when `M` is
connected, has a DG Morse datum whose Morse function has the carrier as strict sublevel at `c`
(`TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`).

This file takes as input a DG Morse datum `D` on the part of the carrier over any union `S` of path
components of `𝓛M`, whose Morse function has the carrier as a strict sublevel. The evaluation of `D`
sends the critical points to `γ₀` and is homotopic to the closed broken geodesic map, so such a
datum can exist only when the broken geodesics through its critical points lie in the path
component of `γ₀`. For cell chains of `D` (`TauCeti.DGMorseRegionDatum.CellChains`), over any
commutative ring, and for each map `p : Z → 𝓛M`, for instance an evaluation fibration over `𝓛M`,
this file proves that the fibration comparison of `D` identifies the DG Morse homology of `D` with
coefficients in the DG local system of `p` with the homology of the homotopy pullback of `p` to the
approximation. The DG Morse homology of `𝓛M` is a colimit over
the approximations, so this is the fibration theorem at each of its stages whose Morse function has
the carrier as a strict sublevel.

## Main results

* `TauCeti.Manifold.isIso_fibrationHomologyMap_freeLoopRegion`: for a cut-off `c` with `√(2c) < r`,
  the fibration comparison (`TauCeti.DGMorseRegionDatum.CellChains.fibrationHomologyMap`), for any
  cell chains, of a DG Morse datum on a finite approximation of `𝓛M`, whose Morse function has the
  energy carrier `{E < c}` as a strict sublevel, is an isomorphism from the DG Morse homology with
  coefficients in the DG local system of a map over `𝓛M` to the homology of the homotopy pullback.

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
  (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {k : Type} [CommRing k]

open Classical in
/-- **The fibration theorem on a finite approximation of the free loop space.** Let `c` be a
cut-off with `√(2c) < r`, where every tangent ball of radius `r` is a normal domain. Let `S` be a
union of path components of `𝓛M`, and `D` a DG Morse datum on the part of the energy carrier
`{E < c}` over `S`, whose Morse function has the energy carrier as strict sublevel at some level.
For all cell chains `Γ` of `D`, the fibration comparison of `D` is an isomorphism from the DG
Morse homology of `D` with coefficients in the DG local system of a map `p : Z → 𝓛M` to the homology
of the homotopy pullback of `p` and the evaluation map of `D`, which is homotopic to the closed
broken geodesic map. -/
theorem isIso_fibrationHomologyMap_freeLoopRegion {c : ℝ}
    (hc : √(2 * c) < r) {n : ℕ} {S : Set (MooreFreeLoopSpace M)}
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) {γ₀ : MooreFreeLoopSpace M}
    (D : DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n S) γ₀ k) {b : ℝ}
    (hD : {q | D.morseFunction q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c)
    (Γ : D.CellChains) {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (m : ℕ) :
    IsIso (Γ.fibrationHomologyMap p m) :=
  Γ.isIso_fibrationHomologyMap (DGMorseRegionDatum.isSublevelRegion_iff.2
    ⟨b, hD ▸ fun _ hq ↦ ((mem_freeLoopRegion hr hc).1 hq).choose,
      fun _ hq _ hq' ↦ mem_freeLoopRegion_of_joinedIn hr hc hS (hD ▸ hq') hq⟩) p m

end TauCeti.Manifold
