/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectLimit
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Colimit

/-!
# Brown's theorem on the contractible free loops as a direct limit over broken geodesics

Let `M` be a path-connected Riemannian manifold whose distance is the Riemannian distance, and let
`r` be a radius such that the tangent ball of radius `r` at every point is a normal domain. For
cut-offs `δ n i < r` which grow from each stage to the next and start positive, the parts
`𝓛ⁿ₀M = (geoⁿ)⁻¹(𝓛₀M)` of the distance cuts whose closed broken geodesics are contractible
approximate the contractible free loops `𝓛₀M`
(`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDistanceCutCocone`).

This file computes the homology of the total space of any map `q : Z → 𝓛₀M` from these
approximations, with DG coefficients: for base points `bₙ` of the `𝓛ⁿ₀M` carried to one another
and to a common loop, there are Brown models of the `𝓛ⁿ₀M` at the `bₙ` and continuation cocycles
lifting the maps of the sequence, along whose direct maps

`colimₙ H(𝓛ⁿ₀M; (geoⁿ)^* C_*(F'_q)) ≅ H_*(Z)`

(`TauCeti.Manifold.exists_isColimit_pullbackDirectSystemCocone_restrictPreimage_contractibleLoops`).
The approximations `𝓛ⁿ₀M` are not path connected in general, while each Brown model only sees the
path component of its base point; the direct-limit form of Brown's theorem over stages that are
not path connected (`TauCeti.BrownModel.isColimitPullbackDirectSystemCocone`) applies since `𝓛₀M`
is path connected. The same holds for every path-connected union `S` of path components of `𝓛M`,
such as a path component, in place of `𝓛₀M`
(`TauCeti.Manifold.exists_isColimit_pullbackDirectSystemCocone_restrictPreimage`).

For the inclusion of the constant loop, `C_*(F'_q)` is the DG local system `C_*(Ω𝓛₀M)` and `Z` is
a point: the approximations, with coefficients pulled back from `C_*(Ω𝓛₀M)`, have the homology of
a point in the limit. This is the input of Barraud, Damian, Humilière and Oancea's computation of
the direct map of the constant loops in their criterion for almost existence on cotangent bundles,
read in Brown's models of the approximations instead of their Morse models.

## Main results

* `TauCeti.Manifold.exists_isColimit_pullbackDirectSystemCocone_restrictPreimage`: the homology of
  the total space of a map to a path-connected union of path components of the free loops is the
  colimit of the homologies of its approximations by broken geodesics, with pulled-back DG
  coefficients.
* `TauCeti.Manifold.exists_isColimit_pullbackDirectSystemCocone_restrictPreimage_contractibleLoops`:
  the homology of the total space of a map to the contractible free loops is the colimit of the
  homologies of the approximations by contractible broken geodesics, with pulled-back DG
  coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2 (Proposition 13.2.3).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§4.3 and 5.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
-/

public section

open Bundle CategoryTheory Limits Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ}

/-- **Brown's theorem on a path-connected union of path components of the free loops as a direct
limit over broken geodesics.** Let `S` be a path-connected union of path components of the free
loop space `𝓛M`, and let the cut-offs `δ n i < r` grow from each stage to the next and start
positive. Let `q : Z → S` be any map, and `bₙ` points of the parts `(geoⁿ)⁻¹(S)` of the distance
cuts over `S`, carried to one another by the maps of the sequence and to a common loop `x` by the
broken geodesics. Then there are Brown models of the `(geoⁿ)⁻¹(S)` at the `bₙ` and continuation
cocycles lifting the maps of the sequence, with their homotopies, along whose direct maps the
homology `H_k(Z)` is the colimit of the homologies `H((geoⁿ)⁻¹(S); (geoⁿ)^* C_*(F'_q))` in degree
`-k`. -/
theorem exists_isColimit_pullbackDirectSystemCocone_restrictPreimage
    {S : Set (MooreFreeLoopSpace M)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (hconn : IsPathConnected S) (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r)
    (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {Z : Type} [TopologicalSpace Z]
    (q : C(Z, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pt))
    {x : ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pt}
    {b : ∀ n, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).obj n}
    (hb : ∀ n, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).map
      (homOfLE (n.le_add_right 1)) (b n) = b (n + 1))
    (hx : ∀ n, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).ι.app n (b n) = x)
    (R : Type) [CommRing R] (k : ℕ) (H : Type*) :
    ∃ (P : ℕ → Type) (ind : ∀ n, P n → ℤ)
      (N : ∀ n, BrownModel (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).obj n)
        (b n) H R (P n) (ind n))
      (ν : ∀ n, RowFiniteContinuationCocycle
        ((N n).cocycle.map (loopChainMap R
          (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).map
            (homOfLE (n.le_add_right 1))).hom
          (hb n)))
        (N (n + 1)).cocycle)
      (hν : _),
      Nonempty (IsColimit (BrownModel.pullbackDirectSystemCocone
        ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S) q hb hx R N ν k hν)) := by
  have : PathConnectedSpace ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pt :=
    isPathConnected_iff_pathConnectedSpace.1 hconn
  -- The stages are `TopCat.of` bundles assembled by `preimageFunctor`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying preimage is supplied by hand.
  have (n : ℕ) : T1Space (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).obj n) :=
    inferInstanceAs (T1Space (cyclicDistanceCutBrokenGeodesic hr (hlt n) ⁻¹' S))
  -- The parts of the distance cuts are closed in one another, so they embed in their colimit,
  -- which is weakly equivalent to `S`.
  have hc := colimit.isColimit ((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S)
  have hι (n : ℕ) := (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
    (fun k ↦ (cyclicDistanceCutCocone hr hlt hpos.le hδ).isClosedEmbedding_preimageFunctor_map _
      (isClosedEmbedding_cyclicDistanceCutFunctor_map_succ M hpos.le hδ k)) hc n).isEmbedding
  exact BrownModel.exists_isColimit_pullbackDirectSystemCocone
    ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S) q hb hx R k hc hι
    (isWeakHomotopyEquivalence_desc_restrictPreimage_cyclicDistanceCutCocone hr hS hpos hlt hδ hc) H

/-- **Brown's theorem on the contractible free loops as a direct limit over broken geodesics.**
Let `M` be path connected, and let the cut-offs `δ n i < r` grow from each stage to the next and
start positive. Let `q : Z → 𝓛₀M` be any map to the contractible free loops, and `bₙ` points of the
parts `𝓛ⁿ₀M` of the distance cuts over `𝓛₀M`, carried to one another by the maps of the sequence
and to a common loop `x` by the broken geodesics. Then there are Brown models of the `𝓛ⁿ₀M` at the
`bₙ` and continuation cocycles lifting the maps of the sequence, with their homotopies, along whose
direct maps the homology `H_k(Z)` is the colimit of the homologies
`H(𝓛ⁿ₀M; (geoⁿ)^* C_*(F'_q))` in degree `-k`. -/
theorem exists_isColimit_pullbackDirectSystemCocone_restrictPreimage_contractibleLoops
    [PathConnectedSpace M] (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r)
    (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {Z : Type} [TopologicalSpace Z]
    (q : C(Z, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage
      (MooreFreeLoopSpace.contractibleLoops M)).pt))
    {x : ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage
      (MooreFreeLoopSpace.contractibleLoops M)).pt}
    {b : ∀ n, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor
      (MooreFreeLoopSpace.contractibleLoops M)).obj n}
    (hb : ∀ n, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor
      (MooreFreeLoopSpace.contractibleLoops M)).map (homOfLE (n.le_add_right 1)) (b n) = b (n + 1))
    (hx : ∀ n, ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage
      (MooreFreeLoopSpace.contractibleLoops M)).ι.app n (b n) = x)
    (R : Type) [CommRing R] (k : ℕ) (H : Type*) :
    ∃ (P : ℕ → Type) (ind : ∀ n, P n → ℤ)
      (N : ∀ n, BrownModel (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor
        (MooreFreeLoopSpace.contractibleLoops M)).obj n) (b n) H R (P n) (ind n))
      (ν : ∀ n, RowFiniteContinuationCocycle
        ((N n).cocycle.map (loopChainMap R
          (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor
            (MooreFreeLoopSpace.contractibleLoops M)).map (homOfLE (n.le_add_right 1))).hom
          (hb n)))
        (N (n + 1)).cocycle)
      (hν : _),
      Nonempty (IsColimit (BrownModel.pullbackDirectSystemCocone
        ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage
          (MooreFreeLoopSpace.contractibleLoops M)) q hb hx R N ν k hν)) :=
  -- The contractible loops are a union of path components, and path connected since `M` is.
  exists_isColimit_pullbackDirectSystemCocone_restrictPreimage hr
    (fun _ hγ _ hγ' ↦ MooreFreeLoopSpace.mem_contractibleLoops_of_joined hγ hγ')
    MooreFreeLoopSpace.isPathConnected_contractibleLoops hpos hlt hδ q hb hx R k H

end TauCeti.Manifold
