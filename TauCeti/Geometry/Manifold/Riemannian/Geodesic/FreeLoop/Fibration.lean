/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.CompactApproximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Sublevel
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic
import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

/-!
# The homology of a fibration over the free loop space from broken geodesics

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r` be a
radius such that the tangent ball of radius `r` at every point is a normal domain. The closed broken
geodesics through the tuples of the distance cuts

`𝓛ⁿM = {q ∈ Mⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δ n i}`

form a cocone `geoⁿ : 𝓛ⁿM → 𝓛M` over the sequence of distance cuts
(`TauCeti.Manifold.cyclicDistanceCutCocone`). For a Serre fibration `p : Z → 𝓛M`, such as the
Moore-path replacement of the inclusion of a point, its restrictions to the broken geodesics are
the base changes `Zₙ = 𝓛ⁿM ×_{𝓛M} Z` of `p` along the maps `geoⁿ`
(`CategoryTheory.Limits.Cocone.pullback`). This file shows that the singular homology of the total
space is the colimit of the singular homologies of these restrictions:

`Hₖ(Z; V) = colimₙ Hₖ(𝓛ⁿM ×_{𝓛M} Z; V)`

(`TauCeti.Manifold.isColimitMapCoconeSingularHomologyPullbackCyclicDistanceCutCocone`). The same
holds over a union `S` of path components of the free loop space, such as the contractible loops
`𝓛₀M`, for every Serre fibration `p : Z → S`, with the parts `(geoⁿ)⁻¹(S)` of the distance cuts
(`isColimitMapCoconeSingularHomologyPullbackRestrictPreimageCyclicDistanceCutCocone`, in the
namespace `TauCeti.Manifold`).
For the identity of `𝓛M` these are the colimit statements for the free loop space itself,
`TauCeti.Manifold.isColimitMapCoconeSingularHomologyCyclicDistanceCutCocone`.

The energy carriers `𝓔ⁿM = {q ∈ Mⁿ⁺¹ | E(q) < c}`, for a cut-off `c > 0` with `√(2c) < r`, can
replace the distance cuts
(`TauCeti.Manifold.isColimitMapCoconeSingularHomologyPullbackCyclicDiscreteEnergyCocone`). They are
the stages used in Morse theory, where homology is computed by normalized cubical chains, so the
statement for the energy carriers is also given for cubical homology
(`TauCeti.Manifold.isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone`). An
arbitrary map to `𝓛M` is replaced by the end point map of its Moore-path replacement, which is a
Serre fibration (`TauCeti.Manifold.cyclicDiscreteEnergyCoconeEndpoint`).

The singular statements are the general statement
`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox` for the coherent
approximations of the free loop space by broken geodesics
(`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`,
`TauCeti.Manifold.isCoherentCompactApprox_cyclicDiscreteEnergyCocone`), whose stages are Hausdorff
and whose maps, repeating the first vertex, are closed embeddings.

This is the topological half of the direct-limit form of the fibration theorem of Barraud, Damian,
Humilière and Oancea (Proposition 13.2.3 of their book), the step from the free loop space to its
finite-dimensional approximations. In their argument the DG Morse homology of `𝓛M` with
coefficients in the chains on the fibre of `p` is the colimit of the DG Morse homologies of the
approximations, and the fibration theorem on each approximation identifies its term with the
homology of the restriction of `p` to it. In their criterion for almost existence (§5 of their
paper on cotangent bundles) this is applied over the contractible loops `𝓛₀Q` to the based path
fibration, whose total space is contractible.

## Main definitions

* `TauCeti.Manifold.cyclicDiscreteEnergyCoconeEndpoint`: the end point map of the Moore-path
  replacement of a map to `𝓛M`, as a map to the apex of the cocone of closed broken geodesics.

## Main results

In the namespace `TauCeti.Manifold`:

* `isColimitMapCoconeSingularHomologyPullbackCyclicDistanceCutCocone`: the singular homology of
  the total space of a Serre fibration over the free loop space is the colimit of the singular
  homologies of its restrictions to the broken geodesics.
* `isColimitMapCoconeSingularHomologyPullbackRestrictPreimageCyclicDistanceCutCocone`: the same
  over a union of path components of the free loop space.
* `isColimitMapCoconeSingularHomologyPullbackCyclicDiscreteEnergyCocone`,
  `isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone`: the singular and the
  normalized cubical homology of the total space are the colimits of those of its restrictions to
  the energy carriers.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2 (Proposition 13.2.3).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§4.3 and 5.
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Limits Manifold Metric Set Topology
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
  {δ : (n : ℕ) → Fin (n + 1) → ℝ} {A : Type u} [Ring A] (V : ModuleCat.{u} A) (k : ℕ)

/-- **The homology of a fibration over the free loop space is the colimit over the broken
geodesics.** Let the cut-offs `δ n i < r` grow from each stage to the next and start positive.
For every Serre fibration `p : Z ⟶ 𝓛M`, the singular homology of `Z`, with coefficients in a
module, is the colimit of the singular homologies of the restrictions `𝓛ⁿM ×_{𝓛M} Z` of `p` to the
closed broken geodesics. -/
def isColimitMapCoconeSingularHomologyPullbackCyclicDistanceCutCocone (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {Z : TopCat.{u}}
    {p : Z ⟶ (cyclicDistanceCutCocone hr hlt hpos.le hδ).pt} (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) k).obj V).mapCocone
      ((cyclicDistanceCutCocone hr hlt hpos.le hδ).pullback p)) :=
  -- The stages are `TopCat.of` bundles assembled by `Functor.ofSequence`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying cut is supplied by hand.
  have (n : ℕ) : T1Space ((cyclicDistanceCutFunctor M hpos.le hδ).obj n) :=
    inferInstanceAs (T1Space (cyclicDistanceCut (X := M) (δ n)))
  isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox V k
    (isClosedEmbedding_cyclicDistanceCutFunctor_map_succ M hpos.le hδ)
    (isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ) hp

/-- **The homology of a fibration over a union of path components of the free loop space is the
colimit over the broken geodesics.** Let the cut-offs `δ n i < r` grow from each stage to the next
and start positive, and let `S` be a union of path components of the free loop space, such as the
contractible loops. For every Serre fibration `p : Z ⟶ S`, the singular homology of `Z`, with
coefficients in a module, is the colimit of the singular homologies of the restrictions of `p` to
the parts `(geoⁿ)⁻¹(S)` of the distance cuts over `S`. -/
def isColimitMapCoconeSingularHomologyPullbackRestrictPreimageCyclicDistanceCutCocone
    {S : Set (MooreFreeLoopSpace M)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {Z : TopCat.{u}}
    {p : Z ⟶ ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pt}
    (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) k).obj V).mapCocone
      (((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pullback p)) :=
  -- The stages are `TopCat.of` bundles assembled by `preimageFunctor`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying preimage is supplied by hand.
  have (n : ℕ) : T1Space (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).obj n) :=
    inferInstanceAs (T1Space (cyclicDistanceCutBrokenGeodesic hr (hlt n) ⁻¹' S))
  isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox V k
    (fun n ↦ (cyclicDistanceCutCocone hr hlt hpos.le hδ).isClosedEmbedding_preimageFunctor_map S
      (isClosedEmbedding_cyclicDistanceCutFunctor_map_succ M hpos.le hδ n))
    ((isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ).restrictPreimage hS) hp

/-! ### Energy carriers -/

variable {c : ℝ} (hc : √(2 * c) < r) (hpos : 0 < c) {Z : TopCat.{u}}
  {p : Z ⟶ (cyclicDiscreteEnergyCocone hr hc).pt} (hp : TopCat.serreFibrations p)

/-- **The homology of a fibration over the free loop space is the colimit over the energy
carriers.** Let `c > 0` be a cut-off with `√(2c) < r`. For every Serre fibration `p : Z ⟶ 𝓛M`, the
singular homology of `Z`, with coefficients in a module, is the colimit of the singular homologies
of the restrictions of `p` to the closed broken geodesics of energy less than `c`, for unit time
steps. -/
def isColimitMapCoconeSingularHomologyPullbackCyclicDiscreteEnergyCocone :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) k).obj V).mapCocone
      ((cyclicDiscreteEnergyCocone hr hc).pullback p)) :=
  -- The stages are `TopCat.of` bundles assembled by `Functor.ofSequence`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying carrier is supplied by hand.
  have (n : ℕ) : T1Space ((cyclicDiscreteEnergyFunctor M c).obj n) :=
    inferInstanceAs (T1Space (cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c))
  isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox V k
    (isClosedEmbedding_cyclicDiscreteEnergyFunctor_map_succ c)
    (isCoherentCompactApprox_cyclicDiscreteEnergyCocone hr hc hpos) hp

/-- **The cubical homology of a fibration over the free loop space is the colimit over the energy
carriers**: the statement of `isColimitMapCoconeSingularHomologyPullbackCyclicDiscreteEnergyCocone`
for the homology of normalized cubical chains with coefficients in a commutative ring `R`. -/
def isColimitMapCoconeCubicalHomologyPullbackCyclicDiscreteEnergyCocone (R : Type u)
    [CommRing R] :
    IsColimit ((normalizedCubicalChainComplex R ⋙
      HomologicalComplex.homologyFunctor _ _ k).mapCocone
        ((cyclicDiscreteEnergyCocone hr hc).pullback p)) :=
  IsColimit.mapCoconeEquiv (singularCubicalHomologyNatIso R k)
    (isColimitMapCoconeSingularHomologyPullbackCyclicDiscreteEnergyCocone hr (ModuleCat.of R R) k
      hc hpos hp)

variable {Y : Type u} [TopologicalSpace Y] (q : C(Y, MooreFreeLoopSpace M))

/-- The end point map of the Moore-path replacement of a map `q : Y → 𝓛M`, as a map to the apex of
the cocone of closed broken geodesics over the energy carriers. -/
def cyclicDiscreteEnergyCoconeEndpoint :
    TopCat.of (MooreReplacement q) ⟶ (cyclicDiscreteEnergyCocone hr hc).pt :=
  TopCat.ofHom (MooreReplacement.endpoint q)

@[simp]
theorem cyclicDiscreteEnergyCoconeEndpoint_apply (x : MooreReplacement q) :
    (cyclicDiscreteEnergyCoconeEndpoint hr hc q).hom x = MooreReplacement.endpoint q x :=
  (rfl)

/-- The end point map of the Moore-path replacement is a Serre fibration over the apex of the cocone
of closed broken geodesics. -/
theorem serreFibrations_cyclicDiscreteEnergyCoconeEndpoint :
    TopCat.serreFibrations (cyclicDiscreteEnergyCoconeEndpoint hr hc q) :=
  -- By definition, `cyclicDiscreteEnergyCoconeEndpoint` is `TopCat.ofHom (MooreReplacement.endpoint
  -- q)`, and the apex of `cyclicDiscreteEnergyCocone` is the free loop space.
  MooreReplacement.mem_serreFibrations_endpoint q

end TauCeti.Manifold
