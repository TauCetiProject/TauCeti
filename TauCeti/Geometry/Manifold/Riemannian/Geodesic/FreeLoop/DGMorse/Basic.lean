/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.Stable.Existence
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Sublevel
import TauCeti.Geometry.Manifold.CollapsePoints
import TauCeti.Geometry.Manifold.Diffeomorph.Pi
import TauCeti.Geometry.Manifold.ModelTransport.RegularValue
import TauCeti.Geometry.Manifold.Morse.ModelTransport
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Morse

/-!
# Morse data and evaluation maps on the finite approximations of the free loop space

Let `M` be a closed Riemannian manifold and `r` a radius at which every tangent ball is a normal
domain. For a cut-off `c` with `√(2c) < r`, a tuple `q` of the energy carrier `{E < c} ⊆ Mⁿ⁺¹`,
where `E(q) = ½ ∑ᵢ d(qᵢ, qᵢ₋₁)²`, is the tuple of vertices of a closed broken geodesic, and this
defines a map from the carrier to the free loop space `𝓛M`
(`TauCeti.Manifold.cyclicDiscreteEnergyCocone`). The carrier is empty unless `c > 0`. For positive
cut-offs, these carriers are the finite-dimensional approximations of `𝓛M` whose colimit is used to
compute the DG Morse homology of `𝓛M`, with coefficients in a DG local system on `𝓛M`. This file
supplies the Morse data on each carrier.

A DG local system on `(𝓛M, γ₀)` sees only the path component of `γ₀`, for instance the contractible
loops. So the relevant part of the carrier is the set of tuples whose broken geodesic lies in that
component. It is open, and it is a union of path components of the carrier, so it is saturated for
every function having the carrier as a strict sublevel. The broken geodesics do not send the
critical points of such a function to `γ₀`, but they are joined to `γ₀` and can be moved there by a
homotopy.

Consequently, when `c` is a regular value of the energy, this part of the carrier has a DG Morse
datum (`TauCeti.DGMorseRegionDatum`) whose Morse function has the energy carrier as strict sublevel
at `c` (`TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`), with coefficients in any
commutative ring, and whose chain system extends to the Latour cells
(`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`). By Sard's theorem every interval
below `r² / 2` contains one level `t` at which this holds for all numbers of vertices
(`TauCeti.Manifold.exists_forall_exists_dgMorseRegionDatum_freeLoopRegion`).

Repeating the base vertex, `ιⁿ(q₀, …, qₙ) = (q₀, q₀, q₁, …, qₙ)`, preserves the energy and the
broken geodesic, so it maps the region of `Mⁿ⁺¹` over a set of free loops to the one of `Mⁿ⁺²`,
compatibly with the broken geodesic maps
(`TauCeti.Manifold.freeLoopRegionMap_comp_repeatFirstVertex`). It is smooth, and the frontier of the
region lies on the energy level of the cut-off, so no critical point lies on it when the cut-off is
a regular value. There are three constructions of direct maps between these regions, with the direct
limit over `n`. The first two are maps of DG Morse complexes, taken along Morse–Smale maps `ψⁿ`
homotopic to `ιⁿ`, and the third one consists of maps in homology:

* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit` evaluates the
  continuation configurations along the track of a homotopy from the evaluation map of the source to
  that of the target composed with `ψⁿ`, with no condition on the images of the critical points
  under `ψⁿ`, and takes the direct limit of the homologies, for coefficients in a ring whose only
  unit is `1`;
* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Colimit` needs evaluation maps
  which also send the images of the critical points under `ψⁿ` to `γ₀`, so they are chosen
  compatibly with all the `ψⁿ`, and takes the colimit of the DG Morse complexes;
* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.CellSystem` uses the direct maps
  in homology of `ιⁿ` itself, characterized by a lifting property, with no map `ψⁿ`. They depend on
  chains on the Latour cells of each DG Morse datum. It takes the direct limit of the homologies,
  for coefficients in any commutative ring.

For the construction in the file `Colimit`, this file supplies, for coefficients in any ring:

* Morse functions on all the powers `Mⁿ⁺¹` with Morse–Smale pseudo-gradients, whose strict sublevels
  at a common cut-off are the energy carriers, the cut-off being a regular value of all of them
  (`TauCeti.Manifold.exists_forall_isMorseSmale_setOf_lt_eq_cyclicDiscreteEnergyStrictSublevel`);
* evaluation maps homotopic to the broken geodesic maps, hence compatible with `ψⁿ` up to homotopy,
  which send the critical points and their images under `ψⁿ` to one base loop
  (`TauCeti.Manifold.exists_forall_homotopic_freeLoopRegionMap`). They take values in a
  path-connected union `S` of path components of `𝓛M`, such as the contractible loops
  (`TauCeti.MooreFreeLoopSpace.isPathConnected_contractibleLoops`).

The power `Mⁿ⁺¹` is modelled on the model space of `M`, through a product model with corners, while
the DG Morse complex is defined for manifolds charted on a vector space. The region is therefore
a subset of the self-modelled copy `TauCeti.BoundarylessModel` of `Mⁿ⁺¹`, which has the same points,
the same Morse functions and the same critical points.

## Main definitions

* `TauCeti.Manifold.VertexManifold`: the manifold `Mⁿ⁺¹`, with charts valued in `Eⁿ⁺¹`.
* `TauCeti.Manifold.repeatFirstVertex`: the map `ιⁿ : Mⁿ⁺¹ → Mⁿ⁺²`.
* `TauCeti.Manifold.freeLoopRegion`: the part of an energy carrier whose broken geodesics lie in a
  set of free loops.
* `TauCeti.Manifold.freeLoopRegionMap`: the broken geodesic map on this region.
* `TauCeti.Manifold.freeLoopRegionZeroHomeomorph`: the region with one vertex is `M`.
* `TauCeti.Manifold.repeatFirstVertexHomotopy`: the constant homotopy expressing that repeating the
  base vertex does not change the broken geodesic.

## Main results

* `TauCeti.Manifold.isOpen_freeLoopRegion`, `TauCeti.Manifold.isSublevelSaturated_freeLoopRegion`:
  over a union of path components of `𝓛M`, the region is open and saturated.
* `TauCeti.Manifold.apply_eq_of_mem_frontier_freeLoopRegion`: the frontier of such a region lies on
  the energy level of the cut-off.
* `TauCeti.Manifold.contMDiff_repeatFirstVertex`: repeating the base vertex is smooth.
* `TauCeti.Manifold.mem_freeLoopRegion_of_joinedIn`: over such a union, a path in the energy carrier
  which starts in the region stays in it.
* `TauCeti.Manifold.freeLoopRegion_eq_image`: the region over `S` is the image in `Mⁿ⁺¹` of the
  preimage of `S` under the broken geodesics.
* `TauCeti.Manifold.freeLoopRegionMap_zero_apply`, `TauCeti.Manifold.freeLoopRegion_zero`: a closed
  broken geodesic with one vertex is constant, and the region with one vertex is everything if `S`
  contains the constant loops.
* `TauCeti.Manifold.constMap_comp_freeLoopRegionZeroHomeomorph`: the broken geodesic map on the
  region with one vertex is the inclusion of the constant loops.
* `TauCeti.Manifold.freeLoopRegionMap_comp_repeatFirstVertex`: repeating the base vertex does not
  change the broken geodesic.
* `TauCeti.Manifold.exists_forall_homotopic_freeLoopRegionMap`: the evaluation maps sending the
  critical points to the base loop.
* `TauCeti.Manifold.exists_forall_isMorseSmale_setOf_lt_eq_cyclicDiscreteEnergyStrictSublevel`: the
  Morse–Smale data on all the manifolds `Mⁿ⁺¹`.
* `TauCeti.DGMorseRegionDatum.isSublevelRegion_freeLoopRegion`: over such a union, the region is a
  sublevel region of every DG Morse datum with the energy carrier as strict sublevel.
* `TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`: DG Morse data at a regular value.
* `TauCeti.Manifold.exists_forall_exists_dgMorseRegionDatum_freeLoopRegion`: DG Morse data at a
  common level for all the approximations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with differential graded
  coefficients*, [arXiv:2404.07953](https://arxiv.org/abs/2404.07953).
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-! ### The manifolds of vertex tuples -/

section Vertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- **The manifold of `n + 1` vertices** in `M`: the power `Mⁿ⁺¹` with charts valued in the vector
space `Eⁿ⁺¹`, the form of charts on which the Morse complexes are built. -/
abbrev VertexManifold (I : ModelWithCorners ℝ E H) (M : Type*) (n : ℕ) : Type _ :=
  BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)

variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]

/-- **Repeating the base vertex**, `ιⁿ : Mⁿ⁺¹ → Mⁿ⁺²`, `(q₀, …, qₙ) ↦ (q₀, q₀, q₁, …, qₙ)`, as a
map of the manifolds of vertices. -/
def repeatFirstVertex (n : ℕ) : C(VertexManifold I M n, VertexManifold I M (n + 1)) :=
  ContinuousMap.mk (X := Fin (n + 1) → M) (Y := Fin (n + 2) → M) (fun q ↦ Fin.cons (q 0) q)
    (by fun_prop)

@[simp]
theorem repeatFirstVertex_apply {n : ℕ} (q : VertexManifold I M n) :
    repeatFirstVertex I M n q = (Fin.cons (q 0) q : Fin (n + 2) → M) :=
  (rfl)

/-- Repeating the base vertex, read in the power `Mⁿ⁺²` with its product charts. -/
theorem homeomorph_symm_repeatFirstVertex {n : ℕ} (q : VertexManifold I M n) :
    (BoundarylessModel.homeomorph _ _).symm (repeatFirstVertex I M n q) =
      (Fin.cons ((BoundarylessModel.homeomorph _ _).symm q 0)
        ((BoundarylessModel.homeomorph _ _).symm q) : Fin (n + 2) → M) := by
  rw [BoundarylessModel.homeomorph_symm_apply, BoundarylessModel.homeomorph_symm_apply,
    repeatFirstVertex_apply]

/-- **Repeating the base vertex is smooth.** -/
theorem contMDiff_repeatFirstVertex [I.Boundaryless] [ChartedSpace H M] (n : ℕ) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ, Fin (n + 2) → E) m (repeatFirstVertex I M n) := by
  have hcons : ContMDiff (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
      (ModelWithCorners.pi fun _ : Fin (n + 2) ↦ I) m
        fun q : Fin (n + 1) → M ↦ (Fin.cons (q 0) q : Fin (n + 2) → M) :=
    ((Diffeomorph.piCons (m := n + 1) (fun _ ↦ I) (fun _ ↦ M) m).contMDiff.comp
      ((contMDiff_apply (Ii := fun _ : Fin (n + 1) ↦ I) (Mi := fun _ ↦ M) (i := 0)).prodMk
        contMDiff_id)).congr fun q ↦
      (Diffeomorph.piCons_apply (m := n + 1) (fun _ ↦ I) (fun _ ↦ M) m (q 0, q)).symm
  refine (((BoundarylessModel.diffeomorph _ m).contMDiff.comp hcons).comp
    (BoundarylessModel.diffeomorph _ m).symm.contMDiff).congr fun q ↦ ?_
  simp only [Function.comp_apply, BoundarylessModel.coe_diffeomorph,
    BoundarylessModel.coe_diffeomorph_symm, ← homeomorph_symm_repeatFirstVertex,
    Homeomorph.apply_symm_apply]

end Vertices

/-! ### The region of an energy carrier over a set of free loops -/

section Region

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {c : ℝ} (hc : √(2 * c) < r) (n : ℕ) (S : Set (MooreFreeLoopSpace M))

/-- **The region of an energy carrier over a set `S` of free loops**: the tuples of energy less than
`c` in the self-modelled copy of `Mⁿ⁺¹` whose closed broken geodesic lies in `S`. -/
def freeLoopRegion :
    Set (BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)) :=
  {q | ∃ h : (BoundarylessModel.homeomorph _ _).symm q ∈ cyclicDiscreteEnergyStrictSublevel 1 c,
    ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨_, h⟩ ∈ S}

variable {n S}

/-- A tuple lies in the region over `S` when its energy is less than `c` and its closed broken
geodesic lies in `S`. -/
theorem mem_freeLoopRegion
    {q : BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)} :
    q ∈ freeLoopRegion hr hc n S ↔
      ∃ h : (BoundarylessModel.homeomorph _ _).symm q ∈ cyclicDiscreteEnergyStrictSublevel 1 c,
        ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨_, h⟩ ∈ S :=
  Iff.rfl

variable (n S)

/-- The closed broken geodesic map on the whole energy carrier, in the self-modelled copy of
`Mⁿ⁺¹`. -/
private def carrierMap :
    C((BoundarylessModel.homeomorph (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
      (Fin (n + 1) → M)).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c, MooreFreeLoopSpace M) :=
  ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom.comp
    ⟨fun q ↦ ⟨_, q.property⟩, ((BoundarylessModel.homeomorph _ _).symm.continuous.comp
      continuous_subtypeVal).subtype_mk _⟩

/-- **The closed broken geodesic map** on the region of an energy carrier over a set of free
loops. -/
def freeLoopRegionMap : C(freeLoopRegion hr hc n S, MooreFreeLoopSpace M) :=
  (carrierMap hr hc n).comp ⟨fun q ↦ ⟨q, ((mem_freeLoopRegion hr hc).1 q.property).choose⟩,
    continuous_subtypeVal.subtype_mk _⟩

variable {n S}

/-- The map on the region sends a tuple to the closed broken geodesic through it. -/
theorem freeLoopRegionMap_apply (q : freeLoopRegion hr hc n S)
    (h : (BoundarylessModel.homeomorph _ _).symm q.val ∈ cyclicDiscreteEnergyStrictSublevel 1 c) :
    freeLoopRegionMap hr hc n S q = ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨_, h⟩ :=
  (rfl)

/-- The broken geodesics of the region over `S` lie in `S`. -/
theorem freeLoopRegionMap_mem (q : freeLoopRegion hr hc n S) : freeLoopRegionMap hr hc n S q ∈ S :=
  ((mem_freeLoopRegion hr hc).1 q.property).choose_spec

private theorem freeLoopRegion_eq_image_carrierMap :
    freeLoopRegion hr hc n S = (↑) '' (carrierMap hr hc n ⁻¹' S) := by
  ext q
  exact ⟨fun ⟨h, hq⟩ ↦ ⟨⟨q, h⟩, hq, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩⟩

/-- **Paths in the energy carrier stay in the region over a union of path components** of the free
loop space: their broken geodesics form a path of loops. -/
theorem mem_freeLoopRegion_of_joinedIn (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    {p q : BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)}
    (h : JoinedIn ((BoundarylessModel.homeomorph _ _).symm ⁻¹'
      cyclicDiscreteEnergyStrictSublevel 1 c) p q)
    (hp : p ∈ freeLoopRegion hr hc n S) : q ∈ freeLoopRegion hr hc n S := by
  rw [freeLoopRegion_eq_image_carrierMap] at hp ⊢
  obtain ⟨p, hp, rfl⟩ := hp
  exact ⟨⟨q, h.target_mem⟩,
    hS _ hp (h.joined_subtype.map (carrierMap hr hc n).continuous), rfl⟩

/-- **The region over a union of path components of the free loop space is saturated** for every
function whose strict sublevel at some level is the energy carrier. -/
theorem isSublevelSaturated_freeLoopRegion (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    {f : BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M) → ℝ}
    {b : ℝ} (hf : {q | f q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c) :
    IsSublevelSaturated f (freeLoopRegion hr hc n S) := by
  rw [freeLoopRegion_eq_image_carrierMap]
  exact (hf ▸ isSublevelSaturated_setOf_lt b).image_preimage _ hS

/-- **The region over a union of path components of the free loop space is open.** -/
theorem isOpen_freeLoopRegion (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) :
    IsOpen (freeLoopRegion hr hc n S) := by
  have := ChartedSpace.locallyPathConnectedSpace (Fin (n + 1) → E)
    (BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M))
  have hO : IsOpen ((BoundarylessModel.homeomorph
      (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)).symm ⁻¹'
        cyclicDiscreteEnergyStrictSublevel 1 c) :=
    (isOpen_cyclicDiscreteEnergyStrictSublevel 1 c).preimage (Homeomorph.continuous _)
  have := hO.locallyPathConnectedSpace
  rw [freeLoopRegion_eq_image_carrierMap]
  -- The preimage of `S` contains the path component of each of its points.
  refine hO.isOpenMap_subtypeVal _ (isOpen_iff_mem_nhds.2 fun q hq ↦
    Filter.mem_of_superset ((IsOpen.pathComponent q).mem_nhds (mem_pathComponent_self q))
      fun q' hq' ↦ hS _ hq (hq'.map (carrierMap hr hc n).continuous))

/-- **The frontier of the region over a union of path components of the free loop space** lies on
the energy level of the cut-off: every continuous function whose strict sublevel at some level is
the energy carrier takes this level there. -/
theorem apply_eq_of_mem_frontier_freeLoopRegion (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    {f : BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M) → ℝ}
    (hfc : Continuous f) {b : ℝ} (hf : {q | f q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c)
    {q : BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)}
    (hq : q ∈ frontier (freeLoopRegion hr hc n S)) : f q = b := by
  have hSc : ∀ γ ∈ Sᶜ, pathComponent γ ⊆ Sᶜ := fun γ hγ δ hδ hδS ↦
    hγ (hS δ hδS (Joined.symm hδ))
  have hsub : freeLoopRegion hr hc n S ⊆ {q | f q < b} := hf ▸ fun _ h ↦ h.fst
  refine le_antisymm ?_ (not_lt.1 fun hlt ↦ ?_)
  · exact closure_minimal (fun x hx ↦ (hsub hx).le) (isClosed_le hfc continuous_const)
      (frontier_subset_closure hq)
  · -- A point of the energy carrier outside the region over `S` has a neighbourhood outside it:
    -- the rest of the energy carrier is the region over the other path components, which is open.
    have hqS : q ∉ freeLoopRegion hr hc n S :=
      ((isOpen_freeLoopRegion hr hc hS).frontier_eq ▸ hq).2
    have hqc : q ∈ (BoundarylessModel.homeomorph _ _).symm ⁻¹'
        cyclicDiscreteEnergyStrictSublevel 1 c := hf ▸ hlt
    obtain ⟨p, ⟨_, hp⟩, ⟨_, hpS⟩⟩ := mem_closure_iff.1 (frontier_subset_closure hq) _
      (isOpen_freeLoopRegion hr hc hSc) ⟨hqc, fun h ↦ hqS ⟨hqc, h⟩⟩
    exact hp hpS

variable (n S)

/-- Over all free loops, the region is the whole energy carrier. -/
@[simp]
theorem freeLoopRegion_univ :
    freeLoopRegion hr hc n univ =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c :=
  Set.ext fun _ ↦ (mem_freeLoopRegion hr hc).trans ⟨fun h ↦ h.fst, fun h ↦ ⟨h, mem_univ _⟩⟩

/-- The region over `S` is the image in `Mⁿ⁺¹` of the preimage of `S` under the broken
geodesics. -/
theorem freeLoopRegion_eq_image :
    freeLoopRegion hr hc n S =
      (fun q : cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c ↦
        BoundarylessModel.homeomorph _ _ q.val) ''
          (((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⁻¹' S) := by
  ext q
  exact ⟨fun ⟨h, hq⟩ ↦ ⟨⟨_, h⟩, hq, Homeomorph.apply_symm_apply _ q⟩, by
    rintro ⟨p, hp, rfl⟩
    rw [mem_freeLoopRegion, Homeomorph.symm_apply_apply]
    exact ⟨p.property, hp⟩⟩

variable {n S}

/-- The map on the region sends a tuple to the closed broken geodesic through it, as a loop. -/
theorem freeLoopRegionMap_apply_eq_brokenGeodesicLoop (q : freeLoopRegion hr hc n S)
    (h : ∀ i, dist ((BoundarylessModel.homeomorph _ _).symm q.val i)
      ((BoundarylessModel.homeomorph _ _).symm q.val (i - 1)) < r) :
    freeLoopRegionMap hr hc n S q =
      brokenGeodesicLoop hr n ((BoundarylessModel.homeomorph _ _).symm q.val) h :=
  (freeLoopRegionMap_apply hr hc q ((mem_freeLoopRegion hr hc).1 q.property).choose).trans
    (cyclicDiscreteEnergyCocone_ι_app_hom_apply hr hc n _ h)

/-! ### The region with one vertex -/

/-- **The closed broken geodesic with one vertex is constant.** -/
@[simp]
theorem freeLoopRegionMap_zero_apply (q : freeLoopRegion hr hc 0 S) :
    freeLoopRegionMap hr hc 0 S q =
      .const ((BoundarylessModel.homeomorph _ _).symm q.val 0) := by
  have hr₀ : 0 < r := (Real.sqrt_nonneg _).trans_lt hc
  have key (p : Fin 1 → M) (h) : brokenGeodesicLoop hr 0 p h = .const (p 0) := by
    obtain ⟨x, rfl⟩ : ∃ x, p = fun _ ↦ x :=
      ⟨p 0, funext fun i ↦ congrArg p (Subsingleton.elim i 0)⟩
    exact brokenGeodesicLoop_const hr 0 x h
  rw [freeLoopRegionMap_apply_eq_brokenGeodesicLoop hr hc q fun i ↦ by
    rwa [Subsingleton.elim (α := Fin 1) (i - 1) i, dist_self], key]

/-- **The region with one vertex is everything**: for a positive cut-off, if `S` contains the
constant loops, then every tuple of one vertex lies in the region over `S`. -/
theorem freeLoopRegion_zero (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) :
    freeLoopRegion hr hc 0 S = univ := by
  refine eq_univ_of_forall fun q ↦ ?_
  have hq : (BoundarylessModel.homeomorph _ _).symm q ∈
      cyclicDiscreteEnergyStrictSublevel 1 c := by
    convert const_mem_cyclicDiscreteEnergyStrictSublevel 1 hc₀
      ((BoundarylessModel.homeomorph _ _).symm q 0) using 1
    exact funext fun i ↦ congrArg _ (Subsingleton.elim (α := Fin 1) i 0)
  have hu : q ∈ freeLoopRegion hr hc 0 univ := by rwa [freeLoopRegion_univ]
  refine (mem_freeLoopRegion hr hc).2 ⟨hq, ?_⟩
  rw [← freeLoopRegionMap_apply hr hc ⟨q, hu⟩ hq, freeLoopRegionMap_zero_apply]
  exact hS _

/-- **The region with one vertex is `M`**, for a positive cut-off and a set `S` of loops which
contains the constant loops. -/
def freeLoopRegionZeroHomeomorph (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) :
    freeLoopRegion hr hc 0 S ≃ₜ M :=
  ((Homeomorph.setCongr (freeLoopRegion_zero hr hc hc₀ hS)).trans (Homeomorph.Set.univ _)).trans
    ((BoundarylessModel.homeomorph _ _).symm.trans (Homeomorph.funUnique (Fin 1) M))

@[simp]
theorem freeLoopRegionZeroHomeomorph_apply (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S)
    (q : freeLoopRegion hr hc 0 S) :
    freeLoopRegionZeroHomeomorph hr hc hc₀ hS q =
      (BoundarylessModel.homeomorph _ _).symm q.val 0 :=
  (rfl)

/-- The point `x` of `M` corresponds to the tuple with the one vertex `x`. -/
@[simp]
theorem coe_freeLoopRegionZeroHomeomorph_symm_apply (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) (x : M) :
    ((freeLoopRegionZeroHomeomorph hr hc hc₀ hS).symm x).val =
      BoundarylessModel.homeomorph _ _ fun _ ↦ x :=
  (rfl)

/-- Under the identification of the region with one vertex with `M`, the closed broken geodesic map
is the inclusion of the constant loops. -/
theorem constMap_comp_freeLoopRegionZeroHomeomorph (hc₀ : 0 < c) (hS : ∀ x, .const x ∈ S) :
    (MooreFreeLoopSpace.constMap M).comp
        (freeLoopRegionZeroHomeomorph hr hc hc₀ hS).toContinuousMap =
      freeLoopRegionMap hr hc 0 S :=
  ContinuousMap.ext fun q ↦ by simp

/-! ### Repeating the base vertex -/

variable (n S)

/-- Repeating the base vertex maps the region over `S` at each stage into the one at the next stage:
it changes neither the energy nor the broken geodesic. -/
theorem mapsTo_repeatFirstVertex_freeLoopRegion :
    MapsTo (repeatFirstVertex I M n) (freeLoopRegion hr hc n S)
      (freeLoopRegion hr hc (n + 1) S) := by
  rintro q ⟨h, hq⟩
  have h' := mem_cyclicDiscreteEnergyStrictSublevel.2 <|
    (cyclicDiscreteEnergy_one_cons_self _).trans_lt (mem_cyclicDiscreteEnergyStrictSublevel.1 h)
  rw [mem_freeLoopRegion, homeomorph_symm_repeatFirstVertex]
  exact ⟨h', by rwa [cyclicDiscreteEnergyCocone_ι_app_succ_hom_cons hr hc n ⟨_, h⟩ h']⟩

/-- **Repeating the base vertex does not change the broken geodesic**: the broken geodesic maps on
the regions over `S` are compatible with `ιⁿ`. -/
theorem freeLoopRegionMap_comp_repeatFirstVertex :
    (freeLoopRegionMap hr hc (n + 1) S).comp ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S)) =
      freeLoopRegionMap hr hc n S :=
  ContinuousMap.ext fun q ↦ by
    have h := ((mem_freeLoopRegion hr hc).1 q.property).choose
    have h' := ((mem_freeLoopRegion hr hc).1 ((repeatFirstVertex I M n).mapsToRestrict
      (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S) q).property).choose
    rw [ContinuousMap.comp_apply, freeLoopRegionMap_apply hr hc _ h',
      freeLoopRegionMap_apply hr hc q h]
    simp only [ContinuousMap.coe_mapsToRestrict_apply, homeomorph_symm_repeatFirstVertex] at h' ⊢
    exact cyclicDiscreteEnergyCocone_ι_app_succ_hom_cons hr hc n ⟨_, h⟩ h'

/-- The constant homotopy from the broken geodesic map of the region with `n + 1` vertices over `S`
to the one with `n + 2` vertices, composed with the map repeating the base vertex. -/
def repeatFirstVertexHomotopy :
    (freeLoopRegionMap hr hc n S).Homotopy ((freeLoopRegionMap hr hc (n + 1) S).comp
      ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S))) :=
  (ContinuousMap.Homotopy.refl _).cast rfl (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S).symm

/-- The homotopy `repeatFirstVertexHomotopy` is the broken geodesic map at every time. -/
@[simp]
theorem repeatFirstVertexHomotopy_apply (x : unitInterval × freeLoopRegion hr hc n S) :
    repeatFirstVertexHomotopy hr hc n S x = freeLoopRegionMap hr hc n S x.2 :=
  (rfl)

/-! ### Evaluation maps on the regions -/

variable {S}

/-- **Evaluation maps of the energy carriers into the free loop space.** Let `M` be a closed
Riemannian manifold, `S` a path-connected union of path components of the free loop space, such as
the contractible loops, and `γ₀ ∈ S`. Let `f n` be Morse functions on the manifolds `Mⁿ⁺¹`. Then
there are maps `θ n` from the regions over `S` to `S`, homotopic to the closed broken geodesic maps,
which send the critical points of `f n` to `γ₀`. Given maps `ψ n : Mⁿ⁺¹ → Mⁿ⁺²` between the regions
homotopic there to `ιⁿ`, for instance `ιⁿ` itself, the `θ n` can be chosen such that
`θ (n + 1) ∘ ψ n` sends the critical points of `f n` to `γ₀` as well, and it is homotopic to
`θ n`. -/
theorem exists_forall_homotopic_freeLoopRegionMap [CompactSpace M]
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hconn : IsPathConnected S) (γ₀ : S)
    {f : ∀ n, VertexManifold I M n → ℝ} (hf : ∀ n, IsMorse 𝓘(ℝ, Fin (n + 1) → E) (f n))
    {ψ : ∀ n, C(VertexManifold I M n, VertexManifold I M (n + 1))}
    (hψ : ∀ n, MapsTo (ψ n) (freeLoopRegion hr hc n S) (freeLoopRegion hr hc (n + 1) S))
    (hιψ : ∀ n, ((repeatFirstVertex I M n).mapsToRestrict
      (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S)).Homotopic
        ((ψ n).mapsToRestrict (hψ n))) :
    ∃ θ : ∀ n, C(freeLoopRegion hr hc n S, S), ∀ n,
      (θ n).Homotopic
        ((freeLoopRegionMap hr hc n S).codRestrict S (freeLoopRegionMap_mem hr hc)) ∧
      (∀ x : criticalPointsIn 𝓘(ℝ, Fin (n + 1) → E) (f n) (freeLoopRegion hr hc n S),
        θ n ⟨x, x.property⟩ = γ₀) ∧
      (∀ x : criticalPointsIn 𝓘(ℝ, Fin (n + 1) → E) (f n) (freeLoopRegion hr hc n S),
        (θ (n + 1)).comp ((ψ n).mapsToRestrict (hψ n)) ⟨x, x.property⟩ = γ₀) ∧
      (θ n).Homotopic ((θ (n + 1)).comp ((ψ n).mapsToRestrict (hψ n))) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hconn
  let geo (n : ℕ) : C(freeLoopRegion hr hc n S, S) :=
    (freeLoopRegionMap hr hc n S).codRestrict S (freeLoopRegionMap_mem hr hc)
  -- At the stage `n + 1`, the images under `ψ n` of the critical points of `f n` are moved as well.
  let A : ∀ n, Set (VertexManifold I M n) := fun
    | 0 => ∅
    | n + 1 => ψ n '' criticalPoints 𝓘(ℝ, Fin (n + 1) → E) (f n)
  have hA : ∀ n, (A n).Finite := fun
    | 0 => finite_empty
    | n + 1 => (hf n).finite_criticalPoints.image _
  choose θ hθ hθγ using fun n ↦
    (isOpen_freeLoopRegion hr hc (n := n) hS).exists_homotopic_apply_eq_of_joined
      𝓘(ℝ, Fin (n + 1) → E) ((hf n).finite_criticalPoints.union (hA n))
      (geo n) (y₀ := γ₀) fun _ _ ↦ PathConnectedSpace.joined _ _
  refine ⟨θ, fun n ↦ ⟨hθ n, fun x ↦ hθγ n _ (Or.inl x.val.property), fun x ↦ ?_, (hθ n).trans ?_⟩⟩
  · refine hθγ (n + 1) _ (Or.inr ⟨x, x.val.property, ?_⟩)
    rw [ContinuousMap.coe_mapsToRestrict_apply]
  · have hgeo : (geo (n + 1)).comp ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S)) = geo n :=
      ContinuousMap.ext fun q ↦ Subtype.ext <| by
        simpa only [geo, ContinuousMap.comp_apply, ContinuousMap.coe_codRestrict_apply] using
          DFunLike.congr_fun (freeLoopRegionMap_comp_repeatFirstVertex hr hc n S) q
    rw [← hgeo]
    exact (hθ (n + 1)).symm.comp (hιψ n)

include hr in
/-- **Morse–Smale data on all finite approximations of the free loop space.** Let `M` be a closed
Riemannian manifold whose tangent balls of radius `r > 0` are normal domains. Every interval
`(a, b)` with `2 b ≤ r²` contains a cut-off `t`, for which there are Morse functions `f n` on the
manifolds `Mⁿ⁺¹` with Morse–Smale pseudo-gradients, whose strict sublevels `{f n < t}` are the
energy carriers `{E < t}` for unit steps, which have `t` as a regular value, and which are within
`δ` of the energy on the carriers. -/
theorem exists_forall_isMorseSmale_setOf_lt_eq_cyclicDiscreteEnergyStrictSublevel [CompactSpace M]
    (hr₀ : 0 < r) {a b : ℝ} (hab : a < b) (hb : 2 * b ≤ r ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo a b, √(2 * t) < r ∧ ∃ (f : ∀ n, VertexManifold I M n → ℝ)
      (X : ∀ n, (x : VertexManifold I M n) → TangentSpace 𝓘(ℝ, Fin (n + 1) → E) x)
      (hX : ∀ n, IsAdaptedPseudoGradient (f n) (X n)), ∀ n,
        IsMorse 𝓘(ℝ, Fin (n + 1) → E) (f n) ∧ (hX n).IsMorseSmale ∧
        IsRegularValue 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ) (f n) t ∧
        {q | f n q < t} =
          (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 t ∧
        ∀ q ∈ cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) t,
          |f n (BoundarylessModel.homeomorph _ _ q) - cyclicDiscreteEnergy 1 q| < δ := by
  obtain ⟨t, ht, f, hf⟩ := exists_forall_isMorse_sublevel_eq_cyclicDiscreteEnergy_one hr hab hb hδ
  choose _ hfMorse hreg hlt _ hclose _ using hf
  -- The Morse functions, read on the copies of `Mⁿ⁺¹` with charts in `Eⁿ⁺¹`.
  let σ (n : ℕ) := BoundarylessModel.homeomorph (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
    (Fin (n + 1) → M)
  have hf' (n : ℕ) : IsMorse 𝓘(ℝ, Fin (n + 1) → E) (f n ∘ (σ n).symm) :=
    (BoundarylessModel.isMorse_iff _ (f n)).2 (hfMorse n)
  choose X hX hMS using fun n ↦ (hf' n).exists_isMorseSmale
  refine ⟨t, ht, (Real.sqrt_lt' hr₀).2 (by linarith [ht.2]), fun n ↦ f n ∘ (σ n).symm, X, hX,
    fun n ↦ ⟨hf' n, hMS n,
      (BoundarylessModel.isRegularValue_comp_homeomorph_symm_iff _ t).2 (hreg n), ?_,
      fun q hq ↦ ?_⟩⟩
  · rw [← hlt n]
    rfl
  · simp only [Function.comp_apply, σ, Homeomorph.symm_apply_apply]
    exact hclose n q (mem_cyclicDiscreteEnergyStrictSublevel.1 hq).le

end Region

/-! ### DG Morse data -/

section Datum

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
  (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-- **The region over a union of path components of the free loop space is a sublevel region** of
every DG Morse datum whose Morse function has the energy carrier as strict sublevel at some
level. -/
theorem _root_.TauCeti.DGMorseRegionDatum.isSublevelRegion_freeLoopRegion {c : ℝ}
    (hc : √(2 * c) < r) {n : ℕ} {S : Set (MooreFreeLoopSpace M)}
    (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) {Y : Type*} [TopologicalSpace Y]
    {φ : C(freeLoopRegion hr hc n S, Y)} {y₀ : Y} {k : Type} [CommRing k]
    (D : DGMorseRegionDatum (Fin (n + 1) → E) φ y₀ k) {b : ℝ}
    (hD : {q | D.morseFunction q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c) :
    D.IsSublevelRegion :=
  DGMorseRegionDatum.isSublevelRegion_iff.2
    ⟨b, hD ▸ fun _ hq ↦ ((mem_freeLoopRegion hr hc).1 hq).choose,
      fun _ hq _ hq' ↦ mem_freeLoopRegion_of_joinedIn hr hc hS (hD ▸ hq') hq⟩

variable (k : Type) [CommRing k] (γ₀ : MooreFreeLoopSpace M)

/-- **DG Morse data on the energy carriers of the free loop space.** Let `M` be a closed Riemannian
manifold, `c` a cut-off with `√(2c) < r` which is a regular value of the energy on `Mⁿ⁺¹`, and `γ₀`
a free loop. With coefficients in any commutative ring, the region of the energy carrier over the
path component of `γ₀` has a DG Morse datum for the closed broken geodesic map to `(𝓛M, γ₀)`, whose
Morse function has `c` as a regular value and the energy carrier as strict sublevel at `c`, and
whose chain system extends to the Latour cells. -/
theorem exists_dgMorseRegionDatum_freeLoopRegion {c : ℝ} (hc : √(2 * c) < r) {n : ℕ}
    (hreg : IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ)
      (cyclicDiscreteEnergy (X := M) (1 : Fin (n + 1) → ℝ)) c) :
    ∃ D : DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n (pathComponent γ₀)) γ₀ k,
      IsRegularValue 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ) D.morseFunction c ∧
      {q | D.morseFunction q < c} =
        (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c ∧
      D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem := by
  have hcr : c < r ^ 2 / 2 := by
    have := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hc)).1 hc
    linarith
  obtain ⟨f, hf, hfc, hlt, -⟩ := exists_isMorse_sublevel_eq_cyclicDiscreteEnergy hr (τ := 1)
    (fun _ ↦ one_pos) (c := r ^ 2 / 2) (fun _ ↦ by simp [mul_div_cancel₀]) hcr hreg one_pos
  let σ := BoundarylessModel.homeomorph (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
    (Fin (n + 1) → M)
  have hf' : {q | (f ∘ σ.symm) q < c} = σ.symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c := by
    rw [← hlt]
    rfl
  have hS : ∀ γ ∈ pathComponent γ₀, pathComponent γ ⊆ pathComponent γ₀ :=
    fun γ hγ ↦ (pathComponent_congr hγ).subset
  have hjoined (q : freeLoopRegion hr hc n (pathComponent γ₀)) :
      Joined (freeLoopRegionMap hr hc n (pathComponent γ₀) q) γ₀ :=
    Joined.symm (freeLoopRegionMap_mem hr hc q)
  obtain ⟨D, hD, hDc⟩ := DGMorseRegionDatum.exists_morseFunction_eq (k := k) (y₀ := γ₀)
    (φ := freeLoopRegionMap hr hc n (pathComponent γ₀)) ((BoundarylessModel.isMorse_iff _ f).2 hf)
    (isOpen_freeLoopRegion hr hc hS) (isSublevelSaturated_freeLoopRegion hr hc hS hf')
    fun x ↦ hjoined ⟨_, x.property⟩
  rw [← BoundarylessModel.isRegularValue_comp_homeomorph_symm_iff f c] at hfc
  exact ⟨D, by rwa [hD], by rwa [hD], hDc⟩

/-- **DG Morse data on all finite approximations of the free loop space, at one level.** On a closed
Riemannian manifold, with coefficients in any commutative ring, every interval `(a, b)` with
`2 b ≤ r²` contains a level `t` such that, for every number `n + 1` of vertices, the region of the
energy carrier `{E < t} ⊆ Mⁿ⁺¹` over the path component of `γ₀` has a DG Morse datum for the closed
broken geodesic map to `(𝓛M, γ₀)`, whose Morse function has `t` as a regular value and the energy
carrier as strict sublevel at `t`, and whose chain system extends to the Latour cells. -/
theorem exists_forall_exists_dgMorseRegionDatum_freeLoopRegion {a b : ℝ}
    (hab : a < b) (hb : 2 * b ≤ r ^ 2) :
    ∃ t ∈ Ioo a b, ∃ ht : √(2 * t) < r, ∀ n : ℕ,
      ∃ D : DGMorseRegionDatum (Fin (n + 1) → E)
        (freeLoopRegionMap hr ht n (pathComponent γ₀)) γ₀ k,
        IsRegularValue 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ) D.morseFunction t ∧
        {q | D.morseFunction q < t} =
          (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 t ∧
        D.isAdapted.ExtendsToLatourCells D.level_ne D.chainSystem := by
  have hr₀ : 0 < r := by simpa using (hr γ₀.basepoint).zero_mem
  obtain ⟨t, ht, _, h⟩ :=
    exists_forall_isMorse_sublevel_eq_cyclicDiscreteEnergy_one hr hab hb one_pos
  exact ⟨t, ht, (Real.sqrt_lt' hr₀).2 (by linarith [ht.2]), fun n ↦
    exists_dgMorseRegionDatum_freeLoopRegion hr k γ₀ _ (h n).1⟩

end Datum

end TauCeti.Manifold
