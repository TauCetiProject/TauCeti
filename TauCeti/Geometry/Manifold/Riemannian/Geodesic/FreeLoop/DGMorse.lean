/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Sublevel
import TauCeti.Geometry.Manifold.Morse.ModelTransport
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Morse

/-!
# DG Morse data on the finite approximations of the free loop space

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
at `c` (`TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`), with coefficients in a ring
whose only unit is `1`, such as `ZMod 2`. By Sard's theorem every interval below `r² / 2` contains
one level `t` at which this holds for all numbers of vertices
(`TauCeti.Manifold.exists_forall_exists_dgMorseRegionDatum_freeLoopRegion`).

The power `Mⁿ⁺¹` is modelled on the model space of `M`, through a product model with corners, while
the DG Morse complex is defined for manifolds charted on a vector space. The region is therefore
a subset of the self-modelled copy `TauCeti.BoundarylessModel` of `Mⁿ⁺¹`, which has the same points,
the same Morse functions and the same critical points.

## Main definitions

* `TauCeti.Manifold.freeLoopRegion`: the part of an energy carrier whose broken geodesics lie in a
  set of free loops.
* `TauCeti.Manifold.freeLoopRegionMap`: the broken geodesic map on this region.

## Main results

* `TauCeti.Manifold.isOpen_freeLoopRegion`, `TauCeti.Manifold.isSublevelSaturated_freeLoopRegion`:
  over a union of path components of `𝓛M`, the region is open and saturated.
* `TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`: DG Morse data at a regular value.
* `TauCeti.Manifold.exists_forall_exists_dgMorseRegionDatum_freeLoopRegion`: DG Morse data at a
  common level for all the approximations.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section

noncomputable section

open Bundle Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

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

private theorem freeLoopRegion_eq_image :
    freeLoopRegion hr hc n S = (↑) '' (carrierMap hr hc n ⁻¹' S) := by
  ext q
  exact ⟨fun ⟨h, hq⟩ ↦ ⟨⟨q, h⟩, hq, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩⟩

/-- **The region over a union of path components of the free loop space is saturated** for every
function whose strict sublevel at some level is the energy carrier. -/
theorem isSublevelSaturated_freeLoopRegion (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    {f : BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M) → ℝ}
    {b : ℝ} (hf : {q | f q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c) :
    IsSublevelSaturated f (freeLoopRegion hr hc n S) := by
  rw [freeLoopRegion_eq_image]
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
  rw [freeLoopRegion_eq_image]
  -- The preimage of `S` contains the path component of each of its points.
  refine hO.isOpenMap_subtypeVal _ (isOpen_iff_mem_nhds.2 fun q hq ↦
    Filter.mem_of_superset ((IsOpen.pathComponent q).mem_nhds (mem_pathComponent_self q))
      fun q' hq' ↦ hS _ hq (hq'.map (carrierMap hr hc n).continuous))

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
  (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) (k : Type) [CommRing k] [Subsingleton kˣ]
  (γ₀ : MooreFreeLoopSpace M)

/-- **DG Morse data on the energy carriers of the free loop space.** Let `M` be a closed Riemannian
manifold, `c` a cut-off with `√(2c) < r` which is a regular value of the energy on `Mⁿ⁺¹`, and `γ₀`
a free loop. With coefficients in a ring whose only unit is `1`, the region of the energy carrier
over the path component of `γ₀` has a DG Morse datum for the closed broken geodesic map to
`(𝓛M, γ₀)`, whose Morse function has the energy carrier as strict sublevel at `c`. -/
theorem exists_dgMorseRegionDatum_freeLoopRegion {c : ℝ} (hc : √(2 * c) < r) {n : ℕ}
    (hreg : IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ)
      (cyclicDiscreteEnergy (X := M) (1 : Fin (n + 1) → ℝ)) c) :
    ∃ D : DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n (pathComponent γ₀)) γ₀ k,
      {q | D.morseFunction q < c} =
        (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c := by
  have hcr : c < r ^ 2 / 2 := by
    have := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hc)).1 hc
    linarith
  obtain ⟨f, hf, -, hlt, -⟩ := exists_isMorse_sublevel_eq_cyclicDiscreteEnergy hr (τ := 1)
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
  obtain ⟨D, hD⟩ := DGMorseRegionDatum.exists_morseFunction_eq (k := k) (y₀ := γ₀)
    (φ := freeLoopRegionMap hr hc n (pathComponent γ₀)) ((BoundarylessModel.isMorse_iff _ f).2 hf)
    (isOpen_freeLoopRegion hr hc hS) (isSublevelSaturated_freeLoopRegion hr hc hS hf')
    fun x ↦ hjoined ⟨_, x.property⟩
  exact ⟨D, by rw [hD]; exact hf'⟩

/-- **DG Morse data on all finite approximations of the free loop space, at one level.** On a closed
Riemannian manifold, with coefficients in a ring whose only unit is `1`, such as `ZMod 2`, every
interval `(a, b)` with `2 b ≤ r²` contains a level `t` such that, for every number `n + 1` of
vertices, the region of the energy carrier `{E < t} ⊆ Mⁿ⁺¹` over the path component of `γ₀` has a
DG Morse datum for the closed broken geodesic map to `(𝓛M, γ₀)`, whose Morse function has the
energy carrier as strict sublevel at `t`. -/
theorem exists_forall_exists_dgMorseRegionDatum_freeLoopRegion {a b : ℝ}
    (hab : a < b) (hb : 2 * b ≤ r ^ 2) :
    ∃ t ∈ Ioo a b, ∃ ht : √(2 * t) < r, ∀ n : ℕ,
      ∃ D : DGMorseRegionDatum (Fin (n + 1) → E)
        (freeLoopRegionMap hr ht n (pathComponent γ₀)) γ₀ k,
        {q | D.morseFunction q < t} =
          (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 t := by
  have hr₀ : 0 < r := by simpa using (hr γ₀.basepoint).zero_mem
  obtain ⟨t, ht, _, h⟩ :=
    exists_forall_isMorse_sublevel_eq_cyclicDiscreteEnergy_one hr hab hb one_pos
  exact ⟨t, ht, (Real.sqrt_lt' hr₀).2 (by linarith [ht.2]), fun n ↦
    exists_dgMorseRegionDatum_freeLoopRegion hr k γ₀ _ (h n).1⟩

end Datum

end TauCeti.Manifold
