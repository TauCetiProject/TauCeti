/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Face
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.ConnectedComponents

/-!
# The orbit space of a symplectic toric manifold and the preimages of its faces

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with invariant moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a
symplectic toric manifold, and its moment polytope is `Δ = conv μ(M)`. This file identifies the
orbit space `M / G` with `Δ`, and describes the preimage of each face of `Δ` through the
stabilizers.

* **The orbit space is the moment polytope.** The moment map descends to a homeomorphism
  `M / G ≃ₜ Δ`, `[x] ↦ μ(x)`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.orbitRelQuotientHomeomorph`). It is a continuous
  bijection from a compact space onto a Hausdorff space: it is onto because the image of `μ` is
  convex (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap`), and injective
  because the fibres of `μ` are orbits
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`).
* **Free orbits lie over the interior.** The stabilizer of `x` is trivial exactly when `μ(x)` is
  an interior point of `Δ`
  (`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_iff_mem_interior_convexHull_range`), so
  under this homeomorphism the free orbits correspond to the interior of `Δ`.
* **Preimages of faces are components of fixed sets.** Write `Δ` by finitely many inequalities
  `c j ≤ ⟨y, i (u j)⟩` with inward normals `i (u j) ∈ 𝔤`, a Delzant presentation in an integral
  lattice. For a set `s` of facets, let `F_s` be the face of `Δ` cut out by them and
  `T_s = exp (span {i (u j) | j ∈ s})` the subtorus spanned by their normals. If `F_s` is nonempty,
  then `μ⁻¹(F_s)` is the connected component of the fixed set `M^{T_s}` through any of its points
  (`TauCeti.SmoothTwoForm.IsMomentMap.preimage_facetFace_eq_connectedComponentIn`).

The last statement needs both halves of the face dictionary. The isotropy algebra of `x` is
spanned by the normals of the facets through `μ(x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.toSubmodule_isotropy_eq_span_image_activeSet`), so every point
over `F_s` is fixed by `T_s`. Conversely, near a point `y` over `F_s` the facets through `μ(z)`
are among those through `μ(y)`, whose normals are linearly independent for a Delzant polytope; so a
point `z` near `y` fixed by `T_s` has every facet of `s` through `μ(z)`, and lies over `F_s`. Thus
`μ⁻¹(F_s)` is closed and relatively open in `M^{T_s}`, and it is connected, as is the preimage of
every closed connected subset of the moment image
(`TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage_of_isClosed`). A component, rather than
all of `M^{T_s}`, is the right statement: for the product `S² × S²` of two rotated spheres, with
moment polytope a square, the two opposite facets `{y₁ = 0}` and `{y₁ = 1}` have the same normal
line, so the same circle fixes the preimages of both.

## Main definitions

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.orbitRelQuotientHomeomorph`: the homeomorphism
  `M / G ≃ₜ conv μ(M)` induced by the moment map.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.coe_orbitRelQuotientHomeomorph_mk`: it sends the
  orbit of `x` to `μ(x)`.
* `TauCeti.SmoothTwoForm.IsMomentMap.preimage_facetFace_eq_connectedComponentIn`: the preimage of a
  nonempty face is a connected component of the fixed set of the subtorus spanned by its normals.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] [FaithfulSMul G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The orbit space -/

namespace HamiltonianTorusData

variable [ConnectedSpace M]

/-- The moment map, corestricted to the moment polytope `conv μ(M)`, is a quotient map whose
fibres are the orbits. -/
private theorem isQuotientMap_and_forall_iff (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    IsQuotientMap (fun y : M ↦ (⟨LinearMap.toContinuousLinearMap (μ y),
        subset_convexHull ℝ _ (mem_range_self y)⟩ : convexHull ℝ
          (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))) ∧
      ∀ x y : M, (⟨LinearMap.toContinuousLinearMap (μ x),
        subset_convexHull ℝ _ (mem_range_self x)⟩ : convexHull ℝ
          (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) =
          ⟨LinearMap.toContinuousLinearMap (μ y), subset_convexHull ℝ _ (mem_range_self y)⟩ ↔
        x ∈ MulAction.orbit G y := by
  have hq : Continuous fun y : M ↦ (⟨LinearMap.toContinuousLinearMap (μ y),
      subset_convexHull ℝ _ (mem_range_self y)⟩ : convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous.subtype_mk _
  refine ⟨hq.isClosedMap.isQuotientMap hq fun ⟨ν, hν⟩ ↦ ?_, fun x y ↦ ?_⟩
  · -- The image of `μ` is convex, so it is the whole moment polytope.
    rw [(h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq]
      at hν
    obtain ⟨y, rfl⟩ := hν
    exact ⟨y, rfl⟩
  · rw [Subtype.mk.injEq]
    refine (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.trans ?_
    exact eq_comm.trans
      ((h.apply_eq_apply_iff_exists_smul_eq hσ hdim y x).trans MulAction.mem_orbit_iff.symm)

/-- **The orbit space of a symplectic toric manifold is its moment polytope.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with invariant moment map `μ`, and with
`dim M = 2 dim G`. Then `[x] ↦ μ(x)` is a homeomorphism from the orbit space `M / G` onto the
moment polytope `conv μ(M)`, with `μ(x)` read in the continuous dual `𝔤*`. -/
def orbitRelQuotientHomeomorph (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) :
    MulAction.orbitRel.Quotient G M ≃ₜ
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  (h.isQuotientMap_and_forall_iff hσ hdim).1.orbitRelQuotientHomeomorph
    (h.isQuotientMap_and_forall_iff hσ hdim).2

/-- The orbit space homeomorphism sends the orbit of `x` to `μ(x)`. -/
@[simp]
theorem coe_orbitRelQuotientHomeomorph_mk (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    (h.orbitRelQuotientHomeomorph hσ hdim (Quotient.mk _ x) : StrongDual ℝ E) =
      LinearMap.toContinuousLinearMap (μ x) := by
  rw [orbitRelQuotientHomeomorph, IsQuotientMap.orbitRelQuotientHomeomorph_mk]
  rfl

/-- The inverse of the orbit space homeomorphism sends `μ(x)` to the orbit of `x`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_apply (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    (h.orbitRelQuotientHomeomorph hσ hdim).symm
        ⟨LinearMap.toContinuousLinearMap (μ x), subset_convexHull ℝ _ (mem_range_self x)⟩ =
      Quotient.mk _ x :=
  IsQuotientMap.orbitRelQuotientHomeomorph_symm_apply _ _ x

end HamiltonianTorusData

/-! ### Preimages of faces -/

namespace IsMomentMap

variable [T2Space G] [IsTopologicalGroup G] [PreconnectedSpace M]
  {ι N : Type*} [Finite ι] [AddCommGroup N] {i : N →+ E} {u : ι → N} {c : ι → ℝ}

omit [I.Boundaryless] in
/-- **Points over a face are fixed by its subtorus.** Let a compact commutative Lie group `G` act
smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Suppose that the moment polytope
`conv μ(M)` is cut out by finitely many inequalities `c j ≤ ⟨y, i (u j)⟩`. If `μ(y)` lies on the
face `F_s` cut out by a set `s` of facets, then `y` is fixed by the subtorus
`exp (span {i (u j) | j ∈ s})`. -/
theorem mulInvariantExp_smul_eq_of_mem_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {y : M}
    (hy : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ Toric.facetFace i u c s)
    {ξ : E} (hξ : ξ ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s)) :
    mulInvariantExp (I := I) (G := G) ξ • y = y := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  rw [Toric.facetFace_def] at hy
  -- The isotropy algebra of `y` is spanned by the normals of the facets through `μ(y)`.
  have hξy : ξ ∈ ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy y).toSubmodule := by
    rw [h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ y]
    exact Submodule.span_mono (image_mono hy.2) hξ
  have := MulAction.mem_stabilizer_iff.1 (Lie.mem_isotropy_fundamental_iff.1 hξy 1)
  -- `1 • ξ = ξ` for the module structure of `GroupLieAlgebra I G`, the type of `ξ` in `this`.
  convert this using 3
  exact congrArg _ (one_smul ℝ (show GroupLieAlgebra I G from ξ)).symm

omit [I.Boundaryless] in
/-- Near a point `y` over the face `F_s` of a Delzant moment polytope, every point fixed by the
subtorus `exp (span {i (u j) | j ∈ s})` lies over `F_s`. -/
private theorem eventually_mem_facetFace
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {y : M}
    (hy : (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ Toric.facetFace i u c s) :
    ∀ᶠ z in 𝓝 y, (∀ ξ ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s),
      mulInvariantExp (I := I) (G := G) ξ • z = z) →
        (LinearMap.toContinuousLinearMap (μ z) : StrongDual ℝ E) ∈ Toric.facetFace i u c s := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  set f : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hfc : Continuous f := h.contMDiff_toContinuousLinearMap.continuous
  have hfΔ (z : M) : f z ∈ Toric.facetPolyhedron i u c :=
    hΔ ▸ subset_convexHull ℝ _ (mem_range_self z)
  set A := activeSet (Toric.facetPairing i u) c (f y)
  -- The facets through `μ(z)`, for `z` near `y`, are among those through `μ(y)`.
  have hA : ∀ᶠ z in 𝓝 y, ∀ j, j ∈ activeSet (Toric.facetPairing i u) c (f z) → j ∈ A :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ A
      · exact Filter.Eventually.of_forall fun _ _ ↦ hj
      · have hcj : Continuous fun z ↦ f z (i (u j)) :=
          (ContinuousLinearMap.apply ℝ ℝ (i (u j))).continuous.comp hfc
        have hne : f y (i (u j)) ≠ c j := fun hy ↦ hj (by
          rw [mem_activeSet, Toric.facetPairing_apply]
          exact hy)
        filter_upwards [(isOpen_ne.preimage hcj).mem_nhds hne] with z hz hzj
        rw [mem_activeSet, Toric.facetPairing_apply] at hzj
        exact absurd hzj hz
  rw [Toric.facetFace_def] at hy
  filter_upwards [hA] with z hzA hzZ
  rw [Toric.mem_facetFace]
  refine ⟨hfΔ z, fun j hj ↦ ?_⟩
  -- The normal `i (u j)` lies in the isotropy algebra of `z`, which is spanned by the normals of
  -- the facets through `μ(z)`; the normals at `μ(y)` are independent, so `j` is one of them.
  have hjz : (i (u j) : GroupLieAlgebra I G) ∈
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy z).toSubmodule :=
    Lie.mem_isotropy_fundamental_iff.2 fun t ↦
      hzZ _ (Submodule.smul_mem _ t (Submodule.subset_span ⟨j, hj, rfl⟩))
  rw [h.toSubmodule_isotropy_eq_span_image_activeSet hσ hG hdim hΔ z] at hjz
  have hlin := hD.linearIndepOn_real_activeSet hi (hfΔ y)
  have hjB : j ∈ activeSet (Toric.facetPairing i u) c (f z) :=
    (hlin.mono hzA).mem_span_iff.1 hjz (hlin.mono (insert_subset (hy.2 hj) hzA))
  rwa [mem_activeSet, Toric.facetPairing_apply] at hjB

/-- **Preimages of faces are components of fixed sets.** Let a compact commutative Lie group `G`
act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without boundary,
preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Suppose that the moment polytope
`conv μ(M)` is the Delzant polytope of a facet presentation `c j ≤ ⟨y, i (u j)⟩` in an integral
lattice. If `μ(x)` lies on the face `F_s` cut out by a set `s` of facets, then the preimage of `F_s`
is the connected component through `x` of the set of points fixed by the subtorus
`exp (span {i (u j) | j ∈ s})`. -/
theorem preimage_facetFace_eq_connectedComponentIn
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (hi : Toric.IsIntegralLattice i)
    (hD : Toric.IsDelzant i u c)
    (hΔ : Toric.facetPolyhedron i u c =
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)))
    {s : Set ι} {x : M}
    (hx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ Toric.facetFace i u c s) :
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
        Toric.facetFace i u c s =
      connectedComponentIn {y : M | ∀ ξ ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s),
        mulInvariantExp (I := I) (G := G) ξ • y = y} x := by
  have : ConnectedSpace M := { toNonempty := ⟨x⟩ }
  -- The preimage of `F_s` is connected, closed, and relatively open in the fixed set.
  have hconn := h.isConnected_preimage_of_isClosed hσ hG
    ⟨⟨_, hx⟩, (Toric.convex_facetFace s).isPreconnected⟩ (Toric.isClosed_facetFace s) (by
      rw [← (h.convex_range_toContinuousLinearMap hσ hG).convexHull_eq, ← hΔ]
      exact Toric.facetFace_subset_facetPolyhedron s)
  set Z : Set M := {y : M | ∀ ξ ∈ Submodule.span ℝ ((fun j ↦ i (u j)) '' s),
    mulInvariantExp (I := I) (G := G) ξ • y = y}
  set P : Set M := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹'
    Toric.facetFace i u c s
  have hPc : IsClosed P :=
    (Toric.isClosed_facetFace s).preimage h.contMDiff_toContinuousLinearMap.continuous
  -- `P` is the part of `Z` in the open set `interior (P ∪ Zᶜ)`, which contains `P` since every
  -- point of `P` has a neighbourhood meeting `Z` only inside `P`.
  have hPU : P ⊆ interior (P ∪ Zᶜ) := fun y hy ↦ mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [h.eventually_mem_facetFace hσ hG hdim hi hD hΔ hy] with w hw
    exact (em (w ∈ Z)).imp hw id
  have hUZ : interior (P ∪ Zᶜ) ∩ Z = P := Subset.antisymm
    (fun w hw ↦ (interior_subset (s := P ∪ Zᶜ) hw.1).resolve_right (not_not.2 hw.2))
    fun y hy ↦ ⟨hPU hy, fun ξ hξ ↦
      h.mulInvariantExp_smul_eq_of_mem_facetFace hσ hG hdim hΔ hy hξ⟩
  exact Eq.symm <| hconn.isPreconnected.connectedComponentIn_eq_of_closure_inter_subset hx
    isOpen_interior hUZ (hPc.closure_eq.symm ▸ inter_subset_left)

end IsMomentMap

end TauCeti.SmoothTwoForm
