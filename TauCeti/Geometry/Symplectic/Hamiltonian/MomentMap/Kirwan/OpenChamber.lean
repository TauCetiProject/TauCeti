/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.TorusAction
public import TauCeti.Analysis.Convex.LocalToGlobal.Operations
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Rational

import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Invariance
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Face
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Saturation

/-!
# Kirwan convexity over the open Weyl chamber

Let a compact connected Lie group `G` act smoothly on a symplectic manifold `(M, σ)`,
with equivariant moment map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant form `B` with
trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i`, and a regular `X ∈ t`, with
closed Weyl chamber `C` and open chamber `C°`. The chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`) sends `x` to the point of `C` whose covector lies
in the coadjoint orbit of `μ x`. Kirwan's convexity theorem says that for compact connected `M`
the image of `μ₊` is a rational convex polytope and its fibres are connected. This file proves the
part of the theorem over the open chamber.

* **Local convexity.** Every point `x` with `μ₊ x ∈ C°` lies in a convexity chart of `μ₊`, read in
  `𝔤*` through `p ↦ B p` (`TauCeti.IsRootPlaneDecomposition.exists_isConvexChart_chamberMap`):
  near `x`, `μ₊` is open onto a convex set and has preconnected fibres.
* **Convexity on components.** If the chamber map into `t` is proper, as it is for compact `M`,
  it maps each connected component of `μ₊⁻¹(C°)` onto a convex subset of `t`. Its fibres in such a
  component are preconnected.

The local charts come from the symplectic cross-section. The entire connected group preserves
`σ` because the exponentials act by Hamiltonian flows
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_of_mem_connectedComponent`).
The principal cross-section `Y = {y | μ y = B p for some p ∈ C°}` is the cross-section
`{x ∈ Z | μ x ∈ 𝔪°}` of a `T`-invariant open set `Z`
(`TauCeti.IsRootPlaneDecomposition.exists_opens_forall_mem_crossSection_iff`). It is a symplectic
submanifold carrying Hamiltonian torus data with moment map `y ↦ μ y ∘ dι`, where `dι` is the
differential of the inclusion of `T`
(`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`).
The torus convexity theorem gives convexity charts of this torus moment map
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`). On all of `Y` we have `μ y = B (μ₊ y)`.
Since `p ↦ (B p) ∘ dι` is an isomorphism from `t` onto the dual of the Lie algebra of `T`, every
such chart `V ⊆ Y` is a convexity chart of the chamber map read in the torus.
Its saturation `G • V` is open
(`isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq`, in the namespace
`TauCeti.IsRootPlaneDecomposition`): it is the complement in `μ₊⁻¹(C°)` of the saturation of
`Y \ (T • V)`, by the stabilizer comparison `g • y = h • y' → h⁻¹ g ∈ T` for points of `Y`, and that
saturation is the trace on `μ₊⁻¹(C°)` of the saturation of a closed set under the compact group
`G` (`isClosed_setOf_apply_eq_chamberMap`). Since `μ₊` is `G`-invariant and `G` is connected,
`G • V` is a convexity chart of `μ₊` (`TauCeti.IsConvexChart.univ_smul_image`).

**Rational local cones.** Near a point `x` over `C°`, the image of `μ₊` is a rational polyhedral
cone at `μ₊ x` (`TauCeti.IsRootPlaneDecomposition.exists_finset_map_nhds_eq_nhdsWithin_chamberMap`):
`μ₊` maps the neighbourhood filter of `x` onto that of `μ₊ x` within
`{p ∈ t | B (μ₊ x) ξ ≤ B p ξ}` for finitely many `ξ ∈ t` with `exp (2π ξ) = 1`. On the torus
side this is the local cone theorem for the cross-section: near the point `y₀` of the principal
cross-section in the orbit of `x`, the torus moment map is a rational polyhedral cone for the
period lattice of `T` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_finset_map_nhds_eq_nhdsWithin`).
The chamber map near `x` and the torus moment map near `y₀` have the same image filter, because
both are read off the common image of the charts `V` and `G • V` above
(`TauCeti.IsConvexChart.map_nhds_eq_nhdsWithin_image`). Transporting along `p ↦ (B p) ∘ dι` turns
the period lattice of `T` into its image `{ξ ∈ t | exp (2π ξ) = 1}` under `dι`. The facet
normals of the Kirwan polytope lie in the same lattice; this is proved, without using these local
cones, in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Rational`.

The global statements, convexity and preconnected fibres of a proper `μ₊` on each connected
component of `μ₊⁻¹(C°)`, are the case `p = X` of convexity over the open star of a face
(`TauCeti.IsRootPlaneDecomposition.convex_image_connectedComponentIn_chamberMap_of_apply_eq_zero`
in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Face`), where the face condition is
empty. Whether `μ₊⁻¹(C°)` is itself connected is not treated here: it needs the principal face of
the image.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `exists_isConvexChart_coe_chamberMap` and `exists_isConvexChart_chamberMap`: local convexity
  over the open chamber, in the torus Lie algebra and in the ambient dual, respectively.
* `exists_finset_map_nhds_eq_nhdsWithin_chamberMap`: over the open chamber, the chamber map is
  locally a rational polyhedral cone.
* `convex_image_connectedComponentIn_chamberMap_of_isProperMap`: a proper chamber map has convex
  image on every connected component of `μ₊⁻¹(C°)`.
* `isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_isProperMap`:
  its fibres there are preconnected.
* `convex_image_connectedComponentIn_chamberMap` and
  `isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton`: the compact cases.

## References

* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
* J. Hilgert, K.-H. Neeb, W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Mathematica 94 (1994), 129–180, Sections 3 and 4.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
-/

public section

noncomputable section

open Module (Dual finrank)
open Filter Set Topology
open scoped Real
open scoped Manifold ContDiff Pointwise

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie
open scoped IsMulCommutative

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

-- Use the module topology on the algebraic dual in the chamber-map continuity lemmas.
private local instance : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _

private local instance : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)}

variable {ι : Type*} {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → Module.End ℝ (F i)}

/-! ### Convexity charts on the cross-section -/

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M]

/-- **Convexity charts and rational local cones of the torus moment map of the cross-section.**
If the cross-section `{x ∈ Z | μ x ∈ 𝔪°}` lies over the open chamber, it carries Hamiltonian
torus data, so its torus moment map `fT : y ↦ μ y ∘ dι` has a convexity chart at every point, and
near every point `y₀` its image is the rational polyhedral cone at `fT y₀` cut out by finitely many
vectors of the period lattice of `T`. -/
private theorem exists_isConvexChart_and_exists_finset_map_nhds_crossSection
    [Finite ι] (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (d : EmbeddedLieSubgroupData I T F') (Z : TopologicalSpace.Opens M)
    (hZ : ∀ g ∈ T, ∀ y ∈ Z, g • y ∈ Z) {X : t}
    (hZY : ∀ y ∈ Z, μ y ∈ (⨆ i, F i).dualAnnihilator → ∃ p ∈ openChamber α X, μ y = B p)
    (y₀ : {x : M // x ∈ Z ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) :
    letI := hT.isMulCommutative
    letI := d.chartedSpace
    letI := d.finiteDimensional
    letI := d.lieGroup
    let fT := fun y : {x : M // x ∈ Z ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} ↦
      (LinearMap.toContinuousLinearMap
        ((μ y).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F')
    (∃ W, y₀ ∈ W ∧ IsConvexChart fT W) ∧
    ∃ s : Finset (periodLattice 𝓘(ℝ, F') T),
      map fT (𝓝 y₀) = 𝓝[{ν | ∀ n ∈ s, fT y₀ (periodLatticeMap 𝓘(ℝ, F') T n) ≤
        ν (periodLatticeMap 𝓘(ℝ, F') T n)}] (fT y₀) := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  have := hT.isMulCommutative
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, F') ∞
  obtain ⟨_, hp₀, -⟩ := hZY y₀ y₀.property.1 y₀.property.2
  have hα := ne_zero_of_forall_apply_ne_zero (apply_ne_zero_of_mem_openChamber hp₀)
  have hreg := hD.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber h hB
    hσ.isNondegenerate Z hZY
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E' -
      finrank ℝ (⨆ i, F i : Submodule ℝ (GroupLieAlgebra I G)) = n := ⟨_, rfl⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := hD.crossSectionMulAction hB hsep ht hα h.apply_smul Z hZ
  have := hD.contMDiffSMul_crossSection h hB hsep ht hα Z hZ hreg hn d.contMDiff_subtypeVal
  have hHam := hD.hamiltonianTorusData_crossSection h hB hsep ht hα Z hZ hreg hn
    d.contMDiff_subtypeVal
    (fun g hg ↦ h.toIsMomentMap.mpullback_smul_of_mem_connectedComponent hσ.isClosed
      (hT.isConnected.isPreconnected.subset_connectedComponent T.one_mem hg))
  have hp : ∀ y ∈ Z, μ y ∈ (⨆ i, F i).dualAnnihilator → ∃ p : t, μ y = B p ∧ ∀ i, α i p ≠ 0 :=
    fun y hy hyμ ↦ (hZY y hy hyμ).imp fun _ hp ↦ ⟨hp.2, apply_ne_zero_of_mem_openChamber hp.1⟩
  have hsymp := h.isSymplectic_mpullback_coe_crossSection (fun y _ _ ↦ h.momentCocycle_eq_zero y)
    (hD.forall_eq_zero_of_forall_apply_lie_eq_zero
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hp) hn hσ
  obtain ⟨s, -, hs⟩ := hHam.toIsMomentMap.exists_finset_map_nhds_eq_nhdsWithin hsymp
    hHam.mpullback_smul (isIntegralLattice_periodLatticeMap 𝓘(ℝ, F') T)
    (fun n ↦ (mulInvariantExp_two_pi_smul_eq_one_iff 𝓘(ℝ, F') T _).2 (mem_range_self n)) y₀
  -- Evaluating the continuous torus covector agrees with evaluating its underlying linear form.
  exact ⟨hHam.toIsMomentMap.exists_isConvexChart hsymp hHam.mpullback_smul y₀, s, hs⟩

/-! ### Passing to the ambient manifold -/

variable [CompactSpace G] [ConnectedSpace G] [IsMulCommutative T] [Finite ι]
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

/-- An open piece of the principal cross-section has open saturation over the open chamber.
The cross-section may be given by any predicate defining that same subset. -/
private theorem isOpen_univ_smul_image_val_and_subset
    {N : Type*} [TopologicalSpace N] [MulAction G N] [ContinuousSMul G N]
    {ν : N → Dual ℝ (GroupLieAlgebra I G)} (hνc : Continuous ν)
    (hν : ∀ (g : G) (x : N), ν (g • x) = coadjointRepresentation ℝ I G g (ν x))
    {Y : N → Prop} (hY : {x | Y x} = {x | ∃ p ∈ openChamber α X, ν x = B p})
    {W : Set (Subtype Y)} (hW : IsOpen W) :
    IsOpen ((univ : Set G) • (Subtype.val '' W)) ∧
      (univ : Set G) • (Subtype.val '' W) ⊆
        {y | ((hD.chamberMap hT hB hsep hF ht hX ν y : closedChamber α X) : t) ∈
          openChamber α X} := by
  obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hW
  rw [← hOW, image_preimage_eq_inter_range, Subtype.range_val_subtype, hY]
  refine ⟨hD.isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq hT.isTorus hB hsep hF
    ht hνc hν hOo, ?_⟩
  intro y hy
  obtain ⟨g, -, p, hp, hy⟩ := Set.mem_univ_smul_iff.mp hy
  exact (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hν).mpr ⟨g, p, hp, hy⟩

-- The tangent Lie algebra is the tangent space at the identity, definitionally the model
-- space. Use its norm to apply the local-to-global principle directly in the subspace `t`.
private local instance : NormedAddCommGroup (GroupLieAlgebra I G) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)

/-- **Transport from the principal cross-section.** The chamber map, regarded as a map into
`t`, admits a convexity chart around every point over the open chamber. In coordinates given
by the inclusion differential, the image filter at this point agrees with the image filter of
the torus moment map on the cross-section, giving the same rational local cone. -/
private theorem exists_isConvexChart_and_map_nhds_chamberMap
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (d : EmbeddedLieSubgroupData I T F') {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    letI := d.chartedSpace
    letI := d.finiteDimensional
    letI := d.lieGroup
    let ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
    ∃ U ⊆ ch ⁻¹' openChamber α X, x ∈ U ∧ IsConvexChart ch U ∧
      ∃ Ψ : t ≃L[ℝ] StrongDual ℝ F',
        (∀ p : t, Ψ p = LinearMap.toContinuousLinearMap
          ((B p).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap)) ∧
        ∃ s : Finset (periodLattice 𝓘(ℝ, F') T),
          map (Ψ ∘ ch) (𝓝 x) =
            𝓝[{ν | ∀ n ∈ s, Ψ (ch x) (periodLatticeMap 𝓘(ℝ, F') T n) ≤
              ν (periodLatticeMap 𝓘(ℝ, F') T n)}] (Ψ (ch x)) := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  let ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  obtain ⟨Ψ, hΨ⟩ := d.exists_continuousLinearEquiv_comp_groupLieAlgebraMap ht
    (hD.separatingLeft_restrict (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
      (ne_zero_of_forall_apply_ne_zero hX))
  set dι := (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
  obtain ⟨Z, hZ, hZY⟩ := hD.exists_opens_forall_mem_crossSection_iff hB hsep ht hX
    h.apply_smul (fun ξ ↦ (h.contMDiff ξ).continuous)
  obtain ⟨g, q, hq, hgx⟩ := (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX
    h.apply_smul).mp hx
  let Y := {x : M // x ∈ Z ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}
  let y₀ : Y := ⟨g • x, (hZY _).mpr ⟨q, hq, hgx⟩⟩
  obtain ⟨⟨W, hy₀, hW⟩, s, hs⟩ := hD.exists_isConvexChart_and_exists_finset_map_nhds_crossSection
    hT.isTorus hB hsep ht h hσ d Z hZ (fun y hy hμ ↦ (hZY y).mp ⟨hy, hμ⟩) y₀
  obtain ⟨hopen, hsub⟩ := hD.isOpen_univ_smul_image_val_and_subset hT hB hsep hF ht hX
    h.toIsMomentMap.continuous h.apply_smul (Set.ext hZY) hW.isOpen
  have hfM (g : G) (y : M) : (Ψ ∘ ch) (g • y) = (Ψ ∘ ch) y := by
    simp only [ch, Function.comp_apply, hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul]
  have hfMc : Continuous (Ψ ∘ ch) := Ψ.continuous.comp
    (hD.continuous_chamberMap hT hB hsep hF ht hX h.toIsMomentMap.continuous).subtypeVal
  have hfT : (fun y : Y ↦ (LinearMap.toContinuousLinearMap ((μ y).comp dι) : StrongDual ℝ F')) =
      (Ψ ∘ ch) ∘ Subtype.val := funext fun y ↦ by
    obtain ⟨p, hp, hyp⟩ := (hZY y).mp y.property
    simp only [ch, Function.comp_apply, hΨ, hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX
      (openChamber_subset_closedChamber hp) hyp]
    exact congrArg (fun ν ↦ (LinearMap.toContinuousLinearMap (ν.comp dι) : StrongDual ℝ F')) hyp
  -- The representative y₀ projects to g • x, so x belongs to the saturation of W.
  have hxU : x ∈ (univ : Set G) • (Subtype.val '' W) :=
    Set.mem_univ_smul_iff.mpr ⟨g, y₀, hy₀, rfl⟩
  rw [hfT] at hW hs
  have hU := hW.univ_smul_image continuous_subtypeVal hfM hopen
  refine ⟨_, hsub, hxU, (hU.continuousLinearEquiv_comp Ψ.symm).congr
    (fun y _ ↦ Ψ.symm_apply_apply (ch y)), Ψ, hΨ, s, ?_⟩
  rw [hU.map_nhds_eq_nhdsWithin_image hfMc.continuousOn hxU,
    image_univ_smul_of_forall_apply_smul_eq hfM, ← image_comp]
  have hyx : ((Ψ ∘ ch) ∘ Subtype.val) y₀ = (Ψ ∘ ch) x := hfM g x
  rw [hW.map_nhds_eq_nhdsWithin_image (hfMc.comp continuous_subtypeVal).continuousOn hy₀,
    hyx] at hs
  exact hs

/-- **Local convexity in the torus Lie algebra.** The chamber map viewed in `t` admits
convexity charts contained in the preimage of the open chamber. -/
theorem exists_isConvexChart_coe_chamberMap (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    letI : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
    letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
    let ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
    ∃ U ⊆ ch ⁻¹' openChamber α X, x ∈ U ∧ IsConvexChart ch U := by
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed
  obtain ⟨U, hUZ, hxU, hU, -⟩ :=
    exists_isConvexChart_and_map_nhds_chamberMap hD hT hB hsep hF ht hX h hσ d hx
  exact ⟨U, hUZ, hxU, hU⟩

/-- **Local convexity of the chamber map over the open chamber.** Let a compact connected Lie group
`G` act smoothly on a symplectic manifold `(M, σ)`, with equivariant moment map `μ`,
and let `μ₊` be its chamber map for a maximal torus `T`. Every point `x` whose chamber map lies in
the open Weyl chamber `C°` lies in a convexity chart, contained in `μ₊⁻¹(C°)`, of the map
`y ↦ B (μ₊ y)` read in the continuous dual `𝔤*`: near `x`, the chamber map is open onto a convex
set, with preconnected fibres. -/
theorem exists_isConvexChart_chamberMap (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    ∃ U ⊆ {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber α X},
      x ∈ U ∧ IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap
        (B (hD.chamberMap hT hB hsep hF ht hX μ y : t)) : StrongDual ℝ E)) U := by
  obtain ⟨U, hUZ, hxU, hU⟩ := hD.exists_isConvexChart_coe_chamberMap hT hB hsep hF ht hX h hσ hx
  let Lβ : t →ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ B ∘ₗ t.subtype
  have hLβ : Function.Injective Lβ :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.comp
      (hsep.injective.comp Subtype.val_injective)
  let L : t →L[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap Lβ
  -- Read the chart with the local norm instances, definitionally the model-space norms
  -- used in the statement of `exists_isConvexChart_coe_chamberMap`.
  have hchart : IsConvexChart
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) U := hU
  -- The underlying function of `L` is `Lβ`, so its composite is the required covector map.
  exact ⟨U, hUZ, hxU, hchart.continuousLinearMap_comp L hLβ⟩

/-! ### Rational local cones -/

-- Reducing the chart model generated by the closed subgroup theorem is expensive here,
-- so perform the cone transport for an arbitrary choice of embedding data.
/-- Rational local cones of the chamber map over the open chamber, for a Lie group structure `d`
on the torus: near a point `x` with `μ₊ x ∈ C°`, the chamber map is the polyhedral cone at `μ₊ x`
cut out, through `B`, by the images under `dι` of finitely many vectors of the period lattice of
`T`. -/
private theorem exists_finset_map_nhds_eq_nhdsWithin_chamberMap_of_embeddedLieSubgroupData
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (d : EmbeddedLieSubgroupData I T F') {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    ∃ s : Finset (GroupLieAlgebra I G),
      (∀ ξ ∈ s, ξ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ξ) = 1) ∧
      map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (𝓝 x) =
        𝓝[{p : t | ∀ ξ ∈ s,
            B ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ξ ≤ B p ξ}]
          ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) := by
  classical
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, F') ∞
  set dι := (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
  set ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  set ℓ := periodLatticeMap 𝓘(ℝ, F') T
  obtain ⟨-, -, -, -, Ψ, hΨ, s, hs⟩ :=
    exists_isConvexChart_and_map_nhds_chamberMap hD hT hB hsep hF ht hX h hσ d hx
  refine ⟨s.image fun n ↦ dι (ℓ n), Finset.forall_mem_image.2 fun n _ ↦ ⟨?_, ?_⟩, ?_⟩
  · have hrange : LinearMap.range dι = t := ht ▸ d.range_groupLieAlgebraMap_subtype_eq_map
    exact hrange ▸ LinearMap.mem_range_self dι _
  · -- The inclusion of `T` intertwines the exponentials, and `exp_T (2π ℓ n) = 1`.
    have hexp := d.subtypeVal.map_mulInvariantExp ((2 * π) • ℓ n)
    -- Discard the `T2Space` instances bound by `let` in the statement of `map_mulInvariantExp`.
    dsimp only at hexp
    rw [(mulInvariantExp_two_pi_smul_eq_one_iff 𝓘(ℝ, F') T _).2 (mem_range_self n), map_one,
      EmbeddedLieSubgroupData.toMonoidHom_subtypeVal] at hexp
    exact (congrArg _ (map_smul dι (2 * π) (ℓ n)).symm).trans hexp.symm
  · -- Pull the cone in the dual of the Lie algebra of `T` back along the isomorphism `Ψ`.
    have hK : {p : t | ∀ ξ ∈ s.image fun n ↦ dι (ℓ n), B (ch x) ξ ≤ B p ξ} =
        Ψ ⁻¹' {ν | ∀ n ∈ s, Ψ (ch x) (ℓ n) ≤ ν (ℓ n)} := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage, Finset.forall_mem_image, hΨ]
      -- `LinearMap.toContinuousLinearMap f` acts on `F'`, and `f` on `GroupLieAlgebra 𝓘(ℝ, F') T`,
      -- which is `F'` by definition; `LinearMap.coe_toContinuousLinearMap'` cannot see through it.
      rfl
    have hΨe : IsEmbedding Ψ := Ψ.toHomeomorph.isEmbedding
    refine Filter.map_injective Ψ.injective ?_
    rw [Filter.map_map, hK, hΨe.map_nhdsWithin_eq, image_preimage_eq _ Ψ.surjective]
    exact hs

/-- **Rational local cones of the chamber map over the open chamber.** Let a compact connected Lie
group `G` act smoothly on a symplectic manifold `(M, σ)`, with equivariant moment map
`μ`, and let `μ₊` be its chamber map for a maximal torus `T`, with Lie algebra `t`. Near a point
`x` with `μ₊ x` in the open Weyl chamber `C°`, the image of `μ₊` is a rational polyhedral cone at
`μ₊ x`: there are finitely many vectors `ξ ∈ t` of the integral lattice, `exp (2π ξ) = 1`, such that
`μ₊` maps the neighbourhood filter of `x` onto the neighbourhood filter of `μ₊ x` within
`{p ∈ t | B (μ₊ x) ξ ≤ B p ξ for every ξ}`. So near `x` the image of `μ₊` lies in this cone, and
`μ₊` maps every neighbourhood of `x` onto a neighbourhood of `μ₊ x` in it. Read in `t*` through
`p ↦ B p`, the inward normals `ξ` of the cone lie in the integral lattice of `T`. -/
theorem exists_finset_map_nhds_eq_nhdsWithin_chamberMap
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    ∃ s : Finset (GroupLieAlgebra I G),
      (∀ ξ ∈ s, ξ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ξ) = 1) ∧
      map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (𝓝 x) =
        𝓝[{p : t | ∀ ξ ∈ s,
            B ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ξ ≤ B p ξ}]
          ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) :=
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed
  exists_finset_map_nhds_eq_nhdsWithin_chamberMap_of_embeddedLieSubgroupData hD hT hB hsep hF ht
    hX h hσ d hx

/-! ### Convexity and preconnected fibres on each component -/

/-- **Convexity for a proper chamber map.** If the chamber map into the Lie algebra of
the maximal torus is proper, its image on each connected component over the open chamber
is convex. -/
theorem convex_image_connectedComponentIn_chamberMap_of_isProperMap
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    (x₀ : M) :
    Convex ℝ ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ''
      connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) :
        t) ∈ openChamber α X} x₀) := by
  -- No root vanishes at `X`, so this is the face theorem at `p = X`, with an empty face condition.
  rw [← openChamber_subtype_of_forall hX]
  exact hD.convex_image_connectedComponentIn_chamberMap_of_apply_eq_zero hT hB hsep hF ht hX h hσ
    hproper (p := X) (fun _ _ i hi ↦ absurd hi (hX i)) x₀

/-- **Preconnected fibres of a proper chamber map.** If the chamber map into the Lie algebra of
the maximal torus is proper, its fibres within each connected component over the open chamber
are preconnected. -/
theorem isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_isProperMap
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    (x₀ : M) (p : t) :
    IsPreconnected (connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y :
        closedChamber α X) : t) ∈ openChamber α X} x₀ ∩
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {p}) := by
  -- No root vanishes at `X`, so this is the face theorem at `p = X`, with an empty face condition.
  rw [← openChamber_subtype_of_forall hX]
  exact hD.isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_apply_eq_zero
    hT hB hsep hF ht hX h hσ hproper (p := X) (fun _ _ i hi ↦ absurd hi (hX i)) x₀ p

/-- **Kirwan convexity over the open Weyl chamber.** Let a compact connected Lie group `G` act
smoothly on a compact symplectic manifold `(M, σ)`, with equivariant moment map `μ`, and
let `μ₊ : M → C` be its chamber map for a maximal torus `T` and a closed Weyl chamber `C` with
interior `C°`. Then `μ₊` maps every connected component of `μ₊⁻¹(C°)` onto a convex subset of
`t`. -/
theorem convex_image_connectedComponentIn_chamberMap [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) (x₀ : M) :
    Convex ℝ ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ''
      connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) :
        t) ∈ openChamber α X} x₀) :=
  hD.convex_image_connectedComponentIn_chamberMap_of_isProperMap
    hT hB hsep hF ht hX h hσ
    (hD.continuous_chamberMap hT hB hsep hF ht hX
      h.toIsMomentMap.continuous).subtypeVal.isProperMap x₀

/-- **Preconnected fibres of the chamber map over the open Weyl chamber.** Let a compact connected
Lie group `G` act smoothly on a compact symplectic manifold `(M, σ)`, with equivariant
moment map `μ`, and let `μ₊` be its chamber map for a maximal torus `T`. On every connected
component of the preimage `μ₊⁻¹(C°)` of the open Weyl chamber, the fibres of `μ₊` are
preconnected. -/
theorem isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) (x₀ : M) (p : t) :
    IsPreconnected (connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y :
        closedChamber α X) : t) ∈ openChamber α X} x₀ ∩
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {p}) :=
  hD.isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_isProperMap
    hT hB hsep hF ht hX h hσ
    (hD.continuous_chamberMap hT hB hsep hF ht hX
      h.toIsMomentMap.continuous).subtypeVal.isProperMap x₀ p

end TauCeti.IsRootPlaneDecomposition
