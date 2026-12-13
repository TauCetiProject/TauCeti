/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.TorusAction
public import TauCeti.Analysis.Convex.LocalToGlobal.Operations
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Rational
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Kirwan convexity over the open Weyl chamber

Let a compact connected Lie group `G` act on a symplectic manifold `(M, σ)` by symplectomorphisms,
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
* **Convexity on components.** For compact `M`, `μ₊` maps every connected component of `μ₊⁻¹(C°)`
  onto a convex subset of `t` (`convex_image_connectedComponentIn_chamberMap`), and its fibres in
  such a component are preconnected
  (`isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton`), both in the namespace
  `TauCeti.IsRootPlaneDecomposition`.

The local charts come from the symplectic cross-section. The principal cross-section
`Y = {y | μ y = B p for some p ∈ C°}` lies in the cross-section `{x ∈ μ₊⁻¹(C°) | μ x ∈ 𝔪°}`, a
symplectic submanifold carrying Hamiltonian torus data with moment map `y ↦ μ y ∘ dι`, where `dι`
is the differential of the inclusion of `T`
(`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`).
The torus convexity theorem gives convexity charts of this torus moment map
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`); shrinking one to the points over `C°`
and saturating it by `T` gives a `T`-invariant chart `V ⊆ Y`, on which `μ y = B (μ₊ y)`. Since
`p ↦ (B p) ∘ dι` is an isomorphism from `t` onto the dual of the Lie algebra of `T`, `V` is a
convexity chart of the chamber map read in the torus. Its saturation `G • V` is open
(`isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq`, in the namespace
`TauCeti.IsRootPlaneDecomposition`): it is the complement in `μ₊⁻¹(C°)` of the saturation of
`Y \ V`, by the stabilizer comparison `g • y = h • y' → h⁻¹ g ∈ T` for points of `Y`, and that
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
the period lattice of `T` into its image `{ξ ∈ t | exp (2π ξ) = 1}` under `dι`. These local cones
are the local input for the rationality of the Kirwan polytope, whose facet normals lie in this
lattice.

The global step is the local-to-global principle for the proper map `μ₊` on a connected component
of the preimage of the convex open set `C°`
(`IsProperMap.convex_image_connectedComponentIn_of_isConvexChart`). Whether `μ₊⁻¹(C°)` is itself
connected, and the behaviour of `μ₊` over the walls of `C`, are not treated here: they need the
principal face of the image and the cross-sections over the other faces of the chamber.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq`: saturations of `T`-invariant
  open pieces of the principal cross-section are open.
* `exists_isConvexChart_chamberMap`: local convexity of the chamber map over the open chamber.
* `exists_finset_map_nhds_eq_nhdsWithin_chamberMap`: over the open chamber, the chamber map is
  locally a rational polyhedral cone.
* `convex_image_connectedComponentIn_chamberMap`: the chamber map has convex image on every
  connected component of `μ₊⁻¹(C°)`.
* `isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton`: its fibres there are
  preconnected.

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

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)}

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {ι : Type*} [Finite ι] {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

/-! ### The saturation of an open piece of the principal cross-section -/

section Saturation

variable {M : Type*} {μ : M → Dual ℝ (GroupLieAlgebra I G)} [TopologicalSpace M] [MulAction G M]
  [ContinuousSMul G M]
  [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]
  (hμc : Continuous μ)
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))

include hD hT hB hsep hF ht hX hμ in
omit [TopologicalSpace M] [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] [ContinuousSMul G M] in
/-- The saturation of a `T`-invariant piece `O ∩ Y` of the principal cross-section `Y` is the
complement, in `μ₊⁻¹(C°)`, of the saturation of the points `y` with `μ y = B (μ₊ y)` outside `O`:
the elements of `G` carrying one point of `Y` to another lie in `T`. -/
private theorem univ_smul_inter_setOf_exists_mem_openChamber_apply_eq_eq {O : Set M}
    (hVT : ∀ g ∈ T, ∀ y ∈ O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p},
      g • y ∈ O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p}) :
    (univ : Set G) • (O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p}) =
      {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X} ∩
        ((univ : Set G) • ({y | μ y = B (hD.chamberMap hT hB hsep hF ht hX μ y : t)} ∩ Oᶜ))ᶜ := by
  ext x
  simp only [Set.mem_smul, mem_univ, true_and, mem_inter_iff, mem_compl_iff, not_exists, not_and]
  constructor
  · rintro ⟨g, y, ⟨hyO, p, hp, hyp⟩, rfl⟩
    refine ⟨?_, fun h z ⟨hz, hzO⟩ hzx ↦ hzO ?_⟩
    · rw [mem_ofPred_eq, hD.chamberMap_smul hT hB hsep hF ht hX hμ]
      exact hD.chamberMap_mem_openChamber_of_apply_eq hT hB hsep hF ht hX hp hyp
    · -- `z` lies in the principal cross-section, and `h • z = g • y` forces `z ∈ T • y ⊆ O`.
      have hzc : (hD.chamberMap hT hB hsep hF ht hX μ z : t) ∈ openChamber α X := by
        rw [← hD.chamberMap_smul hT hB hsep hF ht hX hμ h, hzx,
          hD.chamberMap_smul hT hB hsep hF ht hX hμ]
        exact hD.chamberMap_mem_openChamber_of_apply_eq hT hB hsep hF ht hX hp hyp
      have hgh := hD.inv_mul_mem_torus_of_smul_eq_smul hT hB hsep hF ht hX hμ hzc hp hz hyp hzx
      have hzy : z = (g⁻¹ * h)⁻¹ • y := by
        rw [mul_inv_rev, inv_inv, mul_smul, ← hzx, inv_smul_smul]
      exact (hzy ▸ hVT _ (T.inv_mem hgh) y ⟨hyO, p, hp, hyp⟩).1
  · rintro ⟨hx, hxC⟩
    -- Some translate `g • x` lies in the principal cross-section; not being in `C`, it is in `O`.
    obtain ⟨g, q, hq, hgx⟩ :=
      (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).mp hx
    have hgxO : g • x ∈ O := by
      by_contra hO'
      refine hxC g⁻¹ (g • x) ⟨?_, hO'⟩ (inv_smul_smul g x)
      rw [mem_ofPred_eq, hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX
        (openChamber_subset_closedChamber hq) hgx]
      exact hgx
    exact ⟨g⁻¹, g • x, ⟨hgxO, q, hq, hgx⟩, inv_smul_smul g x⟩

include hD hT hB hsep hF ht hX hμc hμ in
/-- **Saturations of open pieces of the principal cross-section are open.** Let `V = O ∩ Y` be the
trace of an open set `O` on the principal cross-section `Y = {y | μ y = B p for some p ∈ C°}`, and
let `V` be invariant under the maximal torus `T`. Then its saturation `G • V` is open. -/
theorem isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq {O : Set M} (hO : IsOpen O)
    (hVT : ∀ g ∈ T, ∀ y ∈ O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p},
      g • y ∈ O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p}) :
    IsOpen ((univ : Set G) • (O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p})) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- `G • V` is the complement, in the open set `μ₊⁻¹(C°)`, of the saturation of the rest of the
  -- cross-section. That saturation is the saturation of a closed set under the compact group `G`,
  -- and the two are disjoint because the elements of `G` carrying one point of the cross-section
  -- to another lie in `T`.
  rw [hD.univ_smul_inter_setOf_exists_mem_openChamber_apply_eq_eq hT hB hsep hF ht hX hμ hVT]
  exact (hD.isOpen_setOf_chamberMap_mem_openChamber hT hB hsep hF ht hX hμc).inter
    (((hD.isClosed_setOf_apply_eq_chamberMap hT hB hsep hF ht hX hμc).inter
      hO.isClosed_compl).smul_left_of_isCompact isCompact_univ).isOpen_compl

end Saturation

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- The image of the open Weyl chamber under a continuous linear isomorphism is open and convex. -/
private theorem isOpen_image_openChamber_and_convex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Ψ : t ≃L[ℝ] V) :
    IsOpen (Ψ '' openChamber α X) ∧ Convex ℝ (Ψ '' openChamber α X) :=
  ⟨Ψ.toHomeomorph.isOpenMap _
    (isOpen_openChamber fun i ↦ LinearMap.continuous_of_finiteDimensional (α i)),
    by simpa using convex_openChamber.linear_image Ψ.toLinearEquiv.toLinearMap⟩

/-! ### Convexity charts of the chamber map over the open chamber -/

section Charts

open scoped IsMulCommutative

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

omit [CompactSpace G] [ConnectedSpace G] [IsMulCommutative T] [Finite ι] [CompleteSpace E] in
include hD hB hsep ht hX in
/-- **The torus moment map on the covectors of `t`.** For a Lie group structure on `T` whose
inclusion `ι` into `G` has injective differential with image `t`, the map `p ↦ (B p) ∘ dι` is a
continuous linear isomorphism from `t` onto the continuous dual of the Lie algebra of `T`. -/
private theorem exists_continuousLinearEquiv_comp_groupLieAlgebraMap {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (d : EmbeddedLieSubgroupData I T F') :
    letI := d.chartedSpace
    ∃ Ψ : t ≃L[ℝ] StrongDual ℝ F', ∀ p : t,
      Ψ p = LinearMap.toContinuousLinearMap
        ((B p).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) := by
  let := d.chartedSpace
  set dι := (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
  have hrange : LinearMap.range dι = t := by
    rw [ht]
    exact d.range_groupLieAlgebraMap_subtype
  let Ψ : t →ₗ[ℝ] StrongDual ℝ F' :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F') (F' := ℝ)).toLinearMap ∘ₗ dι.dualMap ∘ₗ
      B ∘ₗ t.subtype
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    -- `B p` vanishes on `t` and on the root planes, hence everywhere.
    have ht0 : ∀ v ∈ t, B p v = 0 := fun v hv ↦ by
      rw [← hrange] at hv
      obtain ⟨ξ, rfl⟩ := hv
      -- `Ψ p ξ` is `B p (dι ξ)` by the definitions of `Ψ` and `LinearMap.dualMap`.
      exact (DFunLike.congr_fun hp ξ).trans (zero_apply _)
    have hm := hD.apply_mem_dualAnnihilator
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB)
      (ne_zero_of_forall_apply_ne_zero hX) p
    refine Subtype.val_injective (hsep.injective (LinearMap.ext fun v ↦ ?_))
    rw [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hD.sup_eq_top ▸ Submodule.mem_top (x := v))
    rw [map_add, ht0 a ha, (Submodule.mem_dualAnnihilator _).mp hm b hb, add_zero]
  have hdim : finrank ℝ t = finrank ℝ (StrongDual ℝ F') := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F') (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq, ← hrange,
      LinearMap.finrank_range_of_inj d.injective_groupLieAlgebraMap_subtype]
    -- `GroupLieAlgebra 𝓘(ℝ, F') T` is the abbreviation `TangentSpace 𝓘(ℝ, F') 1`, which is `F'`.
    rfl
  -- `Ψ.linearEquivOfInjective hinj hdim p` is `Ψ p` by `LinearMap.linearEquivOfInjective_apply`,
  -- and `Ψ p` is the stated map by the definitions of `∘ₗ` and `LinearMap.dualMap`.
  exact ⟨(Ψ.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, fun p ↦ rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] in
/-- Restricted along a linear map `dι`, a moment map is continuous into the continuous dual, on
every subtype of `M`. -/
private theorem continuous_toContinuousLinearMap_comp (h : σ.IsEquivariantMomentMap μ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (dι : F' →ₗ[ℝ] GroupLieAlgebra I G) (p : M → Prop) :
    Continuous fun y : {x // p x} ↦
      (LinearMap.toContinuousLinearMap ((μ y).comp dι) : StrongDual ℝ F') := by
  refine continuous_clm_apply.mpr fun ξ ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply]
  exact (h.contMDiff (dι ξ)).continuous.comp continuous_subtypeVal

include hD hT hB hsep hF ht hX in
/-- The open set `μ₊⁻¹(C°)` of the points whose chamber map lies in the open Weyl chamber. -/
private def openChamberOpens (h : σ.IsEquivariantMomentMap μ) : TopologicalSpace.Opens M :=
  letI : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  haveI : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  ⟨{y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈ openChamber α X},
    hD.isOpen_setOf_chamberMap_mem_openChamber hT hB hsep hF ht hX
      h.toIsMomentMap.continuous⟩

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] in
include hD hT hB hsep hF ht hX in
/-- Membership in `μ₊⁻¹(C°)`. -/
@[simp]
private theorem mem_openChamberOpens (h : σ.IsEquivariantMomentMap μ) {y : M} :
    y ∈ openChamberOpens hD hT hB hsep hF ht hX h ↔
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈ openChamber α X :=
  Iff.rfl

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] in
include hD hT hB hsep hF ht hX in
/-- The open set `μ₊⁻¹(C°)` is `G`-invariant, since the chamber map is. -/
private theorem smul_mem_openChamberOpens (h : σ.IsEquivariantMomentMap μ) (g : G) {y : M}
    (hy : y ∈ openChamberOpens hD hT hB hsep hF ht hX h) :
    g • y ∈ openChamberOpens hD hT hB hsep hF ht hX h := by
  rw [mem_openChamberOpens, hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul]
  exact (mem_openChamberOpens hD hT hB hsep hF ht hX h).mp hy

include hD hT hB hsep hF ht hX in
/-- **Convexity charts and rational local cones of the torus moment map of the cross-section.**
The cross-section `{x ∈ μ₊⁻¹(C°) | μ x ∈ 𝔪°}` is a symplectic submanifold carrying Hamiltonian
torus data, so its torus moment map `fT : y ↦ μ y ∘ dι` has a convexity chart at every point, and
near every point `y₀` its image is the rational polyhedral cone at `fT y₀` cut out by finitely many
vectors of the period lattice of `T`. -/
private theorem exists_isConvexChart_and_exists_finset_map_nhds_crossSection [T2Space M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (d : EmbeddedLieSubgroupData I T F')
    (y₀ : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
      μ x ∈ (⨆ i, F i).dualAnnihilator}) :
    letI := d.chartedSpace
    letI := d.lieGroup
    (∃ W, y₀ ∈ W ∧ IsConvexChart (fun y : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
      μ x ∈ (⨆ i, F i).dualAnnihilator} ↦ (LinearMap.toContinuousLinearMap
        ((μ y).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F'))
        W) ∧
    ∃ s : Finset (periodLattice 𝓘(ℝ, F') T),
      map (fun y : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
        μ x ∈ (⨆ i, F i).dualAnnihilator} ↦ (LinearMap.toContinuousLinearMap
          ((μ y).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F'))
        (𝓝 y₀) =
      𝓝[{ν | ∀ n ∈ s, (μ y₀).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
          (periodLatticeMap 𝓘(ℝ, F') T n) ≤ ν (periodLatticeMap 𝓘(ℝ, F') T n)}]
        (LinearMap.toContinuousLinearMap
          ((μ y₀).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap)) := by
  let := d.chartedSpace
  have := d.lieGroup
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, F') ∞
  have hα : ∀ i, α i ≠ 0 := ne_zero_of_forall_apply_ne_zero hX
  let Z := openChamberOpens hD hT hB hsep hF ht hX h
  have hZc : ∀ y ∈ Z,
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈ openChamber α X :=
    fun _ hy ↦ (mem_openChamberOpens hD hT hB hsep hF ht hX h).mp hy
  have hZ : ∀ g ∈ T, ∀ y ∈ Z, g • y ∈ Z := fun g _ _ ↦
    smul_mem_openChamberOpens hD hT hB hsep hF ht hX h g
  -- The cross-section is a symplectic submanifold with Hamiltonian torus data.
  have hreg := forall_surjective_dualRestrict_comp_differential_of_chamberMap h hD hT hB hsep hF
    ht hX hσ.isNondegenerate Z hZc
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E' -
      finrank ℝ (⨆ i, F i : Submodule ℝ (GroupLieAlgebra I G)) = n := ⟨_, rfl⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := hD.crossSectionMulAction hB hsep ht hα h.apply_smul Z hZ
  have := hD.contMDiffSMul_crossSection h hB hsep ht hα Z hZ hreg hn d.contMDiff_subtypeVal
  have hHam := hD.hamiltonianTorusData_crossSection h hB hsep ht hα Z hZ hreg hn
    d.contMDiff_subtypeVal fun g _ ↦ hσG g
  have hp : ∀ y ∈ Z, μ y ∈ (⨆ i, F i).dualAnnihilator → ∃ p : t, μ y = B p ∧ ∀ i, α i p ≠ 0 :=
    fun y hy hyμ ↦ hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX
      (hZc y hy) hyμ
  have hsymp := h.isSymplectic_mpullback_coe_crossSection (fun y _ _ ↦ h.momentCocycle_eq_zero y)
    (hD.forall_eq_zero_of_forall_apply_lie_eq_zero
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hp) hn hσ
  obtain ⟨s, -, hs⟩ := hHam.toIsMomentMap.exists_finset_map_nhds_eq_nhdsWithin hsymp
    hHam.mpullback_smul (isIntegralLattice_periodLatticeMap 𝓘(ℝ, F') T)
    (fun n ↦ (mulInvariantExp_two_pi_smul_eq_one_iff 𝓘(ℝ, F') T _).2 (mem_range_self n)) y₀
  exact ⟨hHam.toIsMomentMap.exists_isConvexChart hsymp hHam.mpullback_smul y₀, s, hs⟩

include hD hT hB hsep hF ht hX in
/-- **A torus-invariant chart in the principal cross-section.** Shrinking a convexity chart of the
torus moment map of the cross-section to the points over the open chamber and saturating it by `T`
gives a convexity chart `W'` meeting the orbit of `x`, contained in the principal cross-section
and `T`-invariant. -/
private theorem exists_isConvexChart_principalCrossSection [T2Space M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (d : EmbeddedLieSubgroupData I T F') {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    letI := d.chartedSpace
    ∃ W' : Set {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
        μ x ∈ (⨆ i, F i).dualAnnihilator},
      (∃ y₀ ∈ W', ∃ g : G, (y₀ : M) = g • x) ∧
      IsConvexChart (fun y : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
        μ x ∈ (⨆ i, F i).dualAnnihilator} ↦ (LinearMap.toContinuousLinearMap
        ((μ y).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F')) W' ∧
      (∀ y ∈ W', ∃ p ∈ openChamber α X, μ y = B p) ∧
      ∀ k ∈ T, ∀ y ∈ W', ∃ y' ∈ W', (y' : M) = k • (y : M) := by
  let := d.chartedSpace
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hα : ∀ i, α i ≠ 0 := ne_zero_of_forall_apply_ne_zero hX
  set dι := (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
  obtain ⟨Ψ, hΨ⟩ := exists_continuousLinearEquiv_comp_groupLieAlgebraMap hD hB hsep ht hX d
  let Z := openChamberOpens hD hT hB hsep hF ht hX h
  have hZ : ∀ g ∈ T, ∀ y ∈ Z, g • y ∈ Z := fun g _ _ ↦
    smul_mem_openChamberOpens hD hT hB hsep hF ht hX h g
  -- The torus acts continuously on the cross-section, preserving its moment map `fT`.
  let := hD.crossSectionMulAction hB hsep ht hα h.apply_smul Z hZ
  have := hD.continuousSMul_crossSection hB hsep ht hα h.apply_smul Z hZ
  set fT : {x : M // x ∈ Z ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} → StrongDual ℝ F' :=
    fun y ↦ LinearMap.toContinuousLinearMap ((μ y).comp dι)
  have hfTΨ (y : {x : M // x ∈ Z ∧ μ x ∈ (⨆ i, F i).dualAnnihilator}) (p : t)
      (hy : μ y = B p) : fT y = Ψ p := by
    rw [hΨ]
    exact congrArg (fun ν ↦ (LinearMap.toContinuousLinearMap (ν.comp dι) : StrongDual ℝ F')) hy
  have hfTsmul (k : T) y : fT (k • y) = fT y :=
    congrArg (fun ν ↦ (LinearMap.toContinuousLinearMap (ν.comp dι) : StrongDual ℝ F'))
      (hD.apply_coe_smul_crossSection hB hsep ht hα h.apply_smul Z hZ k y)
  -- A translate `g • x` lies in the principal cross-section; take a chart of `fT` there.
  obtain ⟨g, q, hq, hgx⟩ := (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX
    h.apply_smul).mp hx
  let y₀ : {x : M // x ∈ Z ∧ μ x ∈ (⨆ i, F i).dualAnnihilator} :=
    ⟨g • x, smul_mem_openChamberOpens hD hT hB hsep hF ht hX h g hx,
      hgx ▸ hD.apply_mem_dualAnnihilator
        (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hα q⟩
  obtain ⟨⟨W, hyW, hW⟩, -⟩ := exists_isConvexChart_and_exists_finset_map_nhds_crossSection hD hT
    hB hsep hF ht hX h hσ hσG d y₀
  -- Shrink it over the open chamber, where `μ y = B p` with `p ∈ C°`, and saturate it by `T`.
  obtain ⟨hO, hOc⟩ := isOpen_image_openChamber_and_convex (α := α) (X := X) Ψ
  have h1 := hW.inter_preimage
    (continuous_toContinuousLinearMap_comp (F' := F') h dι _).continuousOn hO hOc
  have hmemY : ∀ y, fT y ∈ Ψ '' openChamber α X → ∃ p ∈ openChamber α X, μ (y : M) = B p := by
    rintro y ⟨q', hq', hq'y⟩
    obtain ⟨p, hpy, -⟩ := hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht
      hX y.property.1 y.property.2
    refine ⟨p, ?_, hpy⟩
    rwa [Ψ.injective (hq'y.trans (hfTΨ y p hpy))] at hq'
  refine ⟨(univ : Set T) • (id '' (W ∩ fT ⁻¹' (Ψ '' openChamber α X))),
    ⟨y₀, ⟨1, mem_univ _, y₀, ⟨y₀, ⟨hyW, q, hq, (hfTΨ y₀ q hgx).symm⟩, rfl⟩, one_smul _ _⟩, g,
      rfl⟩,
    h1.univ_smul_image (f := fT) (ι := id) continuous_id hfTsmul
      (by rw [image_id]; exact h1.isOpen.smul_left), ?_, ?_⟩
  · rintro _ ⟨k, -, _, ⟨y, ⟨-, hy⟩, rfl⟩, rfl⟩
    exact hmemY _ ((hfTsmul k y).symm ▸ hy)
  · rintro k hk _ ⟨k', -, b, hb, rfl⟩
    exact ⟨(⟨k, hk⟩ : T) • k' • b, ⟨⟨k, hk⟩ * k', mem_univ _, b, hb, mul_smul _ _ b⟩,
      hD.coe_smul_crossSection hB hsep ht hα h.apply_smul Z hZ ⟨k, hk⟩ _⟩

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] in
include hD hT hB hsep hF ht hX in
/-- **The saturation of a torus-invariant open piece of the principal cross-section is open.** If
`W'` is an open `T`-invariant set of the cross-section `{x ∈ μ₊⁻¹(C°) | μ x ∈ 𝔪°}` lying over the
open chamber, then its saturation `G • W'` is open in `M`. -/
private theorem isOpen_univ_smul_image_val_principalCrossSection (h : σ.IsEquivariantMomentMap μ)
    {W' : Set {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
      μ x ∈ (⨆ i, F i).dualAnnihilator}} (hW'o : IsOpen W')
    (hW'Y : ∀ y ∈ W', ∃ p ∈ openChamber α X, μ y = B p)
    (hW'T : ∀ k ∈ T, ∀ y ∈ W', ∃ y' ∈ W', (y' : M) = k • (y : M)) :
    IsOpen ((univ : Set G) • (Subtype.val '' W')) := by
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hα : ∀ i, α i ≠ 0 := ne_zero_of_forall_apply_ne_zero hX
  -- The image of `W'` in `M` is the trace of an open set on the principal cross-section.
  obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hW'o
  have hVeq : Subtype.val '' W' = O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p} := by
    ext m
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rw [← hOW] at hy; exact hy, hW'Y y hy⟩
    · rintro ⟨hmO, p, hp, hmp⟩
      have hmZ : m ∈ openChamberOpens hD hT hB hsep hF ht hX h :=
        hD.chamberMap_mem_openChamber_of_apply_eq hT hB hsep hF ht hX hp hmp
      refine ⟨⟨m, hmZ, hmp ▸ hD.apply_mem_dualAnnihilator
        (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hα p⟩, ?_, rfl⟩
      rw [← hOW]
      exact hmO
  have hVT : ∀ k ∈ T, ∀ m ∈ Subtype.val '' W', k • m ∈ Subtype.val '' W' := by
    rintro k hk _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', hy'k⟩ := hW'T k hk y hy
    exact ⟨y', hy', hy'k⟩
  have hopen := hD.isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq hT hB hsep hF ht hX
    h.toIsMomentMap.continuous h.apply_smul hOo (hVeq ▸ hVT)
  rwa [← hVeq] at hopen

include hD hT hB hsep hF ht hX in
/-- **Convexity charts over the open chamber, read in the torus.** Let `G` act on a symplectic
manifold `(M, σ)` by symplectomorphisms with equivariant moment map `μ`, and give `T` a Lie group
structure as an embedded Lie subgroup. Every point `x` whose chamber map lies in the open Weyl
chamber lies in a convexity chart, contained in the preimage of the open chamber, of the map
`y ↦ (B (μ₊ y)) ∘ dι`, the covector of `μ₊ y` restricted along the differential `dι` of the
inclusion `T → G`. Near `x` this map has the same image filter as the torus moment map
`y ↦ μ y ∘ dι` of the cross-section near some point `y₀` of the cross-section. -/
private theorem exists_isConvexChart_comp_groupLieAlgebraMap [T2Space M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (d : EmbeddedLieSubgroupData I T F') {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    letI := d.chartedSpace
    ∃ U ⊆ {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber α X},
      x ∈ U ∧ IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap
        ((B (hD.chamberMap hT hB hsep hF ht hX μ y : t)).comp
          (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F')) U ∧
      ∃ y₀ : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
          μ x ∈ (⨆ i, F i).dualAnnihilator},
        (LinearMap.toContinuousLinearMap
            ((μ y₀).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) :
              StrongDual ℝ F') =
          LinearMap.toContinuousLinearMap ((B (hD.chamberMap hT hB hsep hF ht hX μ x : t)).comp
            (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) ∧
        map (fun y ↦ (LinearMap.toContinuousLinearMap
          ((B (hD.chamberMap hT hB hsep hF ht hX μ y : t)).comp
            (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F')) (𝓝 x) =
        map (fun y : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
            μ x ∈ (⨆ i, F i).dualAnnihilator} ↦ (LinearMap.toContinuousLinearMap
          ((μ y).comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F'))
          (𝓝 y₀) := by
  let := d.chartedSpace
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  set dι := (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
  -- The chart is the saturation `G • V` of a `T`-invariant convexity chart `V` of the torus moment
  -- map `y ↦ μ y ∘ dι` of the principal cross-section, on which `μ y = B (μ₊ y)`.
  obtain ⟨W', ⟨y₀, hy₀, g, hgx⟩, hW', hW'Y, hW'T⟩ :=
    exists_isConvexChart_principalCrossSection hD hT hB hsep hF ht hX h hσ hσG d hx
  have hopen := isOpen_univ_smul_image_val_principalCrossSection hD hT hB hsep hF ht hX h
    hW'.isOpen hW'Y hW'T
  set fM : M → StrongDual ℝ F' := fun y ↦ LinearMap.toContinuousLinearMap
    ((B (hD.chamberMap hT hB hsep hF ht hX μ y : t)).comp dι)
  set fT : {x : M // x ∈ openChamberOpens hD hT hB hsep hF ht hX h ∧
      μ x ∈ (⨆ i, F i).dualAnnihilator} → StrongDual ℝ F' :=
    fun y ↦ LinearMap.toContinuousLinearMap ((μ y).comp dι)
  have hfM (g : G) (y : M) : fM (g • y) = fM y := by
    simp only [fM, hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul]
  -- `fM` is the continuous chamber map followed by the continuous linear equivalence `Ψ`.
  obtain ⟨Ψ, hΨ⟩ := exists_continuousLinearEquiv_comp_groupLieAlgebraMap hD hB hsep ht hX d
  have hfMc : Continuous fM := (Ψ.continuous.comp (hD.continuous_chamberMap hT hB hsep hF ht hX
    h.toIsMomentMap.continuous).subtypeVal).congr fun y ↦ hΨ _
  -- On `W'`, the torus moment map is the covector of the chamber map restricted along `dι`.
  have hWeq : EqOn fT (fM ∘ Subtype.val) W' := fun y hy ↦ by
    obtain ⟨p, hp, hyp⟩ := hW'Y y hy
    simp only [fT, fM, Function.comp_apply, hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX
      (openChamber_subset_closedChamber hp) hyp]
    exact congrArg (fun ν ↦ (LinearMap.toContinuousLinearMap (ν.comp dι) : StrongDual ℝ F')) hyp
  have hxU : x ∈ (univ : Set G) • (Subtype.val '' W') :=
    ⟨g⁻¹, mem_univ _, _, ⟨y₀, hy₀, rfl⟩, (congrArg (g⁻¹ • ·) hgx).trans (inv_smul_smul g x)⟩
  have hU := (hW'.congr hWeq).univ_smul_image continuous_subtypeVal hfM hopen
  have hfMx : fT y₀ = fM x := by rw [hWeq hy₀, Function.comp_apply, hgx, hfM]
  refine ⟨(univ : Set G) • (Subtype.val '' W'), ?_, hxU, hU, y₀, hfMx, ?_⟩
  · rintro _ ⟨g', -, _, ⟨y, -, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul]
    exact (mem_openChamberOpens hD hT hB hsep hF ht hX h).mp y.property.1
  -- Both image filters are the neighbourhood filter of `fT y₀` within the common image of the
  -- two charts.
  rw [hU.map_nhds_eq_nhdsWithin_image hfMc.continuousOn hxU,
    hW'.map_nhds_eq_nhdsWithin_image
      (continuous_toContinuousLinearMap_comp (F' := F') h dι _).continuousOn hy₀,
    image_univ_smul_of_forall_apply_smul_eq hfM, ← image_comp, ← hWeq.image_eq, hfMx]

include hD hT hB hsep hF ht hX in
/-- **Local convexity of the chamber map over the open chamber.** Let a compact connected Lie group
`G` act on a symplectic manifold `(M, σ)` by symplectomorphisms, with equivariant moment map `μ`,
and let `μ₊` be its chamber map for a maximal torus `T`. Every point `x` whose chamber map lies in
the open Weyl chamber `C°` lies in a convexity chart, contained in `μ₊⁻¹(C°)`, of the map
`y ↦ B (μ₊ y)` read in the continuous dual `𝔤*`: near `x`, the chamber map is open onto a convex
set, with preconnected fibres. -/
theorem exists_isConvexChart_chamberMap [T2Space M] (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    ∃ U ⊆ {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber α X},
      x ∈ U ∧ IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap
        (B (hD.chamberMap hT hB hsep hF ht hX μ y : t)) : StrongDual ℝ E)) U := by
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed
  have := d.finiteDimensional
  obtain ⟨U, hUZ, hxU, hU, -⟩ :=
    exists_isConvexChart_comp_groupLieAlgebraMap hD hT hB hsep hF ht hX h hσ hσG d hx
  obtain ⟨Ψ, hΨ⟩ := exists_continuousLinearEquiv_comp_groupLieAlgebraMap hD hB hsep ht hX d
  -- Composing with `Ψ⁻¹` and `p ↦ B p` recovers the covector of the chamber map.
  let Lβ : t →ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ B ∘ₗ t.subtype
  have hLβ : Function.Injective Lβ :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.comp
      (hsep.injective.comp Subtype.val_injective)
  let L : StrongDual ℝ _ →L[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (Lβ ∘ₗ Ψ.symm.toLinearEquiv.toLinearMap)
  have hL (p : t) : L (Ψ p) = Lβ p := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨U, hUZ, hxU, (hU.continuousLinearMap_comp L (hLβ.comp Ψ.symm.injective)).congr
    fun y _ ↦ (congrArg L (hΨ _).symm).trans (hL _)⟩

include hD hT hB hsep hF ht hX in
/-- Rational local cones of the chamber map over the open chamber, for a Lie group structure `d`
on the torus: near a point `x` with `μ₊ x ∈ C°`, the chamber map is the polyhedral cone at `μ₊ x`
cut out, through `B`, by the images under `dι` of finitely many vectors of the period lattice of
`T`. -/
private theorem exists_finset_map_nhds_eq_nhdsWithin_chamberMap_of_embeddedLieSubgroupData
    [T2Space M] (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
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
  have := d.lieGroup
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, F') ∞
  set dι := (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap
  set ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  set ℓ := periodLatticeMap 𝓘(ℝ, F') T
  obtain ⟨Ψ, hΨ⟩ := exists_continuousLinearEquiv_comp_groupLieAlgebraMap hD hB hsep ht hX d
  -- Near `x` the chamber map, read in the torus through `Ψ`, has the image filter of the torus
  -- moment map of the cross-section near a point `y₀`, which is a rational cone at `Ψ (μ₊ x)`.
  obtain ⟨-, -, -, -, y₀, hy₀, hmap⟩ :=
    exists_isConvexChart_comp_groupLieAlgebraMap hD hT hB hsep hF ht hX h hσ hσG d hx
  obtain ⟨-, s, hs⟩ := exists_isConvexChart_and_exists_finset_map_nhds_crossSection hD hT hB hsep
    hF ht hX h hσ hσG d y₀
  rw [← hmap] at hs
  refine ⟨s.image fun n ↦ dι (ℓ n), Finset.forall_mem_image.2 fun n _ ↦ ⟨?_, ?_⟩, ?_⟩
  · -- The differential of the inclusion of `T` has image `t`.
    have hrange : LinearMap.range dι = t := by
      rw [ht]
      exact d.range_groupLieAlgebraMap_subtype
    exact hrange ▸ LinearMap.mem_range_self dι _
  · -- The inclusion of `T` intertwines the exponentials, and `exp_T (2π ℓ n) = 1`.
    have hexp := d.subtypeVal.map_mulInvariantExp ((2 * π) • ℓ n)
    -- Discard the `T2Space` instances bound by `let` in the statement of `map_mulInvariantExp`.
    dsimp only at hexp
    rw [(mulInvariantExp_two_pi_smul_eq_one_iff 𝓘(ℝ, F') T _).2 (mem_range_self n), map_one,
      EmbeddedLieSubgroupData.toMonoidHom_subtypeVal] at hexp
    exact (congrArg _ (map_smul dι (2 * π) (ℓ n)).symm).trans hexp.symm
  · -- Pull the cone in the dual of the Lie algebra of `T` back along the isomorphism `Ψ`.
    have hbase := hy₀.trans (hΨ (ch x)).symm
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
    have hfM : ⇑Ψ ∘ ch = fun y ↦ (LinearMap.toContinuousLinearMap
        ((B (hD.chamberMap hT hB hsep hF ht hX μ y : t)).comp
          (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F') :=
      funext fun y ↦ hΨ (ch y)
    rw [hfM, hs, ← hbase]
    -- The two cones agree up to the same identification of `GroupLieAlgebra 𝓘(ℝ, F') T` with `F'`.
    rfl

include hD hT hB hsep hF ht hX in
/-- **Rational local cones of the chamber map over the open chamber.** Let a compact connected Lie
group `G` act on a symplectic manifold `(M, σ)` by symplectomorphisms, with equivariant moment map
`μ`, and let `μ₊` be its chamber map for a maximal torus `T`, with Lie algebra `t`. Near a point
`x` with `μ₊ x` in the open Weyl chamber `C°`, the image of `μ₊` is a rational polyhedral cone at
`μ₊ x`: there are finitely many vectors `ξ ∈ t` of the integral lattice, `exp (2π ξ) = 1`, such that
`μ₊` maps the neighbourhood filter of `x` onto the neighbourhood filter of `μ₊ x` within
`{p ∈ t | B (μ₊ x) ξ ≤ B p ξ for every ξ}`. So near `x` the image of `μ₊` lies in this cone, and
`μ₊` maps every neighbourhood of `x` onto a neighbourhood of `μ₊ x` in it. Read in `t*` through
`p ↦ B p`, the inward normals `ξ` of the cone lie in the integral lattice of `T`. -/
theorem exists_finset_map_nhds_eq_nhdsWithin_chamberMap [T2Space M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X) :
    ∃ s : Finset (GroupLieAlgebra I G),
      (∀ ξ ∈ s, ξ ∈ t ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ξ) = 1) ∧
      map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (𝓝 x) =
        𝓝[{p : t | ∀ ξ ∈ s,
            B ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ξ ≤ B p ξ}]
          ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) :=
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed
  have := d.finiteDimensional
  exists_finset_map_nhds_eq_nhdsWithin_chamberMap_of_embeddedLieSubgroupData hD hT hB hsep hF ht
    hX h hσ hσG d hx

include hD hT hB hsep hF ht hX in
/-- The local-to-global principle on a connected component of `μ₊⁻¹(C°)`, applied to the chamber
map read in the torus: its image is convex and its fibres are preconnected. -/
private theorem convex_and_isPreconnected_connectedComponentIn [CompactSpace M] [T2Space M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (d : EmbeddedLieSubgroupData I T F') (x₀ : M) :
    Convex ℝ ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ''
      connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) :
        t) ∈ openChamber α X} x₀) ∧
    ∀ p : t, IsPreconnected (connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y :
        closedChamber α X) : t) ∈ openChamber α X} x₀ ∩
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {p}) := by
  let := d.chartedSpace
  obtain ⟨Ψ, hΨ⟩ := exists_continuousLinearEquiv_comp_groupLieAlgebraMap hD hB hsep ht hX d
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  set ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  have hch : Continuous ch := continuous_subtypeVal.comp
    (hD.continuous_chamberMap hT hB hsep hF ht hX h.toIsMomentMap.continuous)
  -- Read in the torus, `μ₊⁻¹(C°)` is the preimage of the convex open set `Ψ(C°)`.
  obtain ⟨hWo, hWc⟩ := isOpen_image_openChamber_and_convex (α := α) (X := X) Ψ
  have hZ : (Ψ ∘ ch) ⁻¹' (Ψ '' openChamber α X) = {y | ch y ∈ openChamber α X} := by
    ext y
    exact Ψ.injective.mem_set_image
  have hloc : ∀ x ∈ (Ψ ∘ ch) ⁻¹' (Ψ '' openChamber α X), ∃ U ⊆ (Ψ ∘ ch) ⁻¹' (Ψ '' openChamber α X),
      x ∈ U ∧ IsConvexChart (Ψ ∘ ch) U := by
    rw [hZ]
    intro x hx
    obtain ⟨U, hUZ, hxU, hU, -⟩ :=
      exists_isConvexChart_comp_groupLieAlgebraMap hD hT hB hsep hF ht hX h hσ hσG d hx
    exact ⟨U, hUZ, hxU, hU.congr fun y _ ↦ (hΨ _).symm⟩
  have hproper : IsProperMap (Ψ ∘ ch) := (Ψ.continuous.comp hch).isProperMap
  have h1 := hproper.convex_image_connectedComponentIn_of_isConvexChart hWo hWc hloc x₀
  have h2 := hproper.isPreconnected_connectedComponentIn_inter_preimage_singleton_of_isConvexChart
    hWo hWc hloc x₀
  rw [hZ] at h1 h2
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [image_comp] at h1
    simpa [image_image] using h1.linear_image Ψ.symm.toLinearEquiv.toLinearMap
  · have hfib : ch ⁻¹' {p} = (Ψ ∘ ch) ⁻¹' {Ψ p} := by
      ext y
      simp [Ψ.injective.eq_iff]
    rw [hfib]
    exact h2 (Ψ p)

include hD hT hB hsep hF ht hX in
/-- **Kirwan convexity over the open Weyl chamber.** Let a compact connected Lie group `G` act on
a compact symplectic manifold `(M, σ)` by symplectomorphisms, with equivariant moment map `μ`, and
let `μ₊ : M → C` be its chamber map for a maximal torus `T` and a closed Weyl chamber `C` with
interior `C°`. Then `μ₊` maps every connected component of `μ₊⁻¹(C°)` onto a convex subset of
`t`. -/
theorem convex_image_connectedComponentIn_chamberMap [CompactSpace M] [T2Space M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x₀ : M) :
    Convex ℝ ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ''
      connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) :
        t) ∈ openChamber α X} x₀) :=
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed
  have := d.finiteDimensional
  (convex_and_isPreconnected_connectedComponentIn hD hT hB hsep hF ht hX h hσ hσG d x₀).1

include hD hT hB hsep hF ht hX in
/-- **Preconnected fibres of the chamber map over the open Weyl chamber.** Let a compact connected
Lie group `G` act on a compact symplectic manifold `(M, σ)` by symplectomorphisms, with equivariant
moment map `μ`, and let `μ₊` be its chamber map for a maximal torus `T`. On every connected
component of the preimage `μ₊⁻¹(C°)` of the open Weyl chamber, the fibres of `μ₊` are
preconnected. -/
theorem isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton [CompactSpace M]
    [T2Space M] (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x₀ : M) (p : t) :
    IsPreconnected (connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y :
        closedChamber α X) : t) ∈ openChamber α X} x₀ ∩
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {p}) :=
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed
  have := d.finiteDimensional
  (convex_and_isPreconnected_connectedComponentIn hD hT hB hsep hF ht hX h hσ hσG d x₀).2 p

end Charts

end TauCeti.IsRootPlaneDecomposition
