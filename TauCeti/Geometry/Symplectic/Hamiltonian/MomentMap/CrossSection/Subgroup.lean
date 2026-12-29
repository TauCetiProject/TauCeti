/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Transverse
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Wall

import TauCeti.Geometry.Manifold.GroupAction.InvariantForm

/-!
# Subgroup actions on symplectic cross-sections

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `S` be a subspace of `𝔤`. The symplectic
cross-section along `S` is

`Y = {x ∈ M | μ(x) ∈ S°, the Kirillov form of μ(x) is nondegenerate on S}`,

an embedded symplectic submanifold of dimension `dim M - dim S`
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). This file studies the action of a subgroup `K` of `G`
whose adjoint action preserves `S` on the cross-section `{x ∈ U | μ(x) ∈ S°}` of a `K`-invariant set
`U`, such as `U = kirillovOpens S`, which gives `Y`, and the balanced product `G ×_K Y`. Unless
stated otherwise, the declarations named below are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* **The action.** The coadjoint action of `K` preserves `S°` and the nondegeneracy of Kirillov
  forms on `S` (`TauCeti.Lie.coadjointRepresentation_apply_mem_dualAnnihilator`,
  `TauCeti.Lie.eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero`), so `K` preserves
  `kirillovOpens S` (`smul_mem_kirillovOpens`) and acts on the cross-section of every `K`-invariant
  set (`crossSectionMulAction`), smoothly for a manifold structure on `K` with smooth inclusion
  when the set is open and the cross-section regular (`contMDiffSMul_crossSection`), and by
  homeomorphisms of its subspace topology (`continuousConstSMul_crossSection`).
* **The moment map.** The restriction `y ↦ μ(y) ∘ dι` of `μ` along the differential `dι` of the
  inclusion `ι : K → G` is a coadjoint-equivariant moment map of the action of `K` on the
  cross-section `Y` with the restricted form `σ|_Y` (`isEquivariantMomentMap_crossSection`).
* **The balanced product.** If `dim K + dim S = dim G`, the action map `[g, y] ↦ g • y` from
  `G ×_K Y` to `M` is a local diffeomorphism
  (`isLocalDiffeomorph_liftRightTranslation_crossSection`, proved for any smooth action of a
  closed subgroup on a regular cross-section in
  `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Transverse`).

**Cross-sections at a point of `𝔤`.** For an `Ad`-invariant form `B` with trivial left radical and
`p ∈ 𝔤`, the coadjoint stabilizer `G_p` of `B p` is the adjoint stabilizer of `p`
(`TauCeti.Lie.stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation`), so it
preserves the image `𝔪_p = ⁅p, 𝔤⁆` of `ad p`
(`TauCeti.Lie.forall_adjointContinuousLinearMap_mem_range_ad`). Its Lie algebra is the
centralizer `ker (ad p)` of `p`, so `dim G_p + dim 𝔪_p = dim G` for every embedded Lie subgroup
structure on `G_p` (`TauCeti.Lie.finrank_add_finrank_range_ad`). Hence `G_p` acts on the
cross-section `Y_p` along `𝔪_p`, with moment map the restriction of `μ` to the Lie algebra of
`G_p`, and `G ×_{G_p} Y_p → M` is a local diffeomorphism
(`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`).

For a maximal torus of a compact connected group, a root-plane decomposition `𝔤 = t + Σ P_i` and
`p` in a closed Weyl chamber, the symplectic cross-section at `p` of Guillemin–Sternberg is the
cross-section along the sum `⨆ i ∈ s, P_i` of the root planes of the roots `α_i` with
`α_i(p) ≠ 0`. It contains the fibres of `μ` over the open star of `p`
(`mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), and two points of these fibres in one `G`-orbit differ by an
element of `G_p` (`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_stabilizer_of_smul_eq_smul`). That
sum of root planes is `𝔪_p` (`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`), so these
fibres lie in `Y_p` (`mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq`, in the
namespace `TauCeti.SmoothTwoForm.IsMomentMap`). The resulting identification of
`G ×_{G_p} Y_p⁺` with the part of `M` over the open star of `p`, where `Y_p⁺` is the set of points
of `Y_p` that some `k ∈ G_p` carries over the part of the closed chamber in the open star of `p`,
is in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Wall`.

## Main definitions

* `crossSectionMulAction`: the action of `K` on the cross-section of a `K`-invariant set.
* `crossSectionSubtypeVal`: the inclusion of the cross-section into `M`, as a `K`-equivariant map.

## Main results

* `smul_mem_kirillovOpens`: `K` preserves the Kirillov locus along `S`.
* `contMDiffSMul_crossSection`: `K` acts smoothly on the cross-section.
* `continuousConstSMul_crossSection`: `K` acts on the cross-section by homeomorphisms.
* `isEquivariantMomentMap_crossSection`: the cross-section is a Hamiltonian `K`-space.
* `mpullback_smul_mpullback_coe_crossSection`: `K` preserves the restricted form when it
  preserves `σ`.
* `hamiltonianTorusData_crossSection`: if `K` preserves `σ`, the cross-section carries
  Hamiltonian torus data.
* `isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`: `G ×_{G_p} Y_p → M` is a local
  diffeomorphism.
* `isOpenMap_liftRightTranslation_crossSection_range_ad`: `G ×_{G_p} Y_p → M` is an open map.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (cross-sections over the faces of
  the chamber).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {S : Submodule ℝ (GroupLieAlgebra I G)}

namespace SmoothTwoForm.IsEquivariantMomentMap

open Lie BalancedProduct

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ) {K : Subgroup G}
  (hK : ∀ g ∈ K, ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g Z ∈ S)

/-! ### The action of `K` on the cross-section -/

section Action

include h hK

omit [FiniteDimensional ℝ E] in
/-- If the adjoint action of `K` preserves `S`, then `K` preserves the level `μ⁻¹(S°)`. -/
theorem apply_smul_mem_dualAnnihilator {g : G} (hg : g ∈ K) {x : M}
    (hx : μ x ∈ S.dualAnnihilator) : μ (g • x) ∈ S.dualAnnihilator := by
  rw [h.apply_smul]
  exact coadjointRepresentation_apply_mem_dualAnnihilator (hK _ (K.inv_mem hg)) hx

/-- If the adjoint action of `K` preserves `S`, then `K` preserves the Kirillov locus along `S`. -/
theorem smul_mem_kirillovOpens : ∀ g ∈ K, ∀ x ∈ h.kirillovOpens S, g • x ∈ h.kirillovOpens S := by
  intro g hg x hx
  rw [IsMomentMap.mem_kirillovOpens] at hx ⊢
  intro Z hZ h0
  rw [h.apply_smul] at h0
  exact eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero (hK _ hg)
    (hK _ (K.inv_mem hg)) hx hZ h0

omit [FiniteDimensional ℝ E] in
/-- **The action of `K` on a cross-section.** If the adjoint action of `K` preserves `S` and the
set `U` is `K`-invariant, then `K` acts on the cross-section `{x ∈ U | μ(x) ∈ S°}` by
`g • y = (g : G) • y`. For `U = kirillovOpens S` the set `U` is `K`-invariant by
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smul_mem_kirillovOpens`. -/
@[instance_reducible]
def crossSectionMulAction (U : Set M) (hU : ∀ g ∈ K, ∀ x ∈ U, g • x ∈ U) :
    MulAction K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} where
  smul g y := ⟨(g : G) • (y : M), hU g g.property y y.property.1,
    h.apply_smul_mem_dualAnnihilator hK g.property y.property.2⟩
  one_smul y := Subtype.ext (one_smul G (y : M))
  mul_smul g g' y := Subtype.ext (mul_smul (g : G) (g' : G) (y : M))

variable (U : Set M) (hU : ∀ g ∈ K, ∀ x ∈ U, g • x ∈ U)

omit [FiniteDimensional ℝ E] in
/-- `K` acts on the cross-section as it acts on `M`. -/
@[simp]
theorem coe_smul_crossSection (g : K) (y : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) :
    letI := h.crossSectionMulAction hK U hU
    ((g • y : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) : M) = (g : G) • (y : M) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- **The inclusion of a cross-section** `{x ∈ U | μ(x) ∈ S°}` into `M`, as a map equivariant
along the inclusion `K → G` for the action
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.crossSectionMulAction`. -/
def crossSectionSubtypeVal :
    letI := h.crossSectionMulAction hK U hU
    {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} →ₑ[((↑) : K → G)] M :=
  letI := h.crossSectionMulAction hK U hU
  { toFun := Subtype.val
    map_smul' := h.coe_smul_crossSection hK U hU }

omit [FiniteDimensional ℝ E] in
/-- The inclusion of a cross-section is `Subtype.val`. -/
@[simp]
theorem coe_crossSectionSubtypeVal : ⇑(h.crossSectionSubtypeVal hK U hU) = Subtype.val :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- `K` acts on the cross-section `{x ∈ U | μ(x) ∈ S°}`, with its subspace topology, by
homeomorphisms, since `G` acts continuously on `M`. -/
theorem continuousConstSMul_crossSection :
    letI := h.crossSectionMulAction hK U hU
    ContinuousConstSMul K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} := by
  let _ := h.crossSectionMulAction hK U hU
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact ⟨fun k ↦ continuous_induced_rng.2 (by
    simpa only [Function.comp_def, coe_smul_crossSection]
      using (continuous_const_smul (k : G)).comp continuous_subtypeVal)⟩

end Action

/-! ### The Hamiltonian action of `K` on the cross-section -/

section Hamiltonian

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] {n : ℕ}

omit [I'.Boundaryless] in
/-- The cross-section `{x ∈ kirillovOpens S | μ(x) ∈ S°}` is regular: `v ↦ dμ_x(v)|_S` is
surjective at each of its points, so it carries the submanifold structure
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem forall_surjective_dualRestrict_comp_differential_kirillovOpens (hσ : σ.IsNondegenerate) :
    ∀ x ∈ h.kirillovOpens S, μ x ∈ S.dualAnnihilator →
      Surjective (S.dualRestrict ∘ₗ h.differential x) :=
  h.toIsMomentMap.forall_surjective_dualRestrict_comp_differential hσ
    (fun x _ _ ↦ h.momentCocycle_eq_zero x) fun _ hx _ ↦ IsMomentMap.mem_kirillovOpens _ |>.1 hx

variable (U : TopologicalSpace.Opens M) (hU : ∀ g ∈ K, ∀ x ∈ U, g • x ∈ U)
  (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
  (hn : finrank ℝ E' - finrank ℝ S = n)
  {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ F HF} [ChartedSpace HF K] (hKs : ContMDiff IF I ∞ (Subtype.val : K → G))

include hKs in
/-- **`K` acts smoothly on the cross-section.** For a manifold structure on `K` whose inclusion
into `G` is smooth, such as an embedded Lie subgroup structure, and the submanifold structure of
the regular cross-section `{x ∈ U | μ(x) ∈ S°}` of a `K`-invariant open set `U`, the action of `K`
on the cross-section is smooth. -/
theorem contMDiffSMul_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    letI := h.crossSectionMulAction hK U hU
    ContMDiffSMul IF 𝓘(ℝ, Fin n → ℝ) ∞ K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
  letI := h.crossSectionChartedSpace hreg hn
  letI := h.crossSectionMulAction hK U hU
  (h.isSmoothEmbedding_coe_crossSection hreg hn).contMDiffSMul hKs fun _ _ ↦ rfl

include hKs in
/-- **The cross-section is a Hamiltonian `K`-space.** Give `K` a Lie group structure whose
inclusion `ι : K → G` is smooth. Then the restriction `y ↦ μ(y) ∘ dι` of `μ` along the differential
`dι` of `ι` at the identity is a coadjoint-equivariant moment map for the action of `K` on the
regular cross-section `Y = {x ∈ U | μ(x) ∈ S°}` of a `K`-invariant open set `U`, with its
submanifold structure and the restricted form `σ|_Y`. -/
theorem isEquivariantMomentMap_crossSection [CompleteSpace F]
    [LieGroup IF (minSmoothness ℝ 3) K] :
    letI := h.crossSectionChartedSpace hreg hn
    haveI := h.isManifold_crossSection hreg hn
    letI := h.crossSectionMulAction hK U hU
    haveI := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
    SmoothTwoForm.IsEquivariantMomentMap (SmoothForm.mpullback
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M)
      (h.contMDiff_coe_crossSection hreg hn) σ)
      fun y ↦ (μ y).comp (K.subtype.groupLieAlgebraMap IF I).toLinearMap := by
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := h.crossSectionMulAction hK U hU
  have := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
  -- `K` acts smoothly on `M` through the inclusion into `G`.
  let : ContMDiffSMul IF I' ∞ K M := MulAction.contMDiffSMul_compHom (f := K.subtype) hKs
  exact (h.comp_subtype (hKs.mdifferentiableAt (by simp))).mpullback
    (h.contMDiff_coe_crossSection hreg hn) fun _ _ ↦ rfl

include hKs in
/-- **`K` preserves the restricted form.** If every element of `K` preserves `σ`, then every element
of `K` preserves the restriction `σ|_Y` of `σ` to the regular cross-section
`Y = {x ∈ U | μ(x) ∈ S°}` of a `K`-invariant open set `U`. This holds for any manifold structure on
`K` whose inclusion into `G` is smooth, with the smooth action of `contMDiffSMul_crossSection` and
the submanifold structure of the cross-section. -/
theorem mpullback_smul_mpullback_coe_crossSection
    (hσK : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (k : K) :
    letI := h.crossSectionChartedSpace hreg hn
    haveI := h.isManifold_crossSection hreg hn
    letI := h.crossSectionMulAction hK U hU
    haveI := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
    SmoothForm.mpullback (fun y : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ k • y)
        (ContMDiffSMul.contMDiff_const_smul (I := IF) k)
        (SmoothForm.mpullback Subtype.val (h.contMDiff_coe_crossSection hreg hn) σ) =
      SmoothForm.mpullback Subtype.val (h.contMDiff_coe_crossSection hreg hn) σ := by
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := h.crossSectionMulAction hK U hU
  have := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
  have : ContMDiffConstSMul I' ∞ K M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I) (k : G)⟩
  have : ContMDiffConstSMul 𝓘(ℝ, Fin n → ℝ) ∞ K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := IF) k⟩
  -- The inclusion of `Y` commutes with `k`, which preserves `σ`.
  have hσk := congrArg Subtype.val (hσK k k.property)
  rw [SmoothForm.coe_mpullback] at hσk
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  exact SmoothForm.mpullback_smul_mpullback_of_map_smul (h.contMDiff_coe_crossSection hreg hn)
    (g := k) (h.coe_smul_crossSection hK U hU k) hσk

open scoped IsMulCommutative in
include hKs in
/-- **Hamiltonian torus data on the cross-section.** Let `K` be commutative, give it a Lie group
structure whose inclusion `ι : K → G` is smooth, and let `K` preserve `σ`. Then the regular
cross-section `Y = {x ∈ U | μ(x) ∈ S°}` of a `K`-invariant open set `U`, with its submanifold
structure, the restricted form `σ|_Y` and the action of `K`, carries Hamiltonian torus data with
momentum map `y ↦ μ(y) ∘ dι`, where `dι` is the differential of `ι` at the identity. -/
theorem hamiltonianTorusData_crossSection [IsMulCommutative K] [CompleteSpace F]
    [LieGroup IF (minSmoothness ℝ 3) K]
    (hσK : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.crossSectionChartedSpace hreg hn
    haveI := h.isManifold_crossSection hreg hn
    letI := h.crossSectionMulAction hK U hU
    haveI := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
    SmoothTwoForm.HamiltonianTorusData (SmoothForm.mpullback
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M)
      (h.contMDiff_coe_crossSection hreg hn) σ)
      fun y ↦ (μ y).comp (K.subtype.groupLieAlgebraMap IF I).toLinearMap := by
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := h.crossSectionMulAction hK U hU
  have := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
  -- `K` acts smoothly on `M` through the inclusion into `G`, preserving `σ`.
  let : ContMDiffSMul IF I' ∞ K M := MulAction.contMDiffSMul_compHom (f := K.subtype) hKs
  have hM : σ.HamiltonianTorusData fun x ↦
      (μ x).comp (K.subtype.groupLieAlgebraMap IF I).toLinearMap :=
    { toIsEquivariantMomentMap := h.comp_subtype (hKs.mdifferentiableAt (by simp))
      mpullback_smul := fun g ↦ hσK g g.property }
  exact hM.mpullback (h.contMDiff_coe_crossSection hreg hn) fun _ _ ↦ rfl

end Hamiltonian

/-! ### The cross-section at a point of `𝔤` -/

section RangeAd

variable [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] (hσ : σ.IsNondegenerate)
  {n : ℕ} [T2Space M]

include hσ in
/-- **The cross-section at a point of `𝔤`: `G ×_{G_p} Y_p → M` is a local diffeomorphism.** Let `B`
be an `Ad`-invariant form with trivial left radical, let `p ∈ 𝔤`, and give the coadjoint
stabilizer `G_p` of `B p` an embedded Lie subgroup structure `d`, such as its closed-subgroup
structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`. Let
`Y_p = {x ∈ kirillovOpens 𝔪_p | μ(x) ∈ 𝔪_p°}` be the symplectic cross-section along the image
`𝔪_p = ⁅p, 𝔤⁆` of `ad p`, on which `G_p` acts. Then the action map `[g, y] ↦ g • y` of the
balanced product `G ×_{G_p} Y_p` is a local diffeomorphism into `M`. -/
theorem isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (d : EmbeddedLieSubgroupData I ((coadjointRepresentation ℝ I G).stabilizer (B p)) F)
    (hn : finrank ℝ E' - finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) =
      n) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I) (M := G)
    haveI := isClosed_stabilizer_coadjointRepresentation I (B p)
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    haveI := h.isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
    haveI := h.contMDiffSMul_crossSection (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) _)
    letI := rightTranslationChartedSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))
      {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) F
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens
          (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)))) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have := isClosed_stabilizer_coadjointRepresentation I (B p)
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens
    (S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) hσ
  let _ := h.crossSectionMulAction hK (h.kirillovOpens _) (h.smul_mem_kirillovOpens hK)
  -- On the Kirillov locus the Kirillov forms are nondegenerate on `𝔪_p`, and
  -- `dim G_p + dim 𝔪_p = dim G`.
  exact h.isLocalDiffeomorph_liftRightTranslation_crossSection hσ hreg hn
    (h.contMDiffSMul_crossSection hK _ (h.smul_mem_kirillovOpens hK) hreg hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) _))
    _ (h.coe_crossSectionSubtypeVal hK _ (h.smul_mem_kirillovOpens hK))
    (fun z ↦ (IsMomentMap.mem_kirillovOpens _).1 z.property.1)
    (finrank_add_finrank_range_ad hB hsep p d)

include hσ in
/-- **The cross-section at a point of `𝔤`: `G ×_{G_p} Y_p → M` is open.** Let `B` be an
`Ad`-invariant form with trivial left radical and `p ∈ 𝔤`. The action map `[g, y] ↦ g • y` of the
balanced product `G ×_{G_p} Y_p` of the symplectic cross-section `Y_p` along the image of `ad p` is
an open map into `M`, being a local diffeomorphism
(`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`). -/
theorem isOpenMap_liftRightTranslation_crossSection_range_ad
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G) :
    letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
    IsOpenMap
      (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens
          (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The charts of the balanced product are not an instance: the local diffeomorphism supplies them.
  apply +allowSynthFailures IsLocalDiffeomorph.isOpenMap
  exact h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p
    (EmbeddedLieSubgroupData.ofIsClosed (I := I)
      (isClosed_stabilizer_coadjointRepresentation I (B p))) rfl

end RangeAd

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
