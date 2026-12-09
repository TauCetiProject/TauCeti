/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Wall
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice

/-!
# Subgroup actions on symplectic cross-sections

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `S` be a subspace of `𝔤`. The symplectic
cross-section along `S` is

`Y = {x ∈ M | μ(x) ∈ S°, the Kirillov form of μ(x) is nondegenerate on S}`,

an embedded symplectic submanifold of dimension `dim M - dim S`
(`isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`). This file studies the action on `Y` of a subgroup `K` of `G`
whose adjoint action preserves `S`, and the balanced product `G ×_K Y`. Unless stated otherwise,
the declarations named below are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* **The action.** The coadjoint action of `K` preserves `S°` and the nondegeneracy of Kirillov
  forms on `S` (`TauCeti.Lie.coadjointRepresentation_apply_mem_dualAnnihilator`,
  `TauCeti.Lie.eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero`), so `K` acts on `Y`
  (`crossSectionMulAction`), smoothly for a manifold structure on `K` with smooth inclusion
  (`contMDiffSMul_crossSection`).
* **The moment map.** The restriction `y ↦ μ(y) ∘ dι` of `μ` along the differential `dι` of the
  inclusion `ι : K → G` is a coadjoint-equivariant moment map of the action of `K` on `(Y, σ|_Y)`
  (`isEquivariantMomentMap_crossSection`).
* **The balanced product.** If `dim K + dim S = dim G`, the action map `[g, y] ↦ g • y` from
  `G ×_K Y` to `M` is a local diffeomorphism
  (`isLocalDiffeomorph_liftRightTranslation_crossSection`). At a point `y ∈ Y` the orbit
  directions `S · y` and the tangent space `T_y Y = (S · y)^σ` are complementary, so the
  differential `(ξ, v) ↦ ξ_M(y) + v` at `[1, y]` is onto, and the dimension hypothesis makes the
  dimensions agree.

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

For a maximal torus of a compact connected group and `p` in a closed Weyl chamber, `Y_p` is the
symplectic cross-section at `p` of Guillemin–Sternberg. It contains the fibres of `μ` over the
open star of `p` (`mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`), and two points of these fibres in one `G`-orbit differ by an
element of `G_p` (`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_stabilizer_of_smul_eq_smul`).

## Main definitions

* `crossSectionMulAction`: the action of `K` on the cross-section along `S`.
* `crossSectionSubtypeVal`: the inclusion of the cross-section into `M`, as a `K`-equivariant map.

## Main results

* `contMDiffSMul_crossSection`: `K` acts smoothly on the cross-section.
* `isEquivariantMomentMap_crossSection`: the cross-section is a Hamiltonian `K`-space.
* `isLocalDiffeomorph_liftRightTranslation_crossSection`: `G ×_K Y → M` is a local
  diffeomorphism when `dim K + dim S = dim G`.
* `isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`: `G ×_{G_p} Y_p → M` is a local
  diffeomorphism.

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

/-! ### Subspaces preserved by the adjoint action -/

namespace Lie

omit [FiniteDimensional ℝ E] in
/-- If `Ad_{g⁻¹}` maps `S` into itself, then the coadjoint action `Ad*_g ν = ν ∘ Ad_{g⁻¹}` maps the
annihilator `S°` into itself. -/
theorem coadjointRepresentation_apply_mem_dualAnnihilator {g : G}
    (hg : ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g⁻¹ Z ∈ S)
    {ν : Dual ℝ (GroupLieAlgebra I G)} (hν : ν ∈ S.dualAnnihilator) :
    coadjointRepresentation ℝ I G g ν ∈ S.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator] at hν ⊢
  intro Z hZ
  rw [coadjointRepresentation_apply]
  exact hν _ (hg Z hZ)

/-- **The coadjoint action preserves nondegenerate Kirillov forms.** If `Ad_g` and `Ad_{g⁻¹}` map
`S` into itself and the Kirillov form `(Z, Z') ↦ ν ⁅Z, Z'⁆` is nondegenerate on `S`, then so is
the Kirillov form of `Ad*_g ν`: `Ad_{g⁻¹}` is a Lie algebra automorphism mapping `S` onto `S`. -/
theorem eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero {g : G}
    (hg : ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g Z ∈ S)
    (hg' : ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g⁻¹ Z ∈ S)
    {ν : Dual ℝ (GroupLieAlgebra I G)} (hν : ∀ Z ∈ S, (∀ Z' ∈ S, ν ⁅Z, Z'⁆ = 0) → Z = 0)
    {Z : GroupLieAlgebra I G} (hZ : Z ∈ S)
    (h0 : ∀ Z' ∈ S, coadjointRepresentation ℝ I G g ν ⁅Z, Z'⁆ = 0) : Z = 0 := by
  have h : adjointContinuousLinearMap (I := I) g⁻¹ Z = 0 := by
    refine hν _ (hg' Z hZ) fun W hW ↦ ?_
    have hW' := h0 _ (hg W hW)
    rwa [coadjointRepresentation_apply, adjointContinuousLinearMap_lie,
      adjointContinuousLinearMap_inv_adjointContinuousLinearMap] at hW'
  rw [← adjointContinuousLinearMap_adjointContinuousLinearMap_inv g Z, h, map_zero]

/-- **The stabilizer of `p` preserves `⁅p, 𝔤⁆`.** If `Ad_g p = p`, then `Ad_g` maps the image
`⁅p, 𝔤⁆` of `ad p` into itself, since `Ad_g ⁅p, W⁆ = ⁅Ad_g p, Ad_g W⁆ = ⁅p, Ad_g W⁆`. -/
theorem adjointContinuousLinearMap_mem_range_ad {p : GroupLieAlgebra I G} {g : G}
    (hg : g ∈ (adjointRepresentation ℝ I G).stabilizer p) {Z : GroupLieAlgebra I G}
    (hZ : Z ∈ LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) :
    adjointContinuousLinearMap (I := I) g Z ∈
      LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p) := by
  obtain ⟨W, rfl⟩ := hZ
  have hp : adjointContinuousLinearMap (I := I) g p = p :=
    (adjointRepresentation_apply (𝕜 := ℝ) g p).symm.trans (Representation.mem_stabilizer.mp hg)
  refine ⟨adjointContinuousLinearMap (I := I) g W, ?_⟩
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, adjointContinuousLinearMap_lie, hp]

variable {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- **The stabilizer of `B p` preserves `⁅p, 𝔤⁆`.** For an `Ad`-invariant form `B` with trivial
left radical, the coadjoint stabilizer of `B p` is the adjoint stabilizer of `p`
(`TauCeti.Lie.stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation`), so its
adjoint action maps the image `⁅p, 𝔤⁆` of `ad p` into itself. -/
theorem forall_adjointContinuousLinearMap_mem_range_ad
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G) :
    ∀ g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p),
      ∀ Z ∈ LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p),
        adjointContinuousLinearMap (I := I) g Z ∈
          LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p) := by
  rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep]
  exact fun _ hg _ hZ ↦ adjointContinuousLinearMap_mem_range_ad hg hZ

/-- **The dimension of the stabilizer of `B p`.** For an `Ad`-invariant form `B` with trivial left
radical and `p ∈ 𝔤`, the Lie algebra of the coadjoint stabilizer `G_p` of `B p` is the centralizer
`ker (ad p)` of `p`, so for every embedded Lie subgroup structure on `G_p`, with model space `F`,
`dim F + dim ⁅p, 𝔤⁆ = dim G`. -/
theorem finrank_add_finrank_range_ad
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (d : EmbeddedLieSubgroupData I ((coadjointRepresentation ℝ I G).stabilizer (B p)) F) :
    finrank ℝ F + finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) =
      finrank ℝ E := by
  let _ := d.chartedSpace
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := d.finiteDimensional
  -- The differential of the inclusion identifies `F` with the annihilator of `B p`.
  have hF := LinearMap.finrank_range_of_inj d.injective_groupLieAlgebraMap_subtype
  rw [range_groupLieAlgebraMap_subtype_stabilizer_coadjointRepresentation d] at hF
  -- That annihilator is the kernel of `ad p`.
  have hker : (lieAnnihilator ℝ (GroupLieAlgebra I G) (B p)).toSubmodule =
      LinearMap.ker (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p) := by
    rw [lieAnnihilator_bilinForm_apply_eq_of_lieInvariant
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep]
    ext ξ
    rw [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator, LinearMap.mem_ker, LieAlgebra.ad_apply,
      ← lie_skew, neg_eq_zero]
  rw [finrank_tangentSpace (I := 𝓘(ℝ, F)) (1 : (coadjointRepresentation ℝ I G).stabilizer (B p)),
    hker] at hF
  rw [← hF, add_comm, LinearMap.finrank_range_add_finrank_ker]
  exact finrank_tangentSpace (I := I) (1 : G)

end Lie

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
theorem smul_mem_kirillovOpens {g : G} (hg : g ∈ K) {x : M} (hx : x ∈ h.kirillovOpens S) :
    g • x ∈ h.kirillovOpens S := by
  rw [IsMomentMap.mem_kirillovOpens] at hx ⊢
  intro Z hZ h0
  rw [h.apply_smul] at h0
  exact eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero (hK _ hg)
    (hK _ (K.inv_mem hg)) hx hZ h0

/-- **The action of `K` on a cross-section.** If the adjoint action of `K` preserves `S`, then `K`
acts on the cross-section `{x ∈ kirillovOpens S | μ(x) ∈ S°}` by `g • y = (g : G) • y`. -/
@[instance_reducible]
def crossSectionMulAction :
    MulAction K {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} where
  smul g y := ⟨(g : G) • (y : M), h.smul_mem_kirillovOpens hK g.property y.property.1,
    h.apply_smul_mem_dualAnnihilator hK g.property y.property.2⟩
  one_smul y := Subtype.ext (one_smul G (y : M))
  mul_smul g g' y := Subtype.ext (mul_smul (g : G) (g' : G) (y : M))

/-- `K` acts on the cross-section as it acts on `M`. -/
@[simp]
theorem coe_smul_crossSection (g : K)
    (y : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator}) :
    letI := h.crossSectionMulAction hK
    ((g • y : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator}) : M) =
      (g : G) • (y : M) :=
  (rfl)

/-- **The inclusion of a cross-section** `{x ∈ kirillovOpens S | μ(x) ∈ S°}` into `M`, as a map
equivariant along the inclusion `K → G` for the action
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.crossSectionMulAction`. -/
def crossSectionSubtypeVal :
    letI := h.crossSectionMulAction hK
    {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} →ₑ[((↑) : K → G)] M :=
  letI := h.crossSectionMulAction hK
  { toFun := Subtype.val
    map_smul' := h.coe_smul_crossSection hK }

/-- The inclusion of a cross-section is `Subtype.val`. -/
@[simp]
theorem coe_crossSectionSubtypeVal : ⇑(h.crossSectionSubtypeVal hK) = Subtype.val :=
  (rfl)

end Action

/-! ### The Hamiltonian action of `K` on the cross-section -/

section Hamiltonian

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] (hσ : σ.IsNondegenerate)
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ S = n)

omit [I'.Boundaryless] in
include hσ in
/-- The cross-section `{x ∈ kirillovOpens S | μ(x) ∈ S°}` is regular: `v ↦ dμ_x(v)|_S` is
surjective at each of its points, so it carries the submanifold structure
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem forall_surjective_dualRestrict_comp_differential_kirillovOpens :
    ∀ x ∈ h.kirillovOpens S, μ x ∈ S.dualAnnihilator →
      Surjective (S.dualRestrict ∘ₗ h.differential x) :=
  h.toIsMomentMap.forall_surjective_dualRestrict_comp_differential hσ
    (fun x _ _ ↦ h.momentCocycle_eq_zero x) fun _ hx _ ↦ IsMomentMap.mem_kirillovOpens _ |>.1 hx

variable {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ F HF} [ChartedSpace HF K] (hKs : ContMDiff IF I ∞ (Subtype.val : K → G))

include hKs in
/-- **`K` acts smoothly on the cross-section.** For a manifold structure on `K` whose inclusion
into `G` is smooth, such as an embedded Lie subgroup structure, and the submanifold structure of
the cross-section `{x ∈ kirillovOpens S | μ(x) ∈ S°}`, the action of `K` on the cross-section is
smooth. -/
theorem contMDiffSMul_crossSection :
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    letI := h.crossSectionMulAction hK
    ContMDiffSMul IF 𝓘(ℝ, Fin n → ℝ) ∞ K
      {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} :=
  letI := h.crossSectionChartedSpace
    (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
  letI := h.crossSectionMulAction hK
  (h.isSmoothEmbedding_coe_crossSection _ hn).contMDiffSMul hKs fun _ _ ↦ rfl

include hKs in
/-- **The cross-section is a Hamiltonian `K`-space.** Give `K` a Lie group structure whose
inclusion `ι : K → G` is smooth. Then the restriction `y ↦ μ(y) ∘ dι` of `μ` along the differential
`dι` of `ι` at the identity is a coadjoint-equivariant moment map for the action of `K` on the
cross-section `Y = {x ∈ kirillovOpens S | μ(x) ∈ S°}`, with its submanifold structure and the
restricted form `σ|_Y`. -/
theorem isEquivariantMomentMap_crossSection [CompleteSpace F]
    [LieGroup IF (minSmoothness ℝ 3) K] :
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    haveI := h.isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    letI := h.crossSectionMulAction hK
    haveI := h.contMDiffSMul_crossSection hK hσ hn hKs
    SmoothTwoForm.IsEquivariantMomentMap (SmoothForm.mpullback
      (Subtype.val : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} → M)
      (h.contMDiff_coe_crossSection _ hn) σ)
      fun y ↦ (μ y).comp (K.subtype.groupLieAlgebraMap IF I).toLinearMap := by
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens (S := S) hσ
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := h.crossSectionMulAction hK
  have := h.contMDiffSMul_crossSection hK hσ hn hKs
  -- `K` acts smoothly on `M` through the inclusion into `G`.
  let : ContMDiffSMul IF I' ∞ K M := MulAction.contMDiffSMul_compHom (f := K.subtype) hKs
  exact (h.comp_subtype (hKs.mdifferentiableAt (by simp))).mpullback
    (h.contMDiff_coe_crossSection hreg hn) fun _ _ ↦ rfl

end Hamiltonian

/-! ### Orbit directions transverse to a cross-section -/

section Transverse

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] (hσ : σ.IsNondegenerate) {n : ℕ}

include hσ in
/-- **Orbit directions and a cross-section span the tangent space.** Let `z` be a point of a
regular cross-section `Y = {x ∈ U | μ(x) ∈ S°}`, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, at which the Kirillov form of `μ(z)`
is nondegenerate on `S`. Then the differential at `(1, z)` of the map `(g, y) ↦ g • y` from
`G × Y` to `M` is onto: it is `(ξ, v) ↦ ξ_M(z) + v`, and `T_z M = S · z ⊕ T_z Y`. -/
theorem surjective_mfderiv_smul_crossSection {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E' - finrank ℝ S = n) (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator})
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    Surjective (mfderiv (I.prod 𝓘(ℝ, Fin n → ℝ)) I'
      (fun p : G × {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ p.1 • (p.2 : M)) (1, z)) := by
  let _ := h.crossSectionChartedSpace hreg hn
  intro (w : TangentSpace I' (z : M))
  have hw : w ∈
      S.map ((InfinitesimalAction.fundamental I G I' M).eval z) ⊔
        (hσ.symplecticFormAt z).orthogonal
          (S.map ((InfinitesimalAction.fundamental I G I' M).eval z)) :=
    Submodule.eq_top_iff'.mp (hσ.isCompl_map_eval (h.momentCocycle_eq_zero z) hS).sup_eq_top w
  obtain ⟨_, ⟨ξ, -, rfl⟩, _, hv, hw⟩ := Submodule.mem_sup.mp hw
  rw [← h.range_mfderiv_coe_crossSection_eq_orthogonal hreg hn hσ z] at hv
  obtain ⟨v, rfl⟩ := hv
  refine ⟨(ξ, v), (mfderiv_smul_slice_apply
    ((h.contMDiff_coe_crossSection hreg hn).mdifferentiableAt (by simp)) ξ v).trans ?_⟩
  rw [← hw, InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
    ContinuousLinearMap.coe_coe]

end Transverse

/-! ### The balanced product `G ×_K Y` -/

section BalancedProduct

variable [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] (hσ : σ.IsNondegenerate)
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ S = n) [T2Space M] [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]

include hσ in
/-- **The action map `G ×_K Y → M` is a local diffeomorphism.** Let the adjoint action of a closed
subgroup `K` preserve `S`, and give `K` a Lie group structure acting smoothly on `G` with
`dim K + dim S = dim G`. Let `Y = {x ∈ kirillovOpens S | μ(x) ∈ S°}` be the symplectic
cross-section along `S`, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace` and the action of `K`. Then the action
map `[g, y] ↦ g • y` of the balanced product `G ×_K Y` is a local diffeomorphism into `M`. -/
theorem isLocalDiffeomorph_liftRightTranslation_crossSection
    (hdim : finrank ℝ F + finrank ℝ S = finrank ℝ E) :
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    haveI := h.isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    letI := h.crossSectionMulAction hK
    haveI := h.contMDiffSMul_crossSection hK hσ hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) K)
    letI := rightTranslationChartedSpace K
      {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} I 𝓘(ℝ, Fin n → ℝ) F
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation (h.crossSectionSubtypeVal hK)) := by
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens (S := S) hσ
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let _ := h.crossSectionMulAction hK
  have := h.contMDiffSMul_crossSection hK hσ hn
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) K)
  let _ := rightTranslationChartedSpace K
    {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} I 𝓘(ℝ, Fin n → ℝ) F
  have hι : ContMDiff 𝓘(ℝ, Fin n → ℝ) I' ∞ (h.crossSectionSubtypeVal hK) := by
    rw [coe_crossSectionSubtypeVal]
    exact h.contMDiff_coe_crossSection hreg hn
  intro q
  induction q using induction_on_toRightTranslation with
  | h g z => ?_
  have hc := h.momentCocycle_eq_zero z
  have hS := (IsMomentMap.mem_kirillovOpens _).1 z.property.1
  -- The dimensions: `dim Y = dim M - dim S` with `dim S ≤ dim M`, and `dim K + dim S = dim G`.
  have hdim' : finrank ℝ E + finrank ℝ (Fin n → ℝ) = finrank ℝ E' + finrank ℝ F := by
    have hY := hσ.finrank_orthogonal_map_eval_add_finrank hc hS
    rw [Module.finrank_fin_fun]
    omega
  -- The differential at `(1, z)` is onto, since `T_z M = S · z ⊕ T_z Y`.
  have hsurj := h.surjective_mfderiv_smul_crossSection hσ hreg hn z hS
  rw [← coe_crossSectionSubtypeVal h hK] at hsurj
  exact isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one hι hsurj hdim' g

end BalancedProduct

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
    haveI := h.contMDiffSMul_crossSection (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      hσ hn (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) _)
    letI := rightTranslationChartedSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))
      {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) F
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))) :=
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := d.finiteDimensional
  haveI := d.contMDiffSMul (I'' := I) (M := G)
  haveI := isClosed_stabilizer_coadjointRepresentation I (B p)
  h.isLocalDiffeomorph_liftRightTranslation_crossSection
    (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) hσ hn
    (finrank_add_finrank_range_ad hB hsep p d)

end RangeAd

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
