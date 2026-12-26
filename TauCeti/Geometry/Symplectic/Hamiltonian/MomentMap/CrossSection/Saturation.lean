/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal.Operations
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Subgroup

import TauCeti.Geometry.Manifold.RegularValue.Factorization
import TauCeti.Geometry.Manifold.Submersion.ConvexChart
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Invariant maps near the symplectic cross-section at a point of `𝔤`

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `B` be an `Ad`-invariant form on `𝔤` with
trivial left radical. For `p ∈ 𝔤` let `G_p` be the coadjoint stabilizer of `B p` and

`Y_p = {x ∈ M | μ(x) ∈ 𝔪_p°, the Kirillov form of μ(x) is nondegenerate on 𝔪_p}`

the symplectic cross-section along the image `𝔪_p = ⁅p, 𝔤⁆` of `ad p`, with its subspace topology.
The action map `G ×_{G_p} Y_p → M` is a local diffeomorphism
(`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), hence an open map
(`isOpenMap_liftRightTranslation_crossSection_range_ad`). This file draws the
consequences for `G`-invariant maps `f` on `M`, such as the chamber map of `μ` in Kirwan's
convexity theorem.

* **Saturations are open.** For every open subset `V` of `Y_p` the saturation `G • V` is open in
  `M` (`isOpen_univ_smul_image_coe_crossSection_range_ad`): it is the image of the open set
  `G × V` under `(g, y) ↦ [g, y] ↦ g • y`.
* **The local image is read on the cross-section.** At every point `y` of `Y_p`, an invariant `f`
  maps the neighbourhoods of `y` in `M` and the neighbourhoods of `y` in `Y_p` to the same filter
  (`map_nhds_eq_map_coe_crossSection_range_ad`): every neighbourhood of `y` in `Y_p` has an open
  saturation with the same image under `f`. So the image under `f` of small neighbourhoods of `y`
  (for instance its local cone at `f y`) is that of the restriction of `f` to `Y_p`.
* **Convexity charts saturate.** For a connected group `G`, a convexity chart `V` of the restriction
  of `f` to `Y_p` (`TauCeti.IsConvexChart`) has as saturation `G • V` a convexity chart of `f`
  (`isConvexChart_univ_smul_image_coe_crossSection_range_ad`).
* **Convexity charts on the cross-section.** On the cross-section `Y` of `μ` along any subspace `S`
  of `𝔤`, the differential of the restriction of `μ` has image the covectors annihilating `S` and
  the isotropy algebra. So a linear image of `μ` mapping these covectors onto a space `V` is open at
  every point of `Y` and has arbitrarily small convexity charts there
  (`continuous_and_map_nhds_eq_and_exists_isConvexChart_subset`).

The declarations named here without a namespace are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

No compactness of `G` is used, and `p` is arbitrary. For `p = 0` the subspace `𝔪_0` is zero, the
cross-section is all of `M` and the statements are trivial. For a compact connected `G` and a
regular `p` in the Lie algebra of a maximal torus, `G_p` is that torus. Local convexity of a map
on `M` near the `G`-orbit of a point of `Y_p` is thereby reduced to local convexity of its
restriction to `Y_p`, on which the smaller group `G_p` acts.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `isOpen_univ_smul_image_coe_crossSection_range_ad`: `G • V` is open for open `V ⊆ Y_p`.
* `map_nhds_eq_map_coe_crossSection_range_ad`: an invariant map has the same image filter at a
  point of `Y_p` in `M` and in `Y_p`.
* `isConvexChart_univ_smul_image_coe_crossSection_range_ad`: a convexity chart of the restriction of
  an invariant map to `Y_p` saturates to a convexity chart of the map.
* `continuous_and_map_nhds_eq_and_exists_isConvexChart_subset`: on the cross-section along any
  subspace `S`, a linear image of `μ` onto the image of its differential is open and has small
  convexity charts.

## References

* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (local convexity of the moment map
  read on cross-sections).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Filter Topology
open scoped Manifold ContDiff Pointwise

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie BalancedProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ)
  (hσ : σ.IsNondegenerate) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G)

include hσ hB hsep in
/-- **Saturations of open subsets of the cross-section are open.** For every open subset `V` of
the symplectic cross-section `Y_p` along the image of `ad p`, the saturation `G • V` is open in
`M`. -/
theorem isOpen_univ_smul_image_coe_crossSection_range_ad
    {V : Set {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}}
    (hV : IsOpen V) : IsOpen ((univ : Set G) • (Subtype.val '' V)) := by
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  let _ := h.crossSectionMulAction hK (h.kirillovOpens _) (h.smul_mem_kirillovOpens hK)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := h.continuousConstSMul_crossSection hK _ (h.smul_mem_kirillovOpens hK)
  -- `G • V` is the image of the open set `G × V` under `(g, y) ↦ [g, y] ↦ g • y`.
  have himage : (univ : Set G) • (Subtype.val '' V) =
      (liftRightTranslation (h.crossSectionSubtypeVal hK (h.kirillovOpens _)
          (h.smul_mem_kirillovOpens hK)) ∘
        fun q ↦ BalancedProduct.mk _ (Subgroup.toRightTranslation _ q.1) q.2) ''
        (univ ×ˢ V) := by
    ext x
    simp [Set.mem_smul, coe_crossSectionSubtypeVal]
  rw [himage]
  exact ((h.isOpenMap_liftRightTranslation_crossSection_range_ad hσ hB hsep p).comp
    isOpenQuotientMap_mk_toRightTranslation.isOpenMap) _ (isOpen_univ.prod hV)

include hσ hB hsep in
/-- **An invariant map near the cross-section is read on the cross-section.** Let `f` be a
`G`-invariant map on `M`. At every point `y` of the symplectic cross-section `Y_p` along the image
of `ad p`, `f` maps the neighbourhood filter of `y` in `M` and that of `y` in `Y_p` to the same
filter. -/
theorem map_nhds_eq_map_coe_crossSection_range_ad {Z : Type*} {f : M → Z}
    (hf : ∀ (g : G) x, f (g • x) = f x)
    (y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}) :
    map f (𝓝 (y : M)) = map (f ∘ Subtype.val) (𝓝 y) := by
  refine le_antisymm (fun A hA ↦ ?_) ?_
  · -- An open neighbourhood `V` of `y` in `Y_p` mapped into `A` has an open saturation, which
    -- `f` also maps into `A`.
    obtain ⟨V, hVA, hVo, hyV⟩ := mem_nhds_iff.mp (mem_map.mp hA)
    refine mem_map.mpr (mem_of_superset
      ((h.isOpen_univ_smul_image_coe_crossSection_range_ad hσ hB hsep p hVo).mem_nhds
        ⟨1, mem_univ _, _, mem_image_of_mem _ hyV, one_smul _ _⟩) ?_)
    rintro _ ⟨g, -, _, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_preimage, hf]
    exact hVA hz
  · rw [← Filter.map_map]
    exact map_mono (continuous_subtypeVal.tendsto y)

include hσ hB hsep in
/-- **Convexity charts on the cross-section saturate.** Let `G` be connected and `f` a `G`-invariant
map from `M` to a real normed space. If `V` is a convexity chart of the restriction of `f` to the
symplectic cross-section `Y_p` along the image of `ad p`, then its saturation `G • V` is a convexity
chart of `f`. -/
theorem isConvexChart_univ_smul_image_coe_crossSection_range_ad [PreconnectedSpace G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : ∀ (g : G) x, f (g • x) = f x)
    {V : Set {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}}
    (hV : IsConvexChart (f ∘ Subtype.val) V) :
    IsConvexChart f ((univ : Set G) • (Subtype.val '' V)) :=
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  hV.univ_smul_image continuous_subtypeVal hf
    (h.isOpen_univ_smul_image_coe_crossSection_range_ad hσ hB hsep p hV.isOpen)

include hσ in
omit [I.Boundaryless] [T2Space M] in
/-- **Linear images of the moment map of a cross-section.** Let `Y` be the symplectic cross-section
of an equivariant moment map along a subspace `S` of `𝔤`, and let `z ∈ Y`. The differential at `z`
of the restriction of `μ` to `Y` has as image the covectors annihilating `S` and the isotropy
algebra of `z`
(`TauCeti.SmoothTwoForm.IsMomentMap.range_differential_comp_mfderiv_coe_crossSection`). So if a
linear map `L` from `𝔤*` maps these covectors onto a space `V`, then `f = L ∘ μ - c : Y → V` is
open at `z` and has arbitrarily small convexity charts around `z`. -/
theorem continuous_and_map_nhds_eq_and_exists_isConvexChart_subset
    {S : Submodule ℝ (GroupLieAlgebra I G)}
    (z : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator})
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : StrongDual ℝ E →L[ℝ] V) (c : V)
    (hL : ∀ v, ∃ ν ∈ (S ⊔ ((InfinitesimalAction.fundamental I G I' M).isotropy
      (z : M)).toSubmodule).dualAnnihilator, L (LinearMap.toContinuousLinearMap ν) = v) :
    let f : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} → V :=
      fun y ↦ L (LinearMap.toContinuousLinearMap (μ y)) - c
    Continuous f ∧ map f (𝓝 z) = 𝓝 (f z) ∧ ∀ N ∈ 𝓝 z, ∃ W ⊆ N, z ∈ W ∧ IsConvexChart f W := by
  intro f
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens (S := S) hσ
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E' - finrank ℝ S = n := ⟨_, rfl⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hval := h.contMDiff_coe_crossSection hreg hn
  have hμ := h.toIsMomentMap.contMDiff_toContinuousLinearMap
  have hLc : ContMDiff 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, V) ∞ fun ν ↦ L ν - c :=
    (L.contDiff.sub contDiff_const).contMDiff
  have hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) ∞ f := hLc.comp (hμ.comp hval)
  have hsurj : Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) f z) := by
    intro v
    obtain ⟨ν, hν, rfl⟩ := hL v
    obtain ⟨u, hu⟩ := (h.range_differential_comp_mfderiv_coe_crossSection hreg hn z
      (hσ.nondegenerate_bilinFormAt _)).ge hν
    refine ⟨u, ?_⟩
    have hLd : HasMFDerivAt 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, V) (fun ν ↦ L ν - c)
        (LinearMap.toContinuousLinearMap (μ z)) L :=
      (L.hasFDerivAt.sub_const c).hasMFDerivAt
    have hd := hLd.comp z ((hμ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hval.mdifferentiableAt (by simp)).hasMFDerivAt)
    -- The chain rule, evaluated at `u`: `df_z u = L (dμ_z (dι_z u)) = L ν`.
    exact congr($hd.mfderiv u).trans <| congrArg L <|
      (h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply _ _).trans (congrArg _ hu)
  refine ⟨hf.continuous, ?_, fun N hN ↦ ?_⟩
  · exact (isRegularPoint_iff.mpr hsurj).map_nhds_eq hf.contMDiffAt (by simp)
  · exact hf.contMDiffOn.exists_isConvexChart_subset_of_surjective_mfderiv isOpen_univ
      (mem_univ z) (by simp) hsurj hN

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
