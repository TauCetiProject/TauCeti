/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.SplitComponent
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Algebra.Group.Strict
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Archimedean levels which are compact modulo the split component

Let `G = Spec H` be a connected reductive group over a number field `K`, and let `K_∞` be a subgroup
of `G(K_∞)` which contains the split component `A_G(ℝ)^0`
(`TauCeti.AdelicPoints.infiniteSplitComponent`). Write `K_∞ ∩ G(𝔸_K)^1` for the subgroup of `K_∞` on
which the Harish-Chandra map `H_G` is trivial. This file shows that multiplication is an isomorphism
of topological groups

`(K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0 ≃ K_∞`.

So `K_∞ / A_G(ℝ)^0` is isomorphic to `K_∞ ∩ G(𝔸_K)^1` as a topological group, and one is compact
exactly when the other is.

If `K_∞` contains `A_G(ℝ)^0` and is compact modulo it, then more is true, for every affine group `G`
of finite type over `K`. The Harish-Chandra map is a proper map on `K_∞`, because it embeds
`A_G(ℝ)^0` as a closed subgroup of `a_G`. So `K_∞ ∩ G(𝔸_K)^1` is compact, and `K_∞` is closed in
`G(K_∞)`; this need not be assumed. The levels with this property are the products `C A_G(ℝ)^0` for
the compact subgroups `C` of `G(K_∞)`. For `G` connected reductive they include the levels used for
the arithmetic locally symmetric spaces of `G`, which are obtained by taking `C` maximal compact,
and they satisfy the three conditions on `K_∞` in
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction`: the subgroup `K_∞` is
closed, `K_∞ ∩ G(𝔸_K)^1` is compact, and `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`.

So the results of that file and of
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering` on the level quotients
`G(K)\G(𝔸_K)/K_∞U` apply to these `K_∞`.

The decomposition requires `A_G(ℝ)^0 ≤ K_∞`. If `K_∞` does not contain `A_G(ℝ)^0`, then `K_∞` and
`G(𝔸_K)^1` can fail to generate `G(𝔸_K)`: the trivial subgroup of `𝔾ₘ(ℝ) = ℝ^×` is compact, but
`𝔾ₘ(𝔸_ℚ)^1` is not all of `𝔾ₘ(𝔸_ℚ)`.

## Main declarations

* `TauCeti.AdelicPoints.infNormOneProdInfiniteSplitComponentEquiv`: the decomposition
  `(K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0 ≃ₜ* K_∞`.
* `TauCeti.AdelicPoints.quotientInfiniteSplitComponentEquiv`: the isomorphism of topological groups
  `K_∞ / A_G(ℝ)^0 ≃ₜ* K_∞ ∩ G(𝔸_K)^1`.
* `TauCeti.AdelicPoints.isCompact_inf_comap_normOne_iff`: `K_∞ ∩ G(𝔸_K)^1` is compact exactly when
  `K_∞ / A_G(ℝ)^0` is.
* `TauCeti.AdelicPoints.exists_isCompact_sup_infiniteSplitComponent_eq_iff`: the levels which are
  compact modulo `A_G(ℝ)^0` are the products `C A_G(ℝ)^0` with `C` compact.
* `isProperMap_harishChandra_of_infiniteSplitComponent_le_of_compactSpace_quotient` (in the
  namespace `TauCeti.AdelicPoints`): the Harish-Chandra map is proper on these levels.
* `isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient`,
  `isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient` and
  `levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le` (in the namespace
  `TauCeti.AdelicPoints`): the three conditions on `K_∞`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15–16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Topology

open scoped Pointwise

universe u

namespace TauCeti.AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
  {Kinf : Subgroup (InfinitePoints K H)}

/-! ### The decomposition of an archimedean level -/

section Decomposition

variable (hH : reductiveCommHopfAlgProperty K H) (hA : infiniteSplitComponent H ≤ Kinf)

private theorem rightInverse_subgroupInclusion : Function.RightInverse
    (ContinuousMonoidHom.subgroupInclusion hA)
      ((infiniteSplitComponentProj hH).comp (ContinuousMonoidHom.subgroupSubtype Kinf)) :=
  fun a ↦ by
    rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.subgroupSubtype_apply,
      ContinuousMonoidHom.subgroupInclusion_apply, Subgroup.coe_inclusion,
      infiniteSplitComponentProj_coe]

private theorem commute_subgroupInclusion (x : Kinf) (a : infiniteSplitComponent H) :
    Commute (ContinuousMonoidHom.subgroupInclusion hA a) x :=
  Subtype.ext (Subgroup.mem_center_iff.1 (infiniteSplitComponent_le_center H a.property) x).symm

private theorem mem_subgroupOf_iff_proj_eq_one (x : Kinf) :
    x ∈ (Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H)).subgroupOf Kinf ↔
      (infiniteSplitComponentProj hH).comp (ContinuousMonoidHom.subgroupSubtype Kinf) x = 1 := by
  rw [Subgroup.inf_subgroupOf_left, Subgroup.mem_subgroupOf, Subgroup.mem_comap,
    ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.subgroupSubtype_apply,
    infiniteSplitComponentProj_eq_one_iff]

/-- **The decomposition `K_∞ = (K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0`.** Let `G` be connected reductive and
let `K_∞` be a subgroup of `G(K_∞)` which contains the split component `A_G(ℝ)^0`. Then
multiplication is an isomorphism of topological groups from the product of `K_∞ ∩ G(𝔸_K)^1` and
`A_G(ℝ)^0` to `K_∞`. -/
def infNormOneProdInfiniteSplitComponentEquiv :
    ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H)) × infiniteSplitComponent H ≃ₜ*
      Kinf :=
  ((Subgroup.subgroupOfContinuousMulEquivOfLe inf_le_left).symm.prodCongr (.refl _)).trans
    (ContinuousMulEquiv.kerProdOfRightInverseOfCommute _ _ (rightInverse_subgroupInclusion hH hA)
      (fun x ↦ commute_subgroupInclusion hA x) (mem_subgroupOf_iff_proj_eq_one hH)).symm

/-- The decomposition `(K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0 ≃ₜ* K_∞` is multiplication. -/
@[simp]
theorem coe_infNormOneProdInfiniteSplitComponentEquiv_apply
    (x : ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H)) × infiniteSplitComponent H) :
    (infNormOneProdInfiniteSplitComponentEquiv hH hA x : InfinitePoints K H) = x.1 * x.2 := by
  simp [infNormOneProdInfiniteSplitComponentEquiv]

/-- The component of `k ∈ K_∞` in the split component is its projection. -/
@[simp]
theorem infNormOneProdInfiniteSplitComponentEquiv_symm_apply_snd (k : Kinf) :
    ((infNormOneProdInfiniteSplitComponentEquiv hH hA).symm k).2 =
      infiniteSplitComponentProj hH k := by
  simp [infNormOneProdInfiniteSplitComponentEquiv]

/-- The norm-one component of `k ∈ K_∞` is `k` times the inverse of its projection to the split
component. -/
@[simp]
theorem coe_infNormOneProdInfiniteSplitComponentEquiv_symm_apply_fst (k : Kinf) :
    (((infNormOneProdInfiniteSplitComponentEquiv hH hA).symm k).1 : InfinitePoints K H) =
      k * (infiniteSplitComponentProj hH k : InfinitePoints K H)⁻¹ := by
  simp [infNormOneProdInfiniteSplitComponentEquiv]

/-- The projection of `K_∞` to its norm-one part. -/
private def normOneComponent :
    Kinf →ₜ* ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H)) :=
  (ContinuousMonoidHom.fst _ _).comp
    (infNormOneProdInfiniteSplitComponentEquiv hH hA).symm.toContinuousMonoidHom

private theorem normOneComponent_apply (k : Kinf) :
    normOneComponent hH hA k = ((infNormOneProdInfiniteSplitComponentEquiv hH hA).symm k).1 :=
  rfl

/-- **The quotient of `K_∞` by the split component is `K_∞ ∩ G(𝔸_K)^1`.** For `G` connected
reductive and `K_∞` containing `A_G(ℝ)^0`, sending `k` to its norm-one component is an isomorphism
of topological groups `K_∞ / A_G(ℝ)^0 ≃ₜ* K_∞ ∩ G(𝔸_K)^1`. -/
def quotientInfiniteSplitComponentEquiv :
    Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf ≃ₜ*
      ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H)) :=
  ContinuousMulEquiv.quotientKerEquivOfRightInverse (normOneComponent hH hA)
    (ContinuousMonoidHom.subgroupInclusion inf_le_left) (ContinuousMonoidHom.continuous_toFun _)
    (fun k ↦ Subtype.ext <| by
      rw [normOneComponent_apply, coe_infNormOneProdInfiniteSplitComponentEquiv_symm_apply_fst,
        ContinuousMonoidHom.subgroupInclusion_apply, Subgroup.coe_inclusion,
        (infiniteSplitComponentProj_eq_one_iff hH).2 (Subgroup.mem_inf.1 k.property).2,
        OneMemClass.coe_one, inv_one, mul_one])
    (Subgroup.ext fun k ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, ← OneMemClass.coe_eq_one,
        normOneComponent_apply, coe_infNormOneProdInfiniteSplitComponentEquiv_symm_apply_fst,
        mul_inv_eq_one, Subgroup.mem_subgroupOf]
      exact ⟨fun hk ↦ (congrArg Subtype.val (infiniteSplitComponentProj_coe hH ⟨_, hk⟩)).symm,
        fun hk ↦ hk ▸ Subtype.property _⟩)

/-- The isomorphism `K_∞ / A_G(ℝ)^0 ≃ₜ* K_∞ ∩ G(𝔸_K)^1` sends the class of `k` to `k` times the
inverse of its projection to the split component. -/
@[simp]
theorem coe_quotientInfiniteSplitComponentEquiv_mk (k : Kinf) :
    (quotientInfiniteSplitComponentEquiv hH hA
      (k : Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) : InfinitePoints K H) =
      k * (infiniteSplitComponentProj hH k : InfinitePoints K H)⁻¹ := by
  rw [quotientInfiniteSplitComponentEquiv,
    ContinuousMulEquiv.quotientKerEquivOfRightInverse_apply_mk, normOneComponent_apply,
    coe_infNormOneProdInfiniteSplitComponentEquiv_symm_apply_fst]

/-- The inverse of the isomorphism `K_∞ / A_G(ℝ)^0 ≃ₜ* K_∞ ∩ G(𝔸_K)^1` sends `k` to its class. -/
@[simp]
theorem quotientInfiniteSplitComponentEquiv_symm_apply
    (k : ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H))) :
    (quotientInfiniteSplitComponentEquiv hH hA).symm k =
      ((⟨k, k.property.1⟩ : Kinf) : Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) := by
  rw [quotientInfiniteSplitComponentEquiv,
    ContinuousMulEquiv.quotientKerEquivOfRightInverse_symm_apply,
    ContinuousMonoidHom.subgroupInclusion_apply]
  exact congrArg _ (Subtype.ext (Subgroup.coe_inclusion _ k))

include hH hA in
/-- **Compactness modulo the split component.** For `G` connected reductive and `K_∞` containing
`A_G(ℝ)^0`, the group `K_∞ ∩ G(𝔸_K)^1` is compact exactly when `K_∞` is compact modulo
`A_G(ℝ)^0`. -/
theorem isCompact_inf_comap_normOne_iff :
    IsCompact ((Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H) :
      Subgroup (InfinitePoints K H)) : Set (InfinitePoints K H)) ↔
        CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) :=
  isCompact_iff_compactSpace.trans
    ⟨fun _ ↦ (quotientInfiniteSplitComponentEquiv hH hA).symm.toHomeomorph.compactSpace,
      fun _ ↦ (quotientInfiniteSplitComponentEquiv hH hA).toHomeomorph.compactSpace⟩

end Decomposition

/-! ### Levels which are compact modulo the split component -/

section Level

variable (H) in
/-- The subgroup `K_∞ × U` contains the split component of `G(𝔸_K)` exactly when `K_∞` contains that
of `G(K_∞)`. There is no condition on `U`. -/
@[simp]
theorem splitComponent_le_levelSubgroup_iff {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} :
    splitComponent H ≤ levelSubgroup U Kinf ↔ infiniteSplitComponent H ≤ Kinf := by
  rw [← map_infiniteEmbed_infiniteSplitComponent, Subgroup.map_le_iff_le_comap]
  simp [IsMemLE.le_iff_mem_imp_mem, U.one_mem]

section Reductive

variable (hH : reductiveCommHopfAlgProperty K H) (hA : infiniteSplitComponent H ≤ Kinf)

include hH hA

/-- For `G` connected reductive, a level `K_∞` which contains `A_G(ℝ)^0` is generated by
`K_∞ ∩ G(𝔸_K)^1` and `A_G(ℝ)^0`. -/
theorem inf_comap_normOne_sup_infiniteSplitComponent :
    Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H) ⊔ infiniteSplitComponent H = Kinf := by
  refine Subgroup.inf_sup_eq_of_subset_mul hA fun k hk ↦ ?_
  obtain ⟨x, hx⟩ := (infNormOneProdInfiniteSplitComponentEquiv hH hA).surjective ⟨k, hk⟩
  have h := coe_infNormOneProdInfiniteSplitComponentEquiv_apply hH hA x
  rw [hx] at h
  exact Set.mem_mul.2 ⟨x.1, x.1.property.2, x.2, x.2.property, h.symm⟩

/-- **A level which contains `A_G(ℝ)^0` generates `G(𝔸_K)` together with `G(𝔸_K)^1`**, for `G`
connected reductive. -/
theorem levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le :
    levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤ := by
  have h := (⊤ : Subgroup _).comap_eq_ker_sup_map_of_rightInverse (f := harishChandra K H)
    (s := (splitComponentSection hH :
      Multiplicative (RealCharacterSpace K H) →* AdelicPoints (𝓞 K) K H))
    (harishChandra_splitComponentSection hH)
  rw [Subgroup.comap_top, ker_harishChandra, ← MonoidHom.range_eq_map,
    range_splitComponentSection, sup_comm] at h
  exact top_unique (h.le.trans (sup_le_sup_right ((splitComponent_le_levelSubgroup_iff H).2 hA) _))

end Reductive

section Compact

variable (hA : infiniteSplitComponent H ≤ Kinf)
  [CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf)]

include hA

/-- **The Harish-Chandra map is a proper map on `K_∞`** if `K_∞` contains `A_G(ℝ)^0` and is compact
modulo it. This holds for every affine group `G` of finite type over `K`. -/
theorem isProperMap_harishChandra_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsProperMap fun k : Kinf ↦ harishChandra K H (infiniteEmbed (𝓞 K) K H k) := by
  have : CompactSpace (Kinf ⧸ (Subgroup.inclusion hA).range) := by
    rwa [Subgroup.inclusion_range]
  exact MonoidHom.isProperMap_of_comp_of_compactSpace_quotient (j := Subgroup.inclusion hA)
    (f := ((harishChandra K H).comp (infiniteEmbed (𝓞 K) K H)).comp Kinf.subtype)
    (continuous_inclusion hA)
    (((continuous_harishChandra K H).comp continuous_infiniteEmbed).comp continuous_subtypeVal)
    (isClosedEmbedding_harishChandra_infiniteSplitComponent H).isProperMap

/-- **A level which contains the split component and is compact modulo it is closed in `G(K_∞)`.**
This holds for every affine group `G` of finite type over `K`; it need not be reductive. -/
theorem isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsClosed (Kinf : Set (InfinitePoints K H)) := by
  have h := isProperMap_of_comp_of_t2 (f := ((↑) : Kinf → InfinitePoints K H))
    continuous_subtypeVal
    ((continuous_harishChandra K H).comp (continuous_infiniteEmbed (R := 𝓞 K)))
    (isProperMap_harishChandra_of_infiniteSplitComponent_le_of_compactSpace_quotient hA)
  simpa using h.isClosedMap.isClosed_range

/-- **The kernel of the Harish-Chandra map on `K_∞` is compact.** Let `K_∞` contain `A_G(ℝ)^0` and
be compact modulo it. Then the subgroup `K_∞ ∩ G(𝔸_K)^1` of `G(𝔸_K)` is compact. This holds for
every affine group `G` of finite type over `K`. For `G` connected reductive the converse is true
(`TauCeti.AdelicPoints.isCompact_inf_comap_normOne_iff`). -/
theorem
    isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)) := by
  rw [isCompact_levelSubgroup_bot_inf_normOne_iff]
  convert ((isProperMap_harishChandra_of_infiniteSplitComponent_le_of_compactSpace_quotient
    hA).isCompact_preimage (isCompact_singleton (x := 1))).image continuous_subtypeVal using 1
  ext k
  simp [← ker_harishChandra, and_comm]

/-- A level `K_∞` which contains `A_G(ℝ)^0` and is compact modulo it is generated by
`K_∞ ∩ G(𝔸_K)^1` and `A_G(ℝ)^0`. This holds for every affine group `G` of finite type over `K`. For
`G` connected reductive the compactness is not needed
(`TauCeti.AdelicPoints.inf_comap_normOne_sup_infiniteSplitComponent`). -/
theorem inf_comap_normOne_sup_infiniteSplitComponent_of_compactSpace_quotient :
    Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H) ⊔ infiniteSplitComponent H = Kinf := by
  refine Subgroup.inf_sup_eq_of_subset_mul hA fun k hk ↦ ?_
  -- The image of `A_G(ℝ)^0` under `H_G` is a closed subspace of `a_G`, so it contains `H_G(K_∞)`.
  let W := LinearMap.range (RealCharacterSpace.map (k := K) (Bialgebra.Quotient.mkBialgHom
    (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal H).toIdeal))
  have hW (x) : x ∈ (splitComponent H).map (harishChandra K H) ↔ x.toAdd ∈ W :=
    mem_map_harishChandra_splitComponent_iff
  obtain ⟨x, hx, hxk⟩ := (hW _).2 <| MonoidHom.toAdd_mem_of_compactSpace_quotient
    (f := ((harishChandra K H).comp (infiniteEmbed (𝓞 K) K H)).comp Kinf.subtype)
    (((continuous_harishChandra K H).comp continuous_infiniteEmbed).comp continuous_subtypeVal)
    W.isClosed_of_isModuleTopology
    (fun a ha ↦ (hW _).1 ⟨_, mem_infiniteSplitComponent_iff.1 (Subgroup.mem_subgroupOf.1 ha), rfl⟩)
    ⟨k, hk⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply] at hxk
  refine Set.mem_mul.2 ⟨k * (infiniteProjection (𝓞 K) K H x)⁻¹, ?_, _,
    infiniteProjection_mem_infiniteSplitComponent hx, inv_mul_cancel_right _ _⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, ← ker_harishChandra, MonoidHom.mem_ker, map_mul, map_inv,
    map_mul, map_inv, infiniteEmbed_infiniteProjection_of_mem_splitComponent hx, hxk,
    mul_inv_cancel]

end Compact

/-- **The levels which are compact modulo the split component.** A subgroup `K_∞` of `G(K_∞)`
contains `A_G(ℝ)^0` and is compact modulo it exactly when it is the product `C A_G(ℝ)^0` for a
compact subgroup `C` of `G(K_∞)`. This holds for every affine group `G` of finite type over `K`. -/
theorem exists_isCompact_sup_infiniteSplitComponent_eq_iff :
    (∃ C : Subgroup (InfinitePoints K H),
      IsCompact (C : Set (InfinitePoints K H)) ∧ C ⊔ infiniteSplitComponent H = Kinf) ↔
    infiniteSplitComponent H ≤ Kinf ∧
      CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    have := isCompact_iff_compactSpace.1 hC
    rw [sup_comm]
    exact ⟨le_sup_left,
      Subgroup.compactSpace_quotient_subgroupOf_sup Subgroup.le_normalizer_of_normal⟩
  · rintro ⟨hA, hK⟩
    exact ⟨_, isCompact_levelSubgroup_bot_inf_normOne_iff.1 <|
      isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient
        hA, inf_comap_normOne_sup_infiniteSplitComponent_of_compactSpace_quotient hA⟩

end Level

end TauCeti.AdelicPoints
