/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.SplitComponent
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf

/-!
# Archimedean levels which are compact modulo the split component

Let `G = Spec H` be a connected reductive group over a number field `K`, and let `K_∞` be a subgroup
of `G(K_∞)` which contains the split component `A_G(ℝ)^0`
(`TauCeti.AdelicPoints.infiniteSplitComponent`). Write `K_∞ ∩ G(𝔸_K)^1` for the subgroup of `K_∞` on
which the Harish-Chandra map `H_G` is trivial. This file shows that multiplication is an isomorphism
of topological groups

`(K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0 ≃ K_∞`.

So `K_∞ / A_G(ℝ)^0` is isomorphic to `K_∞ ∩ G(𝔸_K)^1` as a topological group, and one is compact
exactly when the other is. If they are compact, then `K_∞` is closed in `G(K_∞)`, as the preimage of
a compact subset of `G(K_∞)/A_G(ℝ)^0`. This need not be assumed. The levels with this property are
the products `C A_G(ℝ)^0` for the compact subgroups `C` of `G(K_∞)`. If `K_∞ / A_G(ℝ)^0` is compact,
then `K_∞` is closed and `K_∞ ∩ G(𝔸_K)^1` is compact for every affine group `G` of finite type.

These levels include those used for the arithmetic locally symmetric spaces of `G`, which are
obtained by taking `C` maximal compact. They satisfy the three conditions on `K_∞` under which
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction` and
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering` study the level quotient
`X_U = G(K)\G(𝔸_K)/K_∞U`: the subgroup `K_∞` is closed, `K_∞ ∩ G(𝔸_K)^1` is compact, and `K_∞` and
`G(𝔸_K)^1` generate `G(𝔸_K)`. So for a compact level `U` the rational points act properly
discontinuously on `G(𝔸_K)/K_∞U` and `X_U` is Hausdorff. If moreover `U` is neat and `U' ≤ U` is
open in `U`, then the level map `X_{U'} → X_U` with the same `K_∞` at both levels is a finite
covering of degree `[U : U']`. More generally, the Hausdorff property holds for every closed `K_∞`
which is compact modulo `K_∞ ∩ A_G(ℝ)^0`, for instance for every compact subgroup of `G(K_∞)`, and
the other results hold also if `K_∞` is not closed.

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
* `isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient`,
  `isClosed_archimedeanLevel_of_infiniteSplitComponent_le_of_compactSpace_quotient` and
  `levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le` (in the namespace
  `TauCeti.AdelicPoints`): the three conditions on `K_∞`.
* The consequences for the level quotients (in the namespace `TauCeti.AdelicPoints`):
  `properlyDiscontinuousSMul_quotient_levelSubgroup_of_compactSpace_quotient_infiniteSplitComponent`,
  `LevelQuotient.t2Space_of_compactSpace_quotient_infiniteSplitComponent`,
  `LevelQuotient.isFiniteCover_levelMap_of_compactSpace_quotient_infiniteSplitComponent`,
  `LevelQuotient.natCard_preimage_levelMap_of_compactSpace_quotient_infiniteSplitComponent` and
  `LevelQuotient.isQuotientCoveringMap_levelMap_of_compactSpace_quotient_infiniteSplitComponent`.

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

omit hA in
/-- **The levels which are compact modulo the split component.** For `G` connected reductive, a
subgroup `K_∞` of `G(K_∞)` contains `A_G(ℝ)^0` and is compact modulo it exactly when it is the
product `C A_G(ℝ)^0` for a compact subgroup `C` of `G(K_∞)`. -/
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
    exact ⟨_, (isCompact_inf_comap_normOne_iff hH hA).2 hK,
      inf_comap_normOne_sup_infiniteSplitComponent hH hA⟩

variable [CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf)]

omit hH in
/-- **A level which contains the split component and is compact modulo it is closed in `G(K_∞)`.**
This holds for every affine group `G` of finite type over `K`; it need not be reductive. -/
theorem isClosed_archimedeanLevel_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsClosed (Kinf : Set (InfinitePoints K H)) :=
  Subgroup.isClosed_of_compactSpace_quotient_subgroupOf hA (isClosed_infiniteSplitComponent H)

omit hH in
/-- **The kernel of the Harish-Chandra map on `K_∞` is compact.** Let `K_∞` contain `A_G(ℝ)^0` and
be compact modulo it. Then the subgroup `K_∞ ∩ G(𝔸_K)^1` of `G(𝔸_K)` is compact. This holds for
every affine group `G` of finite type over `K`. For `G` connected reductive the converse is true
(`TauCeti.AdelicPoints.isCompact_inf_comap_normOne_iff`). -/
theorem
    isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)) := by
  -- `K_∞` lies in `L A_G(ℝ)^0` for a compact set `L`. If `l a` has norm one, with `l ∈ L` and
  -- `a ∈ A_G(ℝ)^0`, then `H_G(a) ∈ H_G(L)⁻¹`, so `a` lies in a compact set.
  obtain ⟨L, hL, hKL⟩ := QuotientGroup.exists_isCompact_subset_image_mk <| isCompact_range <|
    Subgroup.continuous_quotientSubgroupOfToQuotient (infiniteSplitComponent H) Kinf
  have hB := ((isClosedEmbedding_harishChandra_splitComponent H).isCompact_preimage
    (hL.image ((continuous_harishChandra K H).comp continuous_infiniteEmbed)).inv).image
      continuous_subtypeVal
  refine ((hL.image (continuous_infiniteEmbed (R := 𝓞 K))).mul hB).of_isClosed_subset
    ((isClosed_levelSubgroup (by simp)
      (isClosed_archimedeanLevel_of_infiniteSplitComponent_le_of_compactSpace_quotient hA)).inter
        (isClosed_normOne K H)) ?_
  rw [levelSubgroup_bot_eq_map]
  rintro _ ⟨⟨k, hk, rfl⟩, hk1⟩
  obtain ⟨l, hl, hlk⟩ := hKL ⟨((⟨k, hk⟩ : Kinf) : Kinf ⧸ _), rfl⟩
  rw [Subgroup.quotientSubgroupOfToQuotient_apply_mk, QuotientGroup.eq,
    mem_infiniteSplitComponent_iff] at hlk
  have hk1' : harishChandra K H (infiniteEmbed (𝓞 K) K H k) = 1 := by
    rw [← MonoidHom.mem_ker, ker_harishChandra]
    exact hk1
  exact Set.mem_mul.2 ⟨_, ⟨l, hl, rfl⟩, _, ⟨⟨_, hlk⟩, ⟨l, hl, by simp [hk1']⟩, rfl⟩, by simp⟩

/-! ### Level quotients of connected reductive groups -/

variable {U U' : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
  (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))

include hU

omit hA in
/-- **The rational points of a connected reductive group act properly discontinuously on
`G(𝔸_K)/K_∞U`** if `U` is compact and `K_∞` is compact modulo `K_∞ ∩ A_G(ℝ)^0`. This covers the
compact `K_∞` and the `K_∞` which contain `A_G(ℝ)^0` and are compact modulo it. -/
theorem
  properlyDiscontinuousSMul_quotient_levelSubgroup_of_compactSpace_quotient_infiniteSplitComponent :
    ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf) := by
  -- The action maps to the one for the larger level `A_G(ℝ)^0 K_∞`, which contains `A_G(ℝ)^0`.
  have hA : infiniteSplitComponent H ≤ infiniteSplitComponent H ⊔ Kinf := le_sup_left
  have : CompactSpace (↥(infiniteSplitComponent H ⊔ Kinf) ⧸
      (infiniteSplitComponent H).subgroupOf (infiniteSplitComponent H ⊔ Kinf)) :=
    Subgroup.compactSpace_quotient_subgroupOf_sup Subgroup.le_normalizer_of_normal
  have := properlyDiscontinuousSMul_quotient_levelSubgroup hU
    (isClosed_archimedeanLevel_of_infiniteSplitComponent_le_of_compactSpace_quotient hA)
    (isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient
      hA)
    (levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le hH hA)
  exact properlyDiscontinuousSMul_quotient_levelSubgroup_of_le (le_refl U)
    (le_sup_right : Kinf ≤ infiniteSplitComponent H ⊔ Kinf)

namespace LevelQuotient

omit hA in
/-- **Level quotients of connected reductive groups are Hausdorff** if `U` is compact and `K_∞` is
closed and compact modulo `K_∞ ∩ A_G(ℝ)^0`. If `K_∞` contains `A_G(ℝ)^0`, then it is closed by
`isClosed_archimedeanLevel_of_infiniteSplitComponent_le_of_compactSpace_quotient`. -/
theorem t2Space_of_compactSpace_quotient_infiniteSplitComponent
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H))) : T2Space (LevelQuotient U Kinf) := by
  have :=
    properlyDiscontinuousSMul_quotient_levelSubgroup_of_compactSpace_quotient_infiniteSplitComponent
      hH hU (Kinf := Kinf)
  exact t2Space_of_properlyDiscontinuousSMul hU.isClosed hKc

variable (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U)) (h : U' ≤ U)

include htf

omit hA in
/-- **The degree of a level map of a connected reductive group is `[K_∞ : K_∞'] [U : U']`.** Let
`U' ≤ U` and `K_∞' ≤ K_∞` be levels with `U` compact, such that the arithmetic groups `Γ_{x,U}` are
torsion free. If `K_∞` is compact modulo `K_∞ ∩ A_G(ℝ)^0`, then this is the `Nat.card` of every
fibre of `X_{U'} → X_U`. If one of the indices is infinite, both sides are `0` by convention. -/
theorem natCard_preimage_levelMap_of_compactSpace_quotient_infiniteSplitComponent
    {Kinf' : Subgroup (InfinitePoints K H)} (hK : Kinf' ≤ Kinf) (q : LevelQuotient U Kinf) :
    Nat.card (levelMap h hK ⁻¹' {q}) = Kinf'.relIndex Kinf * U'.relIndex U :=
  have :=
    properlyDiscontinuousSMul_quotient_levelSubgroup_of_compactSpace_quotient_infiniteSplitComponent
      hH hU (Kinf := Kinf)
  natCard_preimage_levelMap_of_properlyDiscontinuousSMul htf h hK q

variable (hU' : IsOpen (U'.subgroupOf U : Set U))

include hU'

omit hA in
/-- **Level maps of connected reductive groups are finite coverings.** Let `U' ≤ U` be levels with
`U` compact and `U'` open in `U`, such that the arithmetic groups `Γ_{x,U}` are torsion free, for
instance with `U` neat. If `K_∞` is compact modulo `K_∞ ∩ A_G(ℝ)^0`, then `X_{U'} → X_U` is a finite
covering map. Here `K_∞` need not be closed. -/
theorem isFiniteCover_levelMap_of_compactSpace_quotient_infiniteSplitComponent :
    IsFiniteCover (levelMap h (le_refl Kinf) (R := 𝓞 K)) :=
  have :=
    properlyDiscontinuousSMul_quotient_levelSubgroup_of_compactSpace_quotient_infiniteSplitComponent
      hH hU (Kinf := Kinf)
  have := isCompact_iff_compactSpace.1 hU
  have := Subgroup.quotient_finite_of_isOpen _ hU'
  have : U'.IsFiniteRelIndex U := ⟨Subgroup.index_ne_zero_of_finite⟩
  isFiniteCover_levelMap_of_properlyDiscontinuousSMul htf h hU.isClosed hU'

omit hA in
/-- **Level maps of connected reductive groups are principal coverings at normal levels.** In the
situation of `isFiniteCover_levelMap_of_compactSpace_quotient_infiniteSplitComponent`, let `U'` be
normal in `U`. Then `X_{U'} → X_U` is a principal covering for the group `U/U'`. -/
theorem isQuotientCoveringMap_levelMap_of_compactSpace_quotient_infiniteSplitComponent
    [(U'.subgroupOf U).Normal] :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsQuotientCoveringMap (levelMap h (le_refl Kinf) (R := 𝓞 K)) (U ⧸ U'.subgroupOf U) :=
  have :=
    properlyDiscontinuousSMul_quotient_levelSubgroup_of_compactSpace_quotient_infiniteSplitComponent
      hH hU (Kinf := Kinf)
  isQuotientCoveringMap_levelMap_of_properlyDiscontinuousSMul htf h hU.isClosed hU'

end LevelQuotient

end Level

end TauCeti.AdelicPoints
