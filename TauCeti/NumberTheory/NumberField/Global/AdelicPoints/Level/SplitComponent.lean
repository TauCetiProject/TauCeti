/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.SplitComponent
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf

/-!
# Archimedean levels which are compact modulo the split component

Let `G = Spec H` be a connected reductive group over a number field `K`, and let `K_∞` be a subgroup
of `G(K_∞)` which contains the split component `A_G(ℝ)^0`
(`TauCeti.AdelicPoints.infiniteSplitComponent`). Write `K_∞ ∩ G(𝔸_K)^1` for the subgroup of `K_∞` on
which the Harish-Chandra map `H_G` is trivial. This file shows that multiplication is an isomorphism
of topological groups

`(K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0 ≃ K_∞`.

So `K_∞ / A_G(ℝ)^0` is homeomorphic to `K_∞ ∩ G(𝔸_K)^1`, and one is compact exactly when the other
is. If they are compact, then `K_∞` is closed in `G(K_∞)`, as the preimage of a compact subset of
`G(K_∞)/A_G(ℝ)^0`. This need not be assumed. The levels with this property are the products
`C A_G(ℝ)^0` for the compact subgroups `C` of `G(K_∞)`.

These levels include those used for the arithmetic locally symmetric spaces of `G`, which are
obtained by taking `C` maximal compact. They satisfy the three conditions on `K_∞` under which
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction` and
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering` study the level quotient
`X_U = G(K)\G(𝔸_K)/K_∞U`: the subgroup `K_∞` is closed, `K_∞ ∩ G(𝔸_K)^1` is compact, and `K_∞` and
`G(𝔸_K)^1` generate `G(𝔸_K)`. So for a compact level `U` the rational points act properly
discontinuously on `G(𝔸_K)/K_∞U` and `X_U` is Hausdorff. If moreover `U` is neat and `U' ≤ U` is
open, then the level map `X_{U'} → X_U` with the same `K_∞` at both levels is a finite covering of
degree `[U : U']`. The proper discontinuity and the degree formula pass to the subgroups of `K_∞`,
and the other results to its closed subgroups, for instance to every compact subgroup of `G(K_∞)`.

The condition `A_G(ℝ)^0 ≤ K_∞` is needed for the decomposition and for the generation of `G(𝔸_K)`:
the trivial subgroup of `𝔾ₘ(ℝ) = ℝ^×` is compact, but `𝔾ₘ(𝔸_ℚ)^1` is not all of `𝔾ₘ(𝔸_ℚ)`.

## Main declarations

* `TauCeti.AdelicPoints.infNormOneProdInfiniteSplitComponentEquiv`: the decomposition
  `(K_∞ ∩ G(𝔸_K)^1) × A_G(ℝ)^0 ≃ₜ* K_∞`.
* `TauCeti.AdelicPoints.quotientInfiniteSplitComponentHomeomorph`: the homeomorphism
  `K_∞ / A_G(ℝ)^0 ≃ₜ K_∞ ∩ G(𝔸_K)^1`.
* `TauCeti.AdelicPoints.isCompact_inf_comap_normOne_iff`: `K_∞ ∩ G(𝔸_K)^1` is compact exactly when
  `K_∞ / A_G(ℝ)^0` is.
* `TauCeti.AdelicPoints.exists_isCompact_sup_infiniteSplitComponent_eq_iff`: the levels which are
  compact modulo `A_G(ℝ)^0` are the products `C A_G(ℝ)^0` with `C` compact.
* `isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient`
  (in the namespace `TauCeti.AdelicPoints`),
  `TauCeti.AdelicPoints.isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient` and
  `TauCeti.AdelicPoints.levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le`: the
  three conditions on `K_∞`.
* `TauCeti.AdelicPoints.properlyDiscontinuousSMul_of_compactSpace_quotient_infiniteSplitComponent`,
  `TauCeti.AdelicPoints.LevelQuotient.t2Space_of_compactSpace_quotient_infiniteSplitComponent`,
  `LevelQuotient.isFiniteCover_levelMap_of_compactSpace_quotient_infiniteSplitComponent`,
  `LevelQuotient.natCard_preimage_levelMap_of_compactSpace_quotient_infiniteSplitComponent` and
  `LevelQuotient.isQuotientCoveringMap_levelMap_of_compactSpace_quotient_infiniteSplitComponent`
  (the last three in the namespace `TauCeti.AdelicPoints`): the consequences for the level
  quotients.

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

/-- **The quotient of `K_∞` by the split component is `K_∞ ∩ G(𝔸_K)^1`.** For `G` connected
reductive and `K_∞` containing `A_G(ℝ)^0`, sending `k` to its norm-one component is a homeomorphism
`K_∞ / A_G(ℝ)^0 ≃ₜ K_∞ ∩ G(𝔸_K)^1`. -/
def quotientInfiniteSplitComponentHomeomorph :
    Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf ≃ₜ
      ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H)) :=
  (ContinuousMonoidHom.quotientRangeHomeomorphOfRightInverse _ _
    (rightInverse_subgroupInclusion hH hA) (mem_subgroupOf_iff_proj_eq_one hH)
    (by rw [ContinuousMonoidHom.coe_subgroupInclusion, Subgroup.inclusion_range])).trans
    (Subgroup.subgroupOfContinuousMulEquivOfLe inf_le_left).toHomeomorph

/-- The homeomorphism `K_∞ / A_G(ℝ)^0 ≃ₜ K_∞ ∩ G(𝔸_K)^1` sends the class of `k` to `k` times the
inverse of its projection to the split component. -/
@[simp]
theorem coe_quotientInfiniteSplitComponentHomeomorph_mk (k : Kinf) :
    (quotientInfiniteSplitComponentHomeomorph hH hA
      (k : Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) : InfinitePoints K H) =
      k * (infiniteSplitComponentProj hH k : InfinitePoints K H)⁻¹ := by
  simp [quotientInfiniteSplitComponentHomeomorph]

/-- The inverse of the homeomorphism `K_∞ / A_G(ℝ)^0 ≃ₜ K_∞ ∩ G(𝔸_K)^1` sends `k` to its class. -/
@[simp]
theorem quotientInfiniteSplitComponentHomeomorph_symm_apply
    (k : ↥(Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H))) :
    (quotientInfiniteSplitComponentHomeomorph hH hA).symm k =
      ((⟨k, k.property.1⟩ : Kinf) : Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) := by
  simp [quotientInfiniteSplitComponentHomeomorph]

include hH hA in
/-- **Compactness modulo the split component.** For `G` connected reductive and `K_∞` containing
`A_G(ℝ)^0`, the group `K_∞ ∩ G(𝔸_K)^1` is compact exactly when `K_∞` is compact modulo
`A_G(ℝ)^0`. -/
theorem isCompact_inf_comap_normOne_iff :
    IsCompact ((Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H) :
      Subgroup (InfinitePoints K H)) : Set (InfinitePoints K H)) ↔
        CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) :=
  isCompact_iff_compactSpace.trans
    ⟨fun _ ↦ (quotientInfiniteSplitComponentHomeomorph hH hA).symm.compactSpace,
      fun _ ↦ (quotientInfiniteSplitComponentHomeomorph hH hA).compactSpace⟩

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

/-- A level `K_∞` which contains `A_G(ℝ)^0` is generated by `K_∞ ∩ G(𝔸_K)^1` and `A_G(ℝ)^0`. -/
theorem inf_comap_normOne_sup_infiniteSplitComponent :
    Kinf ⊓ (normOne K H).comap (infiniteEmbed (𝓞 K) K H) ⊔ infiniteSplitComponent H = Kinf := by
  refine le_antisymm (sup_le inf_le_left hA) fun k hk ↦ ?_
  obtain ⟨x, hx⟩ := (infNormOneProdInfiniteSplitComponentEquiv hH hA).surjective ⟨k, hk⟩
  rw [← Subtype.coe_mk k hk, ← hx, coe_infNormOneProdInfiniteSplitComponentEquiv_apply]
  exact Subgroup.mul_mem_sup x.1.property x.2.property

/-- **A level which contains `A_G(ℝ)^0` generates `G(𝔸_K)` together with `G(𝔸_K)^1`.** -/
theorem levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le :
    levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := (normOneProdSplitComponentEquiv hH).surjective x
  rw [normOneProdSplitComponentEquiv_apply, sup_comm]
  exact Subgroup.mul_mem_sup y.1.property
    ((splitComponent_le_levelSubgroup_iff H).2 hA y.2.property)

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

/-- **The kernel of the Harish-Chandra map on `K_∞` is compact.** Let `G` be connected reductive and
let `K_∞` contain `A_G(ℝ)^0` and be compact modulo it. Then the subgroup `K_∞ ∩ G(𝔸_K)^1` of
`G(𝔸_K)` is compact. -/
theorem
    isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)) :=
  isCompact_levelSubgroup_bot_inf_normOne_iff.2 <|
    (isCompact_inf_comap_normOne_iff hH hA).2 inferInstance

omit hH in
/-- **A level which contains the split component and is compact modulo it is closed in `G(K_∞)`.**
This holds for every affine group `G` of finite type over `K`; it need not be reductive. -/
theorem isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient :
    IsClosed (Kinf : Set (InfinitePoints K H)) := by
  -- `K_∞` is the preimage of a compact subset of the Hausdorff space `G(K_∞)/A_G(ℝ)^0`.
  have := isClosed_infiniteSplitComponent H
  have hc := isCompact_range (Subgroup.continuous_quotientSubgroupOfToQuotient
    (infiniteSplitComponent H) Kinf)
  rw [← QuotientGroup.mk_surjective.range_comp, Subgroup.quotientSubgroupOfToQuotient_comp_mk,
    Set.range_comp, Subtype.range_coe] at hc
  have h := hc.isClosed.preimage QuotientGroup.continuous_mk
  rwa [QuotientGroup.preimage_image_mk_eq_mul, ← Subgroup.mul_normal, sup_eq_left.2 hA] at h

/-! ### Level quotients of connected reductive groups -/

variable {U U' : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
  (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))

include hU

omit hA in
/-- **The rational points of a connected reductive group act properly discontinuously on
`G(𝔸_K)/K_∞U`** if `U` is compact and `K_∞` is compact modulo `K_∞ ∩ A_G(ℝ)^0`. This covers the
compact `K_∞` and the `K_∞` which contain `A_G(ℝ)^0` and are compact modulo it. -/
theorem properlyDiscontinuousSMul_of_compactSpace_quotient_infiniteSplitComponent :
    ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
      (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U Kinf) := by
  -- The action maps to the one for the larger level `A_G(ℝ)^0 K_∞`, which contains `A_G(ℝ)^0`.
  have hA : infiniteSplitComponent H ≤ infiniteSplitComponent H ⊔ Kinf := le_sup_left
  have : CompactSpace (↥(infiniteSplitComponent H ⊔ Kinf) ⧸
      (infiniteSplitComponent H).subgroupOf (infiniteSplitComponent H ⊔ Kinf)) :=
    Subgroup.compactSpace_quotient_subgroupOf_sup Subgroup.le_normalizer_of_normal
  have := properlyDiscontinuousSMul_quotient_levelSubgroup hU
    (isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient hA)
    (isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient
      hH hA)
    (levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le hH hA)
  exact properlyDiscontinuousSMul_quotient_levelSubgroup_of_le (le_refl U)
    (le_sup_right : Kinf ≤ infiniteSplitComponent H ⊔ Kinf)

namespace LevelQuotient

omit hA in
/-- **Level quotients of connected reductive groups are Hausdorff** if `U` is compact and `K_∞` is
closed and compact modulo `K_∞ ∩ A_G(ℝ)^0`. If `K_∞` contains `A_G(ℝ)^0`, then it is closed by
`TauCeti.AdelicPoints.isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient`. -/
theorem t2Space_of_compactSpace_quotient_infiniteSplitComponent
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H))) : T2Space (LevelQuotient U Kinf) := by
  have := properlyDiscontinuousSMul_of_compactSpace_quotient_infiniteSplitComponent hH hU
    (Kinf := Kinf)
  exact t2Space_of_properlyDiscontinuousSMul hU.isClosed hKc

variable (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U)) (h : U' ≤ U)

include htf

omit hA in
/-- **The degree of a level map of a connected reductive group is `[U : U']`.** Let `U' ≤ U` be
levels with `U` compact, such that the arithmetic groups `Γ_{x,U}` are torsion free. If `K_∞` is
compact modulo `K_∞ ∩ A_G(ℝ)^0`, then every fibre of `X_{U'} → X_U` has `[U : U']` points. If the
index is infinite, both sides are `0`. -/
theorem natCard_preimage_levelMap_of_compactSpace_quotient_infiniteSplitComponent
    (q : LevelQuotient U Kinf) :
    Nat.card (levelMap h (le_refl Kinf) ⁻¹' {q}) = U'.relIndex U :=
  have := properlyDiscontinuousSMul_of_compactSpace_quotient_infiniteSplitComponent hH hU
    (Kinf := Kinf)
  natCard_preimage_levelMap_of_properlyDiscontinuousSMul htf h q

variable (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K H)))
  (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))

include hU' hKc

omit hA in
/-- **Level maps of connected reductive groups are finite coverings.** Let `U' ≤ U` be levels with
`U` compact and `U'` open, such that the arithmetic groups `Γ_{x,U}` are torsion free, for instance
with `U` neat. If `K_∞` is closed and compact modulo `K_∞ ∩ A_G(ℝ)^0`, then `X_{U'} → X_U` is a
finite covering map. If `K_∞` contains `A_G(ℝ)^0`, then it is closed by
`TauCeti.AdelicPoints.isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient`. -/
theorem isFiniteCover_levelMap_of_compactSpace_quotient_infiniteSplitComponent :
    IsFiniteCover (levelMap h (le_refl Kinf) (R := 𝓞 K)) :=
  have := properlyDiscontinuousSMul_of_compactSpace_quotient_infiniteSplitComponent hH hU
    (Kinf := Kinf)
  isFiniteCover_levelMap_of_properlyDiscontinuousSMul htf h hU hU' hKc

omit hA in
/-- **Level maps of connected reductive groups are principal coverings at normal levels.** In the
situation of `isFiniteCover_levelMap_of_compactSpace_quotient_infiniteSplitComponent`, let `U'` be
normal in `U`. Then `X_{U'} → X_U` is a principal covering for the group `U/U'`. -/
theorem isQuotientCoveringMap_levelMap_of_compactSpace_quotient_infiniteSplitComponent
    [(U'.subgroupOf U).Normal] :
    letI := mulActionQuotientSubgroupOf Kinf h
    IsQuotientCoveringMap (levelMap h (le_refl Kinf) (R := 𝓞 K)) (U ⧸ U'.subgroupOf U) :=
  have := properlyDiscontinuousSMul_of_compactSpace_quotient_infiniteSplitComponent hH hU
    (Kinf := Kinf)
  isQuotientCoveringMap_levelMap_of_properlyDiscontinuousSMul htf h hU' hKc

end LevelQuotient

end Level

end TauCeti.AdelicPoints
