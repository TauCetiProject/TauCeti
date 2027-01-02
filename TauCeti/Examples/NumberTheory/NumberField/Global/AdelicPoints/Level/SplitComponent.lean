/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.SplitComponent
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.MultiplicativeGroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.Rat
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Examples of archimedean levels and the split component

For `G = 𝔾ₘ` over `ℚ` the group of infinite points is `ℝ^×`, the split component `A_G(ℝ)^0` is the
group of positive real numbers, and `G(ℝ) ∩ G(𝔸_ℚ)^1 = {±1}`.

* For `K_∞ = ℝ_{>0}` the subgroup `K_∞ ∩ G(𝔸_ℚ)^1` is trivial.
* For `K_∞ = ℝ^×` it is `{±1}`, which is compact.
* For `K_∞ = {±1}`, which does not contain `A_G(ℝ)^0`, the groups `K_∞` and `G(𝔸_ℚ)^1` do not
  generate `G(𝔸_ℚ)`.

If `G` is a group without nontrivial rational characters, for instance `SLₙ`, then `A_G(ℝ)^0` is
trivial and the condition on `K_∞` is that it is compact.

If `G` is any connected reductive group and `C` is a compact subgroup of `G(K_∞)`, then
`K_∞ = C A_G(ℝ)^0` satisfies the three conditions of
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ProperAction`: it is closed, its
norm-one part is compact, and it generates `G(𝔸_K)` together with `G(𝔸_K)^1`. So for a compact
level `U` the rational points act properly discontinuously on `G(𝔸_K)/K_∞U`, and the level quotient
is Hausdorff.
-/

public section

noncomputable section

open NumberField
open scoped LaurentPolynomial

universe u

namespace TauCeti.AdelicPoints

open GlobalNumberFields MultiplicativeGroup

/-- **The infinite points of `𝔾ₘ` over `ℚ` of norm one are `±1`.** -/
theorem infiniteEmbed_mem_normOne_laurentPolynomial_rat_iff {y : InfinitePoints ℚ ℚ[T;T⁻¹]} :
    infiniteEmbed (𝓞 ℚ) ℚ ℚ[T;T⁻¹] y ∈ normOne ℚ ℚ[T;T⁻¹] ↔
      pointsMulEquiv y = 1 ∨ pointsMulEquiv y = -1 := by
  have h (a b : (InfiniteAdeleRing ℚ)ˣ) : a = b ↔
      InfiniteAdeleRing.ratContinuousAlgEquiv (a : InfiniteAdeleRing ℚ) =
        InfiniteAdeleRing.ratContinuousAlgEquiv (b : InfiniteAdeleRing ℚ) := by
    rw [EmbeddingLike.apply_eq_iff_eq, Units.ext_iff]
  rw [mem_normOne_laurentPolynomial_iff, pointsMulEquiv_infiniteEmbed, Units.ext_iff,
    ← NNReal.coe_inj, coe_ideleNorm_ofInfiniteIdele_rat, h, h]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one, NNReal.coe_one, abs_eq zero_le_one]

variable {K : Type u} [Field K] [NumberField K]

/-- **`K_∞ = ℝ_{>0}`**: a level which is the split component has trivial norm-one part. -/
example : infiniteSplitComponent (FiniteTypeCommHopfAlgCat.of K K[T;T⁻¹]) ⊓
    (normOne K K[T;T⁻¹]).comap (infiniteEmbed (𝓞 K) K K[T;T⁻¹]) = ⊥ :=
  infiniteSplitComponent_inf_comap_normOne _

/-- **`K_∞ = ℝ^×`**: the norm-one part of `𝔾ₘ(ℝ)` is compact. It consists of `±1` by
`TauCeti.AdelicPoints.infiniteEmbed_mem_normOne_laurentPolynomial_rat_iff`. -/
example : IsCompact {y : InfinitePoints ℚ ℚ[T;T⁻¹] |
    infiniteEmbed (𝓞 ℚ) ℚ ℚ[T;T⁻¹] y ∈ normOne ℚ ℚ[T;T⁻¹]} := by
  simp_rw [infiniteEmbed_mem_normOne_laurentPolynomial_rat_iff, ← MulEquiv.eq_symm_apply]
  exact (Set.toFinite {pointsMulEquiv.symm 1, pointsMulEquiv.symm (-1)}).isCompact

/-- **Generation can fail for a level which does not contain the split component.** The level
`K_∞ = {±1}` of `𝔾ₘ` over `ℚ`, the group of infinite points of norm one, does not generate
`𝔾ₘ(𝔸_ℚ)` together with `𝔾ₘ(𝔸_ℚ)^1`. -/
example : levelSubgroup ⊥ ((normOne ℚ ℚ[T;T⁻¹]).comap (infiniteEmbed (𝓞 ℚ) ℚ ℚ[T;T⁻¹])) ⊔
    normOne ℚ ℚ[T;T⁻¹] ≠ ⊤ := by
  rw [levelSubgroup_bot_eq_map, sup_eq_right.2 (Subgroup.map_comap_le _ _)]
  intro h
  have h2 : (pointsMulEquiv (R := ℚ)).symm (positiveRealIdele ℚ (Units.mk0 2 two_ne_zero)) ∈
      normOne ℚ ℚ[T;T⁻¹] := h ▸ Subgroup.mem_top _
  rw [mem_normOne_laurentPolynomial_iff, MulEquiv.apply_symm_apply] at h2
  simpa [h2] using coe_ideleNorm_positiveRealIdele (K := ℚ) (Units.mk0 2 two_ne_zero)

/-- **Groups without rational characters.** The split component is trivial, so that the condition on
an archimedean level is that it is compact. -/
example {H : FiniteTypeCommHopfAlgCat.{u, u} K} [Subsingleton (GroupLike K H)]
    (Kinf : Subgroup (InfinitePoints K H)) :
    CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) ↔
      IsCompact (Kinf : Set (InfinitePoints K H)) := by
  rw [infiniteSplitComponent_eq_bot, Subgroup.bot_subgroupOf, isCompact_iff_compactSpace]
  exact ⟨fun _ ↦ (QuotientGroup.isProperMap_mk_of_isCompact (N := (⊥ : Subgroup Kinf))
    (by simp)).compactSpace, fun _ ↦ inferInstance⟩

/-- **The level `K_∞ = C A_G(ℝ)^0`** for `G` connected reductive and a compact subgroup `C` of
`G(K_∞)`, for instance a maximal one. The rational points act properly discontinuously on
`G(𝔸_K)/K_∞U` for a compact level `U`, and the level quotient is Hausdorff. -/
example {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : reductiveCommHopfAlgProperty K H)
    {C : Subgroup (InfinitePoints K H)} (hC : IsCompact (C : Set (InfinitePoints K H)))
    {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H))) :
    ProperlyDiscontinuousSMul (WithConv (H →ₐ[K] K))
        (AdelicPoints (𝓞 K) K H ⧸ levelSubgroup U (C ⊔ infiniteSplitComponent H)) ∧
      T2Space (LevelQuotient U (C ⊔ infiniteSplitComponent H)) := by
  obtain ⟨hA, _⟩ := exists_isCompact_sup_infiniteSplitComponent_eq_iff.1 ⟨C, hC, rfl⟩
  have hKc := isClosed_of_infiniteSplitComponent_le_of_compactSpace_quotient hA
  have hK :=
    isCompact_levelSubgroup_bot_inf_normOne_of_infiniteSplitComponent_le_of_compactSpace_quotient hA
  have hKH := levelSubgroup_bot_sup_normOne_eq_top_of_infiniteSplitComponent_le hH hA
  exact ⟨properlyDiscontinuousSMul_quotient_levelSubgroup hU hKc hK hKH,
    LevelQuotient.t2Space hU hKc hK hKH⟩

end TauCeti.AdelicPoints
