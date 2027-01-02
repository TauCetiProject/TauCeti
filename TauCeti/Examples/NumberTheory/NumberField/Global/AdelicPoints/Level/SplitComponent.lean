/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.SplitComponent
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.MultiplicativeGroup

/-!
# Archimedean levels of `𝔾ₘ` and of groups without rational characters

For `G = 𝔾ₘ` over `ℚ` the group of infinite points is `ℝ^×`, the split component `A_G(ℝ)^0` is the
group of positive real numbers, and `G(ℝ) ∩ G(𝔸_ℚ)^1 = {±1}`.

* For `K_∞ = ℝ_{>0}` the subgroup `K_∞ ∩ G(𝔸_ℚ)^1` is trivial.
* For `K_∞ = ℝ^×` it is `{±1}`, and the decomposition of `K_∞` is `ℝ^× = {±1} × ℝ_{>0}`.
* For `K_∞ = {±1}`, which does not contain `A_G(ℝ)^0`, the groups `K_∞` and `G(𝔸_ℚ)^1` do not
  generate `G(𝔸_ℚ)`.

If `G` is a connected reductive group without nontrivial rational characters, for instance `SLₙ`,
then `A_G(ℝ)^0` is trivial and the condition on `K_∞` is that it is compact.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal LaurentPolynomial

universe u

namespace TauCeti.AdelicPoints

open GlobalNumberFields MultiplicativeGroup

/-- **The infinite points of `𝔾ₘ` over `ℚ` of norm one are `±1`.** -/
theorem infiniteEmbed_mem_normOne_laurentPolynomial_rat_iff {y : InfinitePoints ℚ ℚ[T;T⁻¹]} :
    infiniteEmbed (𝓞 ℚ) ℚ ℚ[T;T⁻¹] y ∈ normOne ℚ ℚ[T;T⁻¹] ↔
      pointsMulEquiv y = 1 ∨ pointsMulEquiv y = -1 := by
  have hw : (default : InfinitePlace ℚ).IsReal := IsTotallyReal.isReal _
  let f := Completion.extensionEmbeddingOfIsReal hw
  have hf : Function.Injective f := f.injective
  have hnorm (x : (default : InfinitePlace ℚ).Completion) : ‖f x‖ = ‖x‖ :=
    (Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _) x
  have hext {a b : (InfiniteAdeleRing ℚ)ˣ} :
      a = b ↔ f ((a : InfiniteAdeleRing ℚ) default) = f ((b : InfiniteAdeleRing ℚ) default) := by
    rw [hf.eq_iff, Units.ext_iff, funext_iff, Unique.forall_iff]
  have hneg : f ((-1 : InfiniteAdeleRing ℚ) default) = -1 :=
    (congrArg f (Pi.neg_apply _ _)).trans (by simp)
  rw [normOne_laurentPolynomial, Subgroup.mem_comap, MonoidHom.mem_ker, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, pointsMulEquiv_infiniteEmbed, Units.ext_iff, ← NNReal.coe_inj,
    coe_ideleNorm_ofInfiniteIdele, Fintype.prod_unique, completionNormalizedAbsValue_apply,
    hw.mult_eq_one, pow_one, ← hnorm, Units.val_one, NNReal.coe_one, Real.norm_eq_abs,
    abs_eq zero_le_one, hext, hext]
  simp [hneg]

variable {K : Type u} [Field K] [NumberField K]

/-- **`K_∞ = ℝ_{>0}`**: a level which is the split component has trivial norm-one part. -/
example : infiniteSplitComponent (FiniteTypeCommHopfAlgCat.of K K[T;T⁻¹]) ⊓
    (normOne K K[T;T⁻¹]).comap (infiniteEmbed (𝓞 K) K K[T;T⁻¹]) = ⊥ :=
  infiniteSplitComponent_inf_comap_normOne _

/-- **`K_∞ = ℝ^×`**: the norm-one part of `𝔾ₘ(ℝ)` is `{±1}`, and it is a compact group. -/
example : IsCompact {y : InfinitePoints ℚ ℚ[T;T⁻¹] |
    infiniteEmbed (𝓞 ℚ) ℚ ℚ[T;T⁻¹] y ∈ normOne ℚ ℚ[T;T⁻¹]} := by
  simp_rw [infiniteEmbed_mem_normOne_laurentPolynomial_rat_iff, ← MulEquiv.eq_symm_apply]
  exact (Set.toFinite {pointsMulEquiv.symm 1, pointsMulEquiv.symm (-1)}).isCompact

/-- **The level has to contain the split component.** The level `K_∞ = {±1}` of `𝔾ₘ` over `ℚ`, the
group of infinite points of norm one, does not generate `𝔾ₘ(𝔸_ℚ)` together with `𝔾ₘ(𝔸_ℚ)^1`. -/
example : levelSubgroup ⊥ ((normOne ℚ ℚ[T;T⁻¹]).comap (infiniteEmbed (𝓞 ℚ) ℚ ℚ[T;T⁻¹])) ⊔
    normOne ℚ ℚ[T;T⁻¹] ≠ ⊤ := by
  rw [levelSubgroup_bot_eq_map, sup_eq_right.2 (Subgroup.map_comap_le _ _)]
  intro h
  have h2 : (pointsMulEquiv (R := ℚ)).symm (positiveRealIdele ℚ (Units.mk0 2 two_ne_zero)) ∈
      normOne ℚ ℚ[T;T⁻¹] := h ▸ Subgroup.mem_top _
  rw [normOne_laurentPolynomial, Subgroup.mem_comap, MonoidHom.mem_ker, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply, Units.ext_iff, ← NNReal.coe_inj,
    coe_ideleNorm_positiveRealIdele] at h2
  simp at h2

/-- **Groups without rational characters.** The split component is trivial, so that the condition on
an archimedean level is that it is compact. -/
example {H : FiniteTypeCommHopfAlgCat.{u, u} K} [Subsingleton (GroupLike K H)]
    (hH : reductiveCommHopfAlgProperty K H) (Kinf : Subgroup (InfinitePoints K H)) :
    CompactSpace (Kinf ⧸ (infiniteSplitComponent H).subgroupOf Kinf) ↔
      IsCompact (Kinf : Set (InfinitePoints K H)) := by
  rw [← isCompact_inf_comap_normOne_iff hH (infiniteSplitComponent_eq_bot H ▸ bot_le),
    normOne_eq_top, Subgroup.comap_top, inf_top_eq]

/-- **The level `K_∞ = C A_G(ℝ)^0`** for a compact subgroup `C` of `G(K_∞)`, for instance a maximal
one: the level quotients of a connected reductive group at a compact level `U` are Hausdorff. -/
example {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : reductiveCommHopfAlgProperty K H)
    {C : Subgroup (InfinitePoints K H)} (hC : IsCompact (C : Set (InfinitePoints K H)))
    {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H))) :
    T2Space (LevelQuotient U (C ⊔ infiniteSplitComponent H)) := by
  obtain ⟨hA, _⟩ := (exists_isCompact_sup_infiniteSplitComponent_eq_iff hH).1 ⟨C, hC, rfl⟩
  exact LevelQuotient.t2Space_of_compactSpace_quotient_infiniteSplitComponent hH hU
    (isClosed_of_infiniteSplitComponent_le hH hA)

end TauCeti.AdelicPoints
