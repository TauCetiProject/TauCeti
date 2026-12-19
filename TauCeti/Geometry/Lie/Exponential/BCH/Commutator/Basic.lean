/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.BCH.Bracket
import TauCeti.Topology.Algebra.Lie.Bracket

/-!
# The group commutator in exponential coordinates

For a finite-dimensional real Lie group, write `bch X Y = lieLog (lieExp X * lieExp Y)`
near the origin. The quadratic term of `bch X Y - bch Y X` is the Lie bracket. It has
the same sign in the logarithm of the group commutator `⁅g, h⁆ = g * h * g⁻¹ * h⁻¹`.

Using `TauCeti.isBigO_lieLocalBCH_representative_sub_swap_sub_bracket`, the results
`TauCeti.isBigO_lieLog_commutatorElement_lieExp_sub_bracket` and
`TauCeti.eventually_lieExp_lieLog_commutatorElement_lieExp` give
`⁅exp X, exp Y⁆ = exp (⁅X, Y⁆ + O(‖(X, Y)‖³))` near the origin. This estimate
controls the error in the commutator product formula in
`TauCeti.Geometry.Lie.Exponential.BCH.Commutator.ProductFormula`.

## References

* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras*, Chapter 3, on the
  Lie bracket and the local group law.
-/

public section

open Asymptotics Filter
open scoped ContDiff Manifold Topology commutatorElement

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

namespace TauCeti

/-- Near the origin, exponentiating the local logarithm of the group commutator of two
exponentials recovers the commutator. -/
theorem eventually_lieExp_lieLog_commutatorElement_lieExp :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    ∀ᶠ p : LeftInvariantDerivation I G × LeftInvariantDerivation I G in 𝓝 (0, 0),
      lieExp (lieLog (I := I) ⁅lieExp p.1, lieExp p.2⁆) = ⁅lieExp p.1, lieExp p.2⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have he := (contMDiff_lieExp (I := I) (G := G)).continuous
  have hc : Continuous (fun p : LeftInvariantDerivation I G × LeftInvariantDerivation I G ↦
      ⁅lieExp p.1, lieExp p.2⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  have ht := hc.tendsto (0, 0)
  simp only [lieExp_zero, commutatorElement_one_right] at ht
  exact ht.eventually (eventually_lieExp_lieLog (I := I) (G := G))

/-- The logarithm of the group commutator of two exponentials is their Lie bracket
up to an error of order three in the pair of inputs at the origin. -/
theorem isBigO_lieLog_commutatorElement_lieExp_sub_bracket :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    (fun p : LeftInvariantDerivation I G × LeftInvariantDerivation I G ↦
      lieLog (I := I) ⁅lieExp p.1, lieExp p.2⁆ - ⁅p.1, p.2⁆)
      =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let 𝔤 := LeftInvariantDerivation I G
  let f : 𝔤 × 𝔤 → 𝔤 := fun p ↦ lieLog (I := I) (lieExp p.1 * lieExp p.2)
  let q : 𝔤 × 𝔤 → 𝔤 × 𝔤 := fun p ↦ (f p, -f p.swap)
  have hf : f =O[𝓝 (0, 0)] fun p ↦ p := by
    simpa only [f, Prod.mk_zero_zero, Prod.fst_zero, Prod.snd_zero, lieExp_zero, mul_one,
      lieLog_one, sub_zero] using
        (hasFDerivAt_lieLocalBCH_representative (I := I) (G := G)).isBigO_sub
  have hb := (lieL ℝ 𝔤 𝔤).isBoundedBilinearMap
  simp only [lieL_apply] at hb
  have hd : (fun p ↦ f p - f p.swap - ⁅p.1, p.2⁆) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 := by
    simpa only [f, Prod.fst_swap, Prod.snd_swap] using
      isBigO_lieLocalBCH_representative_sub_swap_sub_bracket (I := I) (G := G)
  -- The two BCH products agree to first order.
  have hd₂ : (fun p ↦ f p - f p.swap) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 := by
    rw [Prod.mk_zero_zero] at hd ⊢
    have h₂ := hd.trans (isLittleO_norm_pow_norm_pow (by decide : 2 < 3)).isBigO
    apply h₂.congr_of_sub.mpr
    simpa only [sq] using hb.isBigO'.mono (le_top : 𝓝 (0 : 𝔤 × 𝔤) ≤ ⊤)
  have hq : q =O[𝓝 (0, 0)] fun p ↦ p := by
    rw [Prod.mk_zero_zero] at hf hd₂ ⊢
    have hd₁ := hd₂.trans (isLittleO_norm_pow_id (by decide : 1 < 2)).isBigO
    exact hf.prod_left (hd₁.congr_of_sub.mp hf).neg_left
  have ht : Tendsto q (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    rw [Prod.mk_zero_zero] at hq ⊢
    exact hq.trans_tendsto tendsto_id
  -- Alternation replaces the second input of the bracket by the quadratic difference.
  have hbr : (fun p ↦ ⁅f p, -f p.swap⁆) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 3 := by
    simpa only [lie_sub, lie_self, zero_sub, lie_neg, pow_succ' _ 2] using
      hb.isBigO_comp.trans (hf.norm_norm.mul hd₂.norm_left)
  have hr := ((isBigO_lieLocalBCH_representative_sub_bracket.comp_tendsto ht).trans
    (hq.norm_norm.pow 3)).add (hbr.const_smul_left (2⁻¹ : ℝ))
  -- The commutator is the first product times the inverse of the reversed product.
  have he : (fun p ↦ lieExp (f p)) =ᶠ[𝓝 (0, 0)] fun p ↦ lieExp p.1 * lieExp p.2 := by
    simpa only [lieLocalBCH_def, Germ.map_coe, Germ.coe_eq, Function.comp_def, f] using
      lieLocalBCH_map_lieExp (I := I) (G := G)
  refine (hr.add hd).congr' ?_ .rfl
  have hs := continuous_swap.tendsto ((0, 0) : 𝔤 × 𝔤)
  rw [Prod.swap_prod_mk] at hs
  refine (he.eventually.and (hs.eventually he.eventually)).mono fun p ⟨hp, hp'⟩ ↦ ?_
  have hmul : lieExp (f p) * lieExp (-f p.swap) = ⁅lieExp p.1, lieExp p.2⁆ := by
    rw [lieExp_neg, hp, hp']
    simp only [Prod.fst_swap, Prod.snd_swap, commutatorElement_def, mul_inv_rev, mul_assoc]
  simp only [Function.comp_apply, q, Pi.smul_apply, congrArg (lieLog (I := I)) hmul]
  abel

end TauCeti
