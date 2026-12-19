/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Measure

/-!
# Translations in lower Lebesgue integrals over groups

For a left and right invariant s-finite measure `μ` on a measurable group `G`, the change of
variables `x = b(p) y k⁻¹`, averaged over an s-finite measure on the translation parameters
`(p, k) ∈ P × K` with `K` a subgroup, moves a weight `g` from the old variable `y` to the new
variable `x` (`MeasureTheory.lintegral_mul_lintegral_translate`). The proof combines Tonelli's
theorem with left and right invariance of `μ`.

When the right translates of a set `K` by a countable family cover `G`, the integral
over `G` is at most the integral over `K` of the sum over the translates
(`MeasureTheory.lintegral_le_setLIntegral_tsum_mul`, additive form
`MeasureTheory.lintegral_le_setLIntegral_tsum_add`).

For a right-invariant measure, a kernel `k` of finite integral and a finite function `g`, the
integral of `(x, y) ↦ k (y / x) * g x` over `Ω × Ω` is at most `(∫ k) * ∫_Ω g`
(`MeasureTheory.lintegral_prod_kernel_div_mul_le`, additive form
`MeasureTheory.lintegral_prod_kernel_sub_mul_le` for `k (y - x)`). Neither `k` nor `g` is assumed
measurable.

This file also records `MeasureTheory.lintegral_inv_eq_self_of_aemeasurable` and
`MeasureTheory.lintegral_neg_eq_self_of_aemeasurable`: on a `MeasurableSingletonClass`, an
inversion- or negation-invariant measure preserves `lintegral` of almost everywhere measurable
integrands without requiring `MeasurableInv` or `MeasurableNeg`.

## References

The statement and proof are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean`
(the Fubini and translation step of `New.lintegral_iwasawa`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **Change of variables `x = b(p) y k⁻¹`, averaged over a measure on the translations.** For a
left and right invariant s-finite measure `μ` on `G`, a measurable `b : P → G`, a subgroup `K` and
an s-finite measure `π` on `P × K`,
`∫ g(y) ∫ f(b(p) y k⁻¹) dπ(p, k) dμ(y) = ∫ (∫ g(b(p)⁻¹ x k) dπ(p, k)) f(x) dμ(x)`. -/
theorem lintegral_mul_lintegral_translate {G P : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace P] {K : Subgroup G} (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] {π : Measure (P × K)} [SFinite π]
    {b : P → G} (hb : Measurable b) {g f : G → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ y, g y * ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π ∂μ =
      ∫⁻ x, (∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π) * f x ∂μ := by
  have : MeasurableInv K := ⟨measurable_subtypeVal.inv.subtype_mk⟩
  calc ∫⁻ y, g y * ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π ∂μ
    _ = ∫⁻ h, ∫⁻ y, g y * f (b h.1 * y * h.2⁻¹) ∂μ ∂π := by
      simp (disch := fun_prop) only [← lintegral_const_mul]
      exact lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ h, ∫⁻ x, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂μ ∂π := by
      congr with ⟨p, k⟩
      rw [← lintegral_mul_left_eq_self _ (b p)⁻¹, ← lintegral_mul_right_eq_self _ (k : G)]
      simp [mul_assoc]
    _ = ∫⁻ x, ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂π ∂μ :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, (∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π) * f x ∂μ :=
      lintegral_congr fun x ↦ lintegral_mul_const _ (by fun_prop)

/-- For a kernel `k` of finite integral, a finite function `g` and a right-invariant measure `μ`
with restriction `ν` to `Ω`, the integral of `(x, y) ↦ k (y / x) * g x` over `Ω × Ω` against the
product measure `ν ⊗ ν` is at most `(∫ k dμ) * ∫_Ω g dμ`. Neither function need be measurable. -/
@[to_additive lintegral_prod_kernel_sub_mul_le /-- For a kernel `k` of finite integral, a finite
function `g` and a right-invariant measure `μ` with restriction `ν` to `Ω`, the integral of
`(x, y) ↦ k (y - x) * g x` over `Ω × Ω` against the product measure `ν ⊗ ν` is at most
`(∫ k dμ) * ∫_Ω g dμ`. Neither function need be measurable. -/]
theorem lintegral_prod_kernel_div_mul_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulRightInvariant] (Ω : Set G) {k : G → ℝ≥0∞}
    (hk0 : ∫⁻ h, k h ∂μ ≠ ∞) {g : G → ℝ≥0∞} (hg : ∀ x, g x ≠ ∞) :
    ∫⁻ z, k (z.2 / z.1) * g z.1 ∂(μ.restrict Ω).prod (μ.restrict Ω) ≤
      (∫⁻ h, k h ∂μ) * ∫⁻ x in Ω, g x ∂μ :=
  calc _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, k (y / x) * g x ∂μ ∂μ := lintegral_prod_le _
    _ ≤ ∫⁻ x in Ω, (∫⁻ h, k h ∂μ) * g x ∂μ := lintegral_mono fun x ↦ by
        rw [lintegral_mul_const' _ _ (hg x)]
        gcongr ?_ * _
        exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
          (lintegral_div_right_eq_self k x)
    _ = _ := lintegral_const_mul' _ _ hk0

/-- **Integrals over a group covered by translates of a set.** If the right translates `K γᵢ` of
a set `K` by a countable family `γ` cover `G`, then for a right invariant measure `μ`
and a measurable `g`, `∫ g dμ ≤ ∫_K ∑ᵢ g(x γᵢ) dμ(x)`. -/
@[to_additive /-- **Integrals over a group covered by translates of a set.** If the translates
`K + γᵢ` of a set `K` by a countable family `γ` cover `G`, then for a right invariant
measure `μ` and a measurable `g`, `∫ g dμ ≤ ∫_K ∑ᵢ g(x + γᵢ) dμ(x)`. -/]
theorem lintegral_le_setLIntegral_tsum_mul {G ι : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Countable ι] (μ : Measure G) [μ.IsMulRightInvariant] {K : Set G}
    {γ : ι → G} (hγ : ∀ x, ∃ i, x / γ i ∈ K) {g : G → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂μ ≤ ∫⁻ x in K, ∑' i, g (x * γ i) ∂μ := by
  have hcover : ⋃ i, (· / γ i) ⁻¹' K = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hγ x)
  calc ∫⁻ x, g x ∂μ
    _ ≤ ∑' i, ∫⁻ x in (· / γ i) ⁻¹' K, g x ∂μ := by
      rw [← setLIntegral_univ, ← hcover]
      exact lintegral_iUnion_le _ _
    _ = ∑' i, ∫⁻ x in K, g (x * γ i) ∂μ := by
      -- `x ↦ x γᵢ` preserves `μ` and maps `K` onto `{x | x / γᵢ ∈ K}`
      refine tsum_congr fun i ↦ ?_
      rw [← (measurePreserving_mul_right μ (γ i)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_mulRight (γ i))]
      simp only [Set.preimage_preimage, mul_div_cancel_right, Set.preimage_id']
    _ = ∫⁻ x in K, ∑' i, g (x * γ i) ∂μ :=
      (lintegral_tsum fun i ↦ (hg.comp (measurable_mul_const (γ i))).aemeasurable).symm

/-- For an inversion-invariant measure `μ` on a `MeasurableSingletonClass`,
`∫⁻ x, f x⁻¹ ∂μ = ∫⁻ x, f x ∂μ` for any `μ`-a.e. measurable `f`, without requiring
`MeasurableInv G`. -/
@[to_additive /-- For a negation-invariant measure `μ` on a `MeasurableSingletonClass`,
`∫⁻ x, f (-x) ∂μ = ∫⁻ x, f x ∂μ` for any `μ`-a.e. measurable `f`, without requiring
`MeasurableNeg G`. -/]
theorem lintegral_inv_eq_self_of_aemeasurable {G : Type*} [Inv G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {μ : Measure G} [μ.IsInvInvariant] {f : G → ℝ≥0∞}
    (hf : AEMeasurable f μ) : ∫⁻ x, f x⁻¹ ∂μ = ∫⁻ x, f x ∂μ := by
  have h := lintegral_map' (μ := μ) (by rwa [Measure.map_inv_eq_self μ]) μ.aemeasurable_inv
  rw [Measure.map_inv_eq_self μ] at h
  exact h.symm

end MeasureTheory
