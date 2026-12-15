/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Averaged translations of lower Lebesgue integrals

For a left and right invariant s-finite measure `μ` on a measurable group `G`, the change of
variables `x = b(p) y k⁻¹`, averaged over an s-finite measure on the translation parameters
`(p, k) ∈ P × K` with `K` a subgroup, moves a weight `g` from the old variable `y` to the new
variable `x` (`MeasureTheory.lintegral_mul_lintegral_translate`). The proof combines Tonelli's
theorem with left and right invariance of `μ`.

When the right translates of a set `K` by a countable family cover `G`, the integral
over `G` is at most the integral over `K` of the sum over the translates
(`MeasureTheory.lintegral_le_setLIntegral_tsum_mul`, additive form
`MeasureTheory.lintegral_le_setLIntegral_tsum_add`).

For a measurable scalar multiplication that preserves a measure,
`MeasurableSet.measurable_visits` and `MeasurableSet.lintegral_visits` give the
measurability and integral of the volume of visits to a set.

## References

The statement and proof are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean`
(the Fubini and translation step of `New.lintegral_iwasawa`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

section Visits

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X]
  [MeasurableSMul₂ H X] {m : Measure H} [SFinite m] {B : Set H} {A : Set X}

/-- The volume of parameters in `B` that send a point into `A` depends measurably on the point. -/
theorem _root_.MeasurableSet.measurable_visits (hb : MeasurableSet B) (ha : MeasurableSet A) :
    Measurable (fun x : X ↦ m (B ∩ (· • x) ⁻¹' A)) :=
  measurable_measure_prodMk_right ((hb.preimage measurable_fst).inter
    (ha.preimage (measurable_fst.smul measurable_snd)))

/-- The integral of the volume of visits to `A` is the product of the two measures.
The scalar multiplication need only be measurable and preserve the measure. -/
theorem _root_.MeasurableSet.lintegral_visits {μ : Measure X} [SFinite μ]
    [SMulInvariantMeasure H X μ] (hb : MeasurableSet B) (ha : MeasurableSet A) :
    ∫⁻ x, m (B ∩ (· • x) ⁻¹' A) ∂μ = m B * μ A := by
  have hs := (MeasurePreserving.id m).skew_product (g := fun u x ↦ u • x)
    measurable_smul (.of_forall fun u ↦ (measurePreserving_smul u μ).map_eq)
  rw [← Measure.prod_prod, ← hs.measure_preimage (hb.prod ha).nullMeasurableSet,
    Measure.prod_apply_symm (hs.measurable (hb.prod ha))]
  apply lintegral_congr
  intro x
  apply congrArg (fun S ↦ m S)
  ext u
  simp

end Visits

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

end MeasureTheory
