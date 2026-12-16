/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume of a cone

Let `E` be a finite-dimensional real normed space of dimension `m` with an additive Haar measure
`μ`, and give `ℝ × E` the product of Lebesgue measure and `μ`. The cone with apex `p` over a
measurable set `S` lying in the affine hyperplane `{a} × E` is the union of the segments from `p`
to the points of `{a} × S`, Mathlib's `convexJoin ℝ {p} ({a} ×ˢ S)`. Its volume is the height
`|a - p.1|` of the apex over the hyperplane times the volume of the base, divided by `m + 1`:

`vol (convexJoin ℝ {p} ({a} ×ˢ S)) = |a - p.1| μ(S) / (m + 1)`

(`MeasureTheory.Measure.volume_prod_convexJoin_singleton_singleton_prod`). The base may have
infinite measure, in which case both sides are infinite unless the apex lies on the hyperplane.

The slice of the cone over a coordinate `x` strictly between `p.1` and `a` is the image of `S`
under the homothety with centre `p.2` and ratio `τ = (x - p.1) / (a - p.1)`, of measure
`|τ|ᵐ μ(S)`, and integrating `|x - p.1|ᵐ / |a - p.1|ᵐ` over the interval between `p.1` and `a`
gives the factor `|a - p.1| / (m + 1)`. The slices over `p.1` and `a` themselves, the apex and
the base, lie over a null set of coordinates.

This is the volume formula for the pyramids into which a polytope decomposes, one over each facet
with a common apex inside.

## Main results

* `MeasureTheory.Measure.volume_prod_convexJoin_singleton_singleton_prod`: the volume of the cone
  with apex `p` over a measurable set `S` in the hyperplane `{a} × E` is `|a - p.1| μ(S) / (m + 1)`.
-/

public section

noncomputable section

open Module Set
open scoped ENNReal Interval

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- On the interval between `p₁` and `a ≠ p₁`, the parameter `(x - p₁) / (a - p₁)` of the
segment from `p₁` to `a` lies in `[0, 1]`. -/
private theorem div_mem_Icc_of_mem_uIoc {p₁ a x : ℝ} (ha : a ≠ p₁) (hx : x ∈ Ι p₁ a) :
    (x - p₁) / (a - p₁) ∈ Icc (0 : ℝ) 1 := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · rw [uIoc_of_ge ha.le] at hx
    rw [← neg_div_neg_eq]
    exact ⟨div_nonneg (by linarith [hx.2]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.1])⟩
  · rw [uIoc_of_le ha.le] at hx
    exact ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩

/-- The integral `∫⁻ x in Ι p₁ a, |x - p₁|ᵐ / |a - p₁|ᵐ = |a - p₁| / (m + 1)` of the scale
factor of the slices of a cone: the integrand is continuous and nonnegative, so the lower
integral is the Bochner integral, computed by `integral_pow_abs_sub_uIoc`. -/
private theorem lintegral_uIoc_abs_sub_pow_div (p₁ a : ℝ) (ha : a ≠ p₁) (m : ℕ) :
    ∫⁻ x in Ι p₁ a, ENNReal.ofReal (|x - p₁| ^ m / |a - p₁| ^ m) =
      ENNReal.ofReal (|a - p₁| / (m + 1)) := by
  have : |a - p₁| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 ha)
  rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun x : ℝ ↦
      |x - p₁| ^ m / |a - p₁| ^ m).integrableOn_uIoc) (ae_of_all _ fun x ↦ by positivity),
    integral_div, integral_pow_abs_sub_uIoc]
  congr 1
  field_simp
  ring

/-- The part of the cone with apex `p` over `{a} × S` lying off the hyperplanes through the apex
and the base: the points `z` over the interval between `p.1` and `a` such that `z.2` is the image
under the homothety with centre `p.2` and ratio `τ z.1 = (z.1 - p.1) / (a - p.1)` of a point of `S`.
-/
private def coneCore (p : ℝ × E) (a : ℝ) (S : Set E) : Set (ℝ × E) :=
  {z | z.1 ∈ Ι p.1 a ∧ (z.1 - p.1) / (a - p.1) ≠ 0 ∧
    p.2 + ((z.1 - p.1) / (a - p.1))⁻¹ • (z.2 - p.2) ∈ S}

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_coneCore (p : ℝ × E) (a : ℝ) {S : Set E} (hS : MeasurableSet S) :
    MeasurableSet (coneCore p a S) :=
  (measurable_fst measurableSet_uIoc).inter <|
    ((by fun_prop : Measurable fun z : ℝ × E ↦ (z.1 - p.1) / (a - p.1))
      (measurableSet_singleton 0).compl).inter <|
      (by fun_prop : Measurable fun z : ℝ × E ↦
        p.2 + ((z.1 - p.1) / (a - p.1))⁻¹ • (z.2 - p.2)) hS

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cone contains `coneCore` and lies in its union with the hyperplanes through the apex and
the base. -/
private theorem coneCore_subset_convexJoin_subset {p : ℝ × E} {a : ℝ} (ha : a ≠ p.1)
    (S : Set E) : coneCore p a S ⊆ convexJoin ℝ {p} ({a} ×ˢ S) ∧
      convexJoin ℝ {p} ({a} ×ˢ S) ⊆ coneCore p a S ∪ ({p.1, a} ×ˢ univ) := by
  have hh : a - p.1 ≠ 0 := sub_ne_zero.2 ha
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro z ⟨hz, hτz, hzS⟩
    refine mem_convexJoin.2 ⟨p, rfl, (a, _), ⟨rfl, hzS⟩, ?_⟩
    rw [segment_eq_image']
    refine ⟨_, div_mem_Icc_of_mem_uIoc ha hz, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, add_sub_cancel_left, smul_smul,
        mul_inv_cancel₀ hτz, one_smul, add_sub_cancel]
  obtain ⟨q, hq, w, ⟨hw₁, hw₂⟩, hzw⟩ := mem_convexJoin.1 hz
  rw [mem_singleton_iff] at hq hw₁
  rw [hq, segment_eq_image'] at hzw
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hzw
  have hz₁ : (p + θ • (w - p)).1 = p.1 + θ * (a - p.1) := by simp [hw₁]
  rcases hθ0.eq_or_lt with rfl | hθ0
  · exact .inr ⟨by simp, mem_univ _⟩
  rcases hθ1.eq_or_lt with rfl | hθ1
  · exact .inr ⟨by simp [hw₁], mem_univ _⟩
  -- Strictly inside the segment, the parameter `θ` is the ratio of the homothety.
  have hτθ : ((p + θ • (w - p)).1 - p.1) / (a - p.1) = θ := by
    rw [hz₁, add_sub_cancel_left]
    field_simp
  refine .inl ⟨?_, by rw [hτθ]; exact hθ0.ne', ?_⟩
  · rw [hz₁, mem_uIoc]
    rcases lt_or_gt_of_ne hh with hh' | hh'
    · exact .inr ⟨by nlinarith, by nlinarith⟩
    · exact .inl ⟨by nlinarith, by nlinarith⟩
  · simpa only [hτθ, Prod.snd_add, Prod.smul_snd, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hθ0.ne', one_smul, Prod.snd_sub, add_sub_cancel] using hw₂

/-- The slice of `coneCore` over `x ≠ p.1` is the image of `S` under the homothety of ratio
`(x - p.1) / (a - p.1)` inside the interval between `p.1` and `a`, and empty outside it. -/
private theorem ae_measure_preimage_mk_coneCore {p : ℝ × E} {a : ℝ} (ha : a ≠ p.1) (S : Set E) :
    ∀ᵐ x ∂(volume : Measure ℝ), μ (Prod.mk x ⁻¹' coneCore p a S) =
      (Ι p.1 a).indicator (fun x ↦ ENNReal.ofReal (|x - p.1| ^ finrank ℝ E /
        |a - p.1| ^ finrank ℝ E) * μ S) x := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton p.1)] with x hx
  have hτx : (x - p.1) / (a - p.1) ≠ 0 := div_ne_zero (sub_ne_zero.2 hx) (sub_ne_zero.2 ha)
  by_cases hxI : x ∈ Ι p.1 a
  · have hD : Prod.mk x ⁻¹' coneCore p a S =
        AffineMap.homothety p.2 ((x - p.1) / (a - p.1)) '' S := by
      ext y
      simp only [coneCore, mem_preimage, mem_ofPred_eq, hxI, hτx, ne_eq, not_false_eq_true,
        true_and, mem_image, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      refine ⟨fun h ↦ ⟨_, h, ?_⟩, ?_⟩
      · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hτx, one_smul, sub_add_cancel]
      · rintro ⟨q, hq, rfl⟩
        rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hτx, one_smul, add_sub_cancel]
    rw [indicator_of_mem hxI, hD, addHaar_image_homothety, abs_pow, abs_div]
    simp [div_pow]
  · rw [indicator_of_notMem hxI]
    convert measure_empty (μ := μ)
    exact eq_empty_of_forall_notMem fun y hy ↦ hxI hy.1

/-- **The volume of a cone.** In `ℝ × E`, with Lebesgue measure on `ℝ` and an additive Haar
measure `μ` on a space `E` of dimension `m`, the cone with apex `p` over a measurable set `S` in
the affine hyperplane `{a} × E` has volume `|a - p.1| μ(S) / (m + 1)`: the height of the apex over
the hyperplane times the volume of the base, divided by `m + 1`. -/
theorem volume_prod_convexJoin_singleton_singleton_prod (p : ℝ × E) (a : ℝ) {S : Set E}
    (hS : MeasurableSet S) :
    (volume.prod μ) (convexJoin ℝ {p} ({a} ×ˢ S)) =
      ENNReal.ofReal (|a - p.1| / (finrank ℝ E + 1)) * μ S := by
  rcases eq_or_ne a p.1 with ha | ha
  · -- If the apex lies on the hyperplane, so does the cone, a null set.
    subst ha
    have hsub : convexJoin ℝ {p} ({p.1} ×ˢ S) ⊆ {p.1} ×ˢ univ := convexJoin_subset (by simp)
      (Set.prod_mono subset_rfl (subset_univ _)) ((convex_singleton _).prod convex_univ)
    rw [sub_self, abs_zero, zero_div, ENNReal.ofReal_zero, zero_mul]
    exact measure_mono_null hsub (by rw [Measure.prod_prod, measure_singleton, zero_mul])
  -- Up to the null set over `{p.1, a}`, the cone is `coneCore`, whose slices are homothetic
  -- images of `S`.
  obtain ⟨hDC, hCD⟩ := coneCore_subset_convexJoin_subset ha S
  have hnull : (volume.prod μ) ({p.1, a} ×ˢ (univ : Set E)) = 0 := by
    rw [Measure.prod_prod, (toFinite _).measure_zero, zero_mul]
  have hCD' : (volume.prod μ) (convexJoin ℝ {p} ({a} ×ˢ S)) = (volume.prod μ) (coneCore p a S) :=
    le_antisymm ((measure_mono hCD).trans <| (measure_union_le _ _).trans <| by
      rw [hnull, add_zero]) (measure_mono hDC)
  -- Integrate the measures of the slices over the interval between `p.1` and `a`.
  rw [hCD', Measure.prod_apply (measurableSet_coneCore p a hS),
    lintegral_congr_ae (ae_measure_preimage_mk_coneCore μ ha S),
    lintegral_indicator measurableSet_uIoc, lintegral_mul_const _ (by fun_prop),
    lintegral_uIoc_abs_sub_pow_div _ _ ha]

end MeasureTheory.Measure
