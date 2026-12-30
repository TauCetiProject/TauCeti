/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Telescoping averages over a sequence of sets

Let `B 0, B 1, …` be sets of positive finite measure. The difference of two consecutive averages of
a function `f` is an average of differences of values of `f`,

`⨍_{B (k + 1)} f - ⨍_{B k} f = ⨍_{B (k + 1) × B k} (f x - f y)`.

If the averages over `B k` tend to `v`, summing over `k` recovers `v` from the first average and the
differences of `f`:

`v = ⨍_{B 0} f + ∫∫ K (x, y) • (f x - f y)`,

where `K = ∑ₖ (μ (B (k + 1)) μ (B k))⁻¹ 1_{B (k + 1) × B k}` depends only on the sets. This is
`TauCeti.eq_setAverage_add_integral_telescopingKernel`. It assumes that `f` is integrable on each
`B k` and that `K (x, y) ‖f x - f y‖` has a finite integral, which justifies the exchange of the sum
and the integral.

When the sets shrink to a point, `v` is the value of `f` there, and bounds for `K` in weighted
Lebesgue spaces turn into pointwise bounds for `f` by integrals of its differences. For conjugate
exponents `p` and `q` this file computes the `L^q` seminorm of the kernel of the first average and
bounds that of `K`, multiplied by a weight that is bounded by a constant on each product
`B (k + 1) × B k`.

## Main definitions

* `MeasureTheory.Measure.telescopingKernel μ B`: the kernel `K`, with values in `[0, ∞]`.

## Main statements

* `TauCeti.setAverage_prod_fst_sub_snd`: the average of `f x - g y` over a product set is the
  difference of the averages.
* `TauCeti.eq_setAverage_add_integral_telescopingKernel`: the representation above.
* `MeasureTheory.eLpNorm_measureReal_inv_smul_indicator_one_eq_rpow`: the `L^q` seminorm of the
  normalised indicator of `W` is `μ W ^ (-1 / p)`.
* `MeasureTheory.Measure.eLpNorm_mul_telescopingKernel_le`: the weighted bound for `K`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ≥0∞}

private theorem inv_mul_rpow_one_div [p.HolderConjugate q] {M : ℝ≥0∞} (h₀ : M ≠ 0) (h : M ≠ ∞) :
    M⁻¹ * M ^ (1 / q.toReal) = M ^ (-(1 / p.toReal)) := by
  have hpq := ENNReal.toReal_inv_add_inv_eq_inv one_ne_zero
    ((ENNReal.HolderConjugate.inv_add_inv_eq_one p q).trans inv_one.symm)
  rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ h₀ h]
  congr 1
  simp only [ENNReal.toReal_one, inv_one] at hpq
  simp only [one_div]
  linarith

/-- For conjugate exponents `p` and `q`, the `L^q` seminorm of the normalised indicator of a set `W`
of positive finite measure is `μ W ^ (-1 / p)`. -/
theorem eLpNorm_measureReal_inv_smul_indicator_one_eq_rpow [p.HolderConjugate q] {W : Set α}
    (hW : NullMeasurableSet W μ) (h₀ : μ W ≠ 0) (h : μ W ≠ ∞) :
    eLpNorm ((μ.real W)⁻¹ • W.indicator (1 : α → ℝ)) q μ = μ W ^ (-(1 / p.toReal)) := by
  rw [eLpNorm_measureReal_inv_smul_indicator_one hW h₀ (ENNReal.HolderConjugate.ne_zero q p),
    inv_mul_rpow_one_div (p := p) h₀ h]

namespace Measure

variable {B : ℕ → Set α}

/-- The telescoping kernel `∑ₖ (μ (B (k + 1)) μ (B k))⁻¹ 1_{B (k + 1) × B k}` of a sequence of sets
`B`. Integrating the differences `f x - f y` against it adds up the differences of the averages of
`f` over consecutive sets. -/
def telescopingKernel (μ : Measure α) (B : ℕ → Set α) (z : α × α) : ℝ≥0∞ :=
  ∑' k, (B (k + 1) ×ˢ B k).indicator (fun _ ↦ (μ (B (k + 1)) * μ (B k))⁻¹) z

/-- The defining series of the telescoping kernel. -/
theorem telescopingKernel_def (μ : Measure α) (B : ℕ → Set α) (z : α × α) :
    μ.telescopingKernel B z =
      ∑' k, (B (k + 1) ×ˢ B k).indicator (fun _ ↦ (μ (B (k + 1)) * μ (B k))⁻¹) z :=
  (rfl)

/-- The telescoping kernel of a sequence of measurable sets is measurable. -/
@[fun_prop]
theorem measurable_telescopingKernel (hB : ∀ k, MeasurableSet (B k)) :
    Measurable (μ.telescopingKernel B) :=
  Measurable.tsum fun k ↦ measurable_const.indicator ((hB (k + 1)).prod (hB k))

/-- The telescoping kernel of a sequence of null-measurable sets is almost everywhere measurable for
the product measure. -/
theorem aemeasurable_telescopingKernel (hB : ∀ k, NullMeasurableSet (B k) μ) :
    AEMeasurable (μ.telescopingKernel B) (μ.prod μ) :=
  AEMeasurable.tsum fun k ↦ aemeasurable_const.indicator₀ ((hB (k + 1)).prod (hB k))

/-- The telescoping kernel is finite at every point that lies in only finitely many of the products
`B (k + 1) × B k`, provided the sets have positive measure. -/
theorem telescopingKernel_ne_top (h₀ : ∀ k, μ (B k) ≠ 0) {z : α × α}
    (hz : {k | z ∈ B (k + 1) ×ˢ B k}.Finite) : μ.telescopingKernel B z ≠ ∞ := by
  rw [telescopingKernel_def, tsum_eq_sum (s := hz.toFinset) fun k hk ↦
    indicator_of_notMem (by simpa using hk) _]
  refine ENNReal.sum_ne_top.2 fun k _ ↦ ?_
  by_cases hk : z ∈ B (k + 1) ×ˢ B k
  · simpa [indicator_of_mem hk] using ⟨h₀ (k + 1), h₀ k⟩
  · simp [indicator_of_notMem hk]

/-- **Weighted bound for the telescoping kernel.** Let `p` and `q` be conjugate exponents, let the
sets `B k` have positive finite measure, and let the weight `w` be bounded by `W k` on
`B (k + 1) × B k`. Then the `L^q` seminorm of `w` times the telescoping kernel is at most
`∑ₖ W k (μ (B (k + 1)) μ (B k)) ^ (-1 / p)`. -/
theorem eLpNorm_mul_telescopingKernel_le [SFinite μ] [p.HolderConjugate q]
    (hB : ∀ k, NullMeasurableSet (B k) μ) (h₀ : ∀ k, μ (B k) ≠ 0) (h : ∀ k, μ (B k) ≠ ∞)
    {w : α × α → ℝ} (hw : AEStronglyMeasurable w (μ.prod μ)) {W : ℕ → ℝ≥0∞}
    (hW : ∀ k, ∀ z ∈ B (k + 1) ×ˢ B k, ‖w z‖ₑ ≤ W k) :
    eLpNorm (fun z ↦ w z * (μ.telescopingKernel B z).toReal) q (μ.prod μ) ≤
      ∑' k, W k * (μ (B (k + 1)) * μ (B k)) ^ (-(1 / p.toReal)) := by
  have hle (z : α × α) : ‖w z * (μ.telescopingKernel B z).toReal‖ₑ ≤ ∑' k,
      (B (k + 1) ×ˢ B k).indicator (fun _ ↦ W k * (μ (B (k + 1)) * μ (B k))⁻¹) z := by
    refine (eNorm_mul (w z) _).trans_le ?_
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    refine (mul_le_mul_right ENNReal.ofReal_toReal_le _).trans ?_
    rw [telescopingKernel_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hz : z ∈ B (k + 1) ×ˢ B k
    · simpa only [indicator_of_mem hz] using mul_le_mul_left (hW k z hz) _
    · simp [indicator_of_notMem hz]
  have hm : AEStronglyMeasurable (fun z ↦ w z * (μ.telescopingKernel B z).toReal) (μ.prod μ) :=
    hw.mul (aemeasurable_telescopingKernel hB).ennreal_toReal.aestronglyMeasurable
  refine (eLpNorm_mono_eNorm hm fun z ↦ (hle z).trans_eq (eNorm_eq_self _).symm).trans
    ((eLpNorm_tsum_indicator_const_le (fun k ↦ (hB (k + 1)).prod (hB k)) _
      (ENNReal.HolderConjugate.one_le q p)).trans_eq (tsum_congr fun k ↦ ?_))
  rw [Measure.prod_prod, mul_assoc, inv_mul_rpow_one_div (p := p)
    (mul_ne_zero (h₀ _) (h₀ _)) (ENNReal.mul_ne_top (h _) (h _))]

end Measure

end MeasureTheory

namespace TauCeti

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The average of `f x - g y` over a product of two sets of positive finite measure is the
difference of the averages of `f` and `g`. -/
theorem setAverage_prod_fst_sub_snd {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) (ht₀ : ν t ≠ 0) (ht : ν t ≠ ∞)
    {f : α → F} {g : β → F} (hf : IntegrableOn f s μ) (hg : IntegrableOn g t ν) :
    ⨍ z in s ×ˢ t, (f z.1 - g z.2) ∂μ.prod ν = ⨍ x in s, f x ∂μ - ⨍ y in t, g y ∂ν := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have : IsFiniteMeasure (ν.restrict t) := isFiniteMeasure_restrict.2 ht
  have hs' : μ.real s ≠ 0 := (ENNReal.toReal_pos hs₀ hs).ne'
  have ht' : ν.real t ≠ 0 := (ENNReal.toReal_pos ht₀ ht).ne'
  rw [setAverage_eq, setAverage_eq, setAverage_eq, ← Measure.prod_restrict, measureReal_prod_prod,
    integral_sub (hf.integrable.comp_fst _) (hg.integrable.comp_snd _), integral_fun_fst,
    integral_fun_snd, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, smul_sub,
    smul_smul, smul_smul]
  congr 2 <;> field_simp

variable {μ : Measure α} [SFinite μ] {B : ℕ → Set α} {f : α → F} {v : F}

/-- **Telescoping of averages.** Let the sets `B k` have positive finite measure and let `f` be
integrable on each of them, with averages tending to `v`. Then `v` is the average of `f` over `B 0`
plus the integral of the differences `f x - f y` against the telescoping kernel of `B`, provided
that integral converges absolutely. -/
theorem eq_setAverage_add_integral_telescopingKernel (hB : ∀ k, NullMeasurableSet (B k) μ)
    (h₀ : ∀ k, μ (B k) ≠ 0) (h : ∀ k, μ (B k) ≠ ∞) (hf : ∀ k, IntegrableOn f (B k) μ)
    (hfin : ∫⁻ z, μ.telescopingKernel B z * ‖f z.1 - f z.2‖ₑ ∂μ.prod μ ≠ ∞)
    (hv : Tendsto (fun k ↦ ⨍ x in B k, f x ∂μ) atTop (𝓝 v)) :
    v = ⨍ x in B 0, f x ∂μ +
      ∫ z, (μ.telescopingKernel B z).toReal • (f z.1 - f z.2) ∂μ.prod μ := by
  set T : ℕ → Set (α × α) := fun k ↦ B (k + 1) ×ˢ B k with hT
  set c : ℕ → ℝ≥0∞ := fun k ↦ (μ (B (k + 1)) * μ (B k))⁻¹
  have hc_top (k : ℕ) : c k ≠ ∞ := ENNReal.inv_ne_top.2 (mul_ne_zero (h₀ _) (h₀ _))
  have hTm (k : ℕ) : NullMeasurableSet (T k) (μ.prod μ) := (hB (k + 1)).prod (hB k)
  set g : ℕ → α × α → F := fun k ↦ (T k).indicator fun z ↦ (c k).toReal • (f z.1 - f z.2) with hg
  have hfT (k : ℕ) : IntegrableOn (fun z : α × α ↦ f z.1 - f z.2) (T k) (μ.prod μ) := by
    have : IsFiniteMeasure (μ.restrict (B (k + 1))) := isFiniteMeasure_restrict.2 (h _)
    have : IsFiniteMeasure (μ.restrict (B k)) := isFiniteMeasure_restrict.2 (h _)
    rw [IntegrableOn, hT, ← Measure.prod_restrict]
    exact ((hf (k + 1)).integrable.comp_fst _).sub ((hf k).integrable.comp_snd _)
  have hgm (k : ℕ) : AEStronglyMeasurable (g k) (μ.prod μ) :=
    (aestronglyMeasurable_indicator_iff₀ (hTm k)).2 ((hfT k).aestronglyMeasurable.const_smul _)
  have hgs (k : ℕ) (z : α × α) :
      g k z = ((T k).indicator (fun _ ↦ c k) z).toReal • (f z.1 - f z.2) := by
    by_cases hz : z ∈ T k <;> simp [hg, hz]
  have hterm (k : ℕ) (z : α × α) : (T k).indicator (fun _ ↦ c k) z ≠ ∞ := by
    by_cases hz : z ∈ T k <;> simp [hz, hc_top k]
  -- The series of the extended norms of the terms is the integrand of the hypothesis.
  have hK (z : α × α) : μ.telescopingKernel B z * ‖f z.1 - f z.2‖ₑ = ∑' k, ‖g k z‖ₑ := by
    simp only [Measure.telescopingKernel_def, ← ENNReal.tsum_mul_right, hgs, eNorm_smul,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hterm _ z)]
    rfl
  simp only [hK] at hfin
  have hsum : ∑' k, ∫⁻ z, ‖g k z‖ₑ ∂μ.prod μ ≠ ∞ := by
    rwa [← lintegral_tsum fun k ↦ (hgm k).eNorm]
  -- Each term integrates to a difference of consecutive averages.
  have hint (k : ℕ) : ∫ z, g k z ∂μ.prod μ = ⨍ x in B (k + 1), f x ∂μ - ⨍ x in B k, f x ∂μ := by
    rw [← setAverage_prod_fst_sub_snd (h₀ _) (h _) (h₀ _) (h _) (hf _) (hf _), setAverage_eq,
      integral_indicator₀ (hTm k), integral_smul, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_inv]
  have hadd : HasSum (fun k ↦ ∫ z, g k z ∂μ.prod μ) (v - ⨍ x in B 0, f x ∂μ) := by
    refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).2 ?_
    · exact tsum_eNorm_ne_top_iff_summable_norm.1
        (ne_top_of_le_ne_top hsum (tsum_le_tsum fun k ↦ eNorm_integral_le_lintegral_eNorm _))
    · simpa only [hint, Finset.sum_range_sub (fun k ↦ ⨍ x in B k, f x ∂μ)] using
        hv.sub_const _
  -- Almost everywhere the pointwise sum of the terms is the integrand.
  have hae : (fun z ↦ (μ.telescopingKernel B z).toReal • (f z.1 - f z.2)) =ᵐ[μ.prod μ]
      fun z ↦ ∑' k, g k z := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hgm k).eNorm) hfin] with z hz
    rcases eq_or_ne (f z.1 - f z.2) 0 with h0 | h0
    · simp [hgs, h0]
    have hKz : ∑' k, (T k).indicator (fun _ ↦ c k) z ≠ ∞ := by
      rw [← hK] at hz
      exact (ENNReal.lt_top_of_mul_ne_top_left hz.ne (by simpa using h0)).ne
    simp only [hgs]
    rw [(ENNReal.summable_toReal hKz).tsum_smul_const, ← ENNReal.tsum_toReal_eq fun k ↦ hterm k z,
      Measure.telescopingKernel_def]
  rw [integral_congr_ae hae, integral_tsum hgm hsum, hadd.tsum_eq, add_sub_cancel]

end TauCeti
