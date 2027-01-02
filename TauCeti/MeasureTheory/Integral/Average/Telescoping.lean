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

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Telescoping averages over a sequence of sets

Let `B 0, B 1, …` be sets of positive finite measure. The difference of two consecutive averages of
a function `f` is an average of differences of values of `f`,

`⨍_{B (k + 1)} f - ⨍_{B k} f = ⨍_{B (k + 1) × B k} (f x - f y)`.

If the averages over `B k` tend to `v`, summing over `k` recovers `v` from the first average and the
differences of `f`:

`v = ⨍_{B 0} f + ∫∫ K (x, y) • (f x - f y)`,

where `K = ∑ₖ (μ (B (k + 1)) μ (B k))⁻¹ 1_{B (k + 1) × B k}` depends only on the measure `μ` and the
sequence of sets, not on `f`. This is
`TauCeti.eq_setAverage_add_integral_telescopingKernel`. It assumes that `f` is integrable on each
`B k` and that the extended nonnegative function `K (x, y) ‖f x - f y‖ₑ` has a finite integral,
which justifies the exchange of the sum and the integral. Here `K` takes values in `[0, ∞]`. The
representation and the weighted bound below use its conversion to real values, which sends `∞` to
`0`.

The limit `v` is part of the hypotheses. For instance, let `μ` be an additive Haar measure on a
finite-dimensional real normed space and let `f`, with values in a Banach space, be integrable near
`x`. If `x` is a Lebesgue point of `f` and the `B k` are balls `B(cₖ, rₖ)` with `rₖ → 0⁺` and
`dist cₖ x ≤ C rₖ`, then the averages tend to the Lebesgue value of `f` at `x`
(`TauCeti.tendsto_average_ball_of_tendsto_average_norm_sub`). Bounds for `K` in weighted Lebesgue
spaces then turn into bounds for `v` by integrals of the differences of `f`. For conjugate exponents
`p` and `q` this file bounds the `L^q` seminorm of `K`, converted to real values and multiplied by a
weight that is almost everywhere bounded by a constant on each product `B (k + 1) × B k`.

## Main definitions

* `MeasureTheory.Measure.telescopingKernel μ B`: the kernel `K`, with values in `[0, ∞]`.

## Main statements

* `TauCeti.eq_setAverage_add_integral_telescopingKernel`: the representation above.
* `MeasureTheory.Measure.eLpNorm_mul_telescopingKernel_le`: the weighted bound for `K`, converted to
  real values.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ≥0∞} {B : ℕ → Set α}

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
sets `B k` be null-measurable of positive finite measure, and let the weight `w` be a.e. strongly
measurable and bounded by `W k` at almost every point of `B (k + 1) × B k`. Then the `L^q` seminorm
of `w` times the telescoping kernel, converted to real values (infinite values become zero), is at
most `∑ₖ W k (μ (B (k + 1)) μ (B k)) ^ (-1 / p)`. -/
theorem eLpNorm_mul_telescopingKernel_le [SFinite μ] [p.HolderConjugate q]
    (hB : ∀ k, NullMeasurableSet (B k) μ) (h₀ : ∀ k, μ (B k) ≠ 0) (h : ∀ k, μ (B k) ≠ ∞)
    {w : α × α → ℝ} (hw : AEStronglyMeasurable w (μ.prod μ)) {W : ℕ → ℝ≥0∞}
    (hW : ∀ k, ∀ᵐ z ∂μ.prod μ, z ∈ B (k + 1) ×ˢ B k → ‖w z‖ₑ ≤ W k) :
    eLpNorm (fun z ↦ w z * (μ.telescopingKernel B z).toReal) q (μ.prod μ) ≤
      ∑' k, W k * (μ (B (k + 1)) * μ (B k)) ^ (-(1 / p.toReal)) := by
  have hle : ∀ᵐ z ∂μ.prod μ, ‖w z * (μ.telescopingKernel B z).toReal‖ₑ ≤ ∑' k,
      (B (k + 1) ×ˢ B k).indicator (fun _ ↦ W k * (μ (B (k + 1)) * μ (B k))⁻¹) z := by
    filter_upwards [ae_all_iff.2 hW] with z hWz
    refine (eNorm_mul (w z) _).trans_le ?_
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    refine (mul_le_mul_right ENNReal.ofReal_toReal_le _).trans ?_
    rw [telescopingKernel_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hz : z ∈ B (k + 1) ×ˢ B k
    · simpa only [indicator_of_mem hz] using mul_le_mul_left (hWz k hz) _
    · simp [indicator_of_notMem hz]
  have hm : AEStronglyMeasurable (fun z ↦ w z * (μ.telescopingKernel B z).toReal) (μ.prod μ) :=
    hw.mul (aemeasurable_telescopingKernel hB).ennreal_toReal.aestronglyMeasurable
  refine (eLpNorm_mono_eNorm_ae hm (hle.mono fun z hz ↦ hz.trans_eq (eNorm_eq_self _).symm)).trans
    ((eLpNorm_tsum_indicator_const_le (fun k ↦ (hB (k + 1)).prod (hB k)) _
      (ENNReal.HolderConjugate.one_le q p)).trans_eq (tsum_congr fun k ↦ ?_))
  rw [Measure.prod_prod, mul_assoc, ENNReal.inv_mul_rpow_one_div_toReal p q
    (mul_ne_zero (h₀ _) (h₀ _)) (ENNReal.mul_ne_top (h _) (h _))]

end MeasureTheory.Measure

namespace TauCeti

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} [SFinite μ] {B : ℕ → Set α} {f : α → F} {v : F}

/-- **Telescoping of averages.** Let the sets `B k` be null-measurable of positive finite measure,
and let `f` be integrable on each of them, with averages tending to `v`. Let `K` be the telescoping
kernel of `B`, with values in `[0, ∞]`, and suppose that the extended nonnegative function
`K (x, y) * ‖f x - f y‖ₑ` has a finite integral. Then `v` is the average of `f` over `B 0` plus the
integral of the differences `f x - f y` against `K`, converted to real values. The finiteness is
required before this conversion, which replaces infinite values of `K` by zero. -/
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
  -- Each term integrates to a difference of consecutive averages.
  have hint (k : ℕ) : ∫ z, g k z ∂μ.prod μ = ⨍ x in B (k + 1), f x ∂μ - ⨍ x in B k, f x ∂μ := by
    rw [← setAverage_prod_fst_sub_snd (h₀ _) (h _) (h₀ _) (h _) (hf _) (hf _), setAverage_eq,
      integral_indicator₀ (hTm k), integral_smul, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_inv]
  have hsum := (hasSum_integral_of_lintegral_tsum_enorm_ne_top hgm hfin).tendsto_sum_nat
  simp only [hint, Finset.sum_range_sub fun k ↦ ⨍ x in B k, f x ∂μ] at hsum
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
  rw [integral_congr_ae hae, tendsto_nhds_unique hsum (hv.sub_const _), add_sub_cancel]

end TauCeti
