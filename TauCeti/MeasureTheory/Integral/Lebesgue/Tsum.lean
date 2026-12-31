/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Data.ENNReal.Mul

/-!
# Lebesgue integrals of countable sums

Sums over arbitrary index types are a.e. measurable and commute with the lower integral when
all coordinates are a.e. measurable and vanish outside one countable set almost everywhere.

If a countable series of almost everywhere strongly measurable functions `G i` converges
unconditionally to `g x` for almost every `x`, then the lower integral of `‖g‖ₑ` is at most the
sum of the lower integrals of the `‖G i‖ₑ`.

The sum of countably many a.e. measurable nonnegative functions is finite almost everywhere as soon
as their integrals have finite sum, or as soon as their second moments have finite sum against
weights whose reciprocals are summable.

The integral of a countable sum of constants on sets, `∑' i, (S i).indicator (fun _ ↦ c i)`, is
`∑' i, c i * μ (S i)`; the sets need not be disjoint.

## Main statements

* `Set.Countable.aemeasurable_tsum_of_ae_support`: a.e. measurability of a sum with countable
  support.
* `Set.Countable.lintegral_tsum_of_ae_support`: Tonelli's theorem for such a sum.
* `TauCeti.lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum`: the bound
  `∫⁻ ‖g‖ₑ ≤ ∑' i, ∫⁻ ‖G i‖ₑ` for an a.e. sum of a series.
* `TauCeti.ae_tsum_ne_top_of_tsum_lintegral_ne_top`: a.e. measurable functions whose integrals have
  finite sum have a pointwise sum which is finite almost everywhere.
* `TauCeti.ae_tsum_ne_top_of_tsum_mul_lintegral_sq_ne_top`: the same conclusion from a finite sum
  of second moments with weights `w i` such that `∑ᵢ (w i)⁻¹ < ∞`.
* `TauCeti.ae_tsum_ne_top_of_tsum_two_pow_mul_lintegral_sq_ne_top`: the case of the weights
  `2 ^ j`.
* `TauCeti.lintegral_tsum_indicator_const`: the integral of a countable sum of constants on sets.
* `TauCeti.setLIntegral_tsum_indicator_const`: its integral over a set.

## Provenance

The three almost everywhere finiteness statements are adapted from
`BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> at commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Copyright (c) 2026 Rémy Degenne, Apache 2.0).
The version with general weights is a generalization of the one with weights `2 ^ j` proved there.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace Set.Countable

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ι}

/-- A sum of a.e. measurable functions with common countable support almost everywhere
is a.e. measurable. -/
theorem aemeasurable_tsum_of_ae_support {f : α → ι → ENNReal} (hs : s.Countable)
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, f t i = 0) (hf : ∀ i, AEMeasurable (fun t ↦ f t i) μ) :
    AEMeasurable (fun t ↦ ∑' i, f t i) μ := by
  have := hs.to_subtype
  have hm : AEMeasurable (fun t ↦ ∑' i : s, f t i) μ :=
    AEMeasurable.tsum fun i ↦ hf i
  apply hm.congr
  filter_upwards [hsupp] with t ht
  exact tsum_subtype_eq_of_support_subset (Function.support_subset_iff'.2 ht)

/-- Tonelli's theorem for functions with a common countable support almost everywhere. -/
theorem lintegral_tsum_of_ae_support {f : α → ι → ENNReal} (hs : s.Countable)
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, f t i = 0) (hf : ∀ i, AEMeasurable (fun t ↦ f t i) μ) :
    (∫⁻ t, ∑' i, f t i ∂μ) = ∑' i, ∫⁻ t, f t i ∂μ := by
  classical
  have := hs.to_subtype
  calc
    _ = ∫⁻ t, ∑' i : s, f t i ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hsupp] with t ht
      exact (tsum_subtype_eq_of_support_subset (Function.support_subset_iff'.2 ht)).symm
    _ = ∑' i : s, ∫⁻ t, f t i ∂μ := lintegral_tsum fun i ↦ hf i
    _ = _ := tsum_subtype_eq_of_support_subset (Function.support_subset_iff'.2 fun i hi ↦
      lintegral_eq_zero_of_ae_eq_zero (hsupp.mono fun t ht ↦ ht i hi))

end Set.Countable

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

section IndicatorConst

variable {ι : Type*} [Countable ι] {S : ι → Set α}

/-- The integral of the sum of countably many constants `c i` on null measurable sets `S i`, which
need not be disjoint, is `∑' i, c i * μ (S i)`. -/
theorem lintegral_tsum_indicator_const (hS : ∀ i, NullMeasurableSet (S i) μ) (c : ι → ℝ≥0∞) :
    ∫⁻ x, ∑' i, (S i).indicator (fun _ ↦ c i) x ∂μ = ∑' i, c i * μ (S i) := by
  rw [lintegral_tsum fun i ↦ aemeasurable_const.indicator₀ (hS i)]
  exact tsum_congr fun i ↦ lintegral_indicator_const₀ (hS i) (c i)

/-- The integral over a set `A` of the sum of countably many constants `c i` on null measurable sets
`S i`, which need not be disjoint, is `∑' i, c i * μ (S i ∩ A)`. The set `A` need not be
measurable. -/
theorem setLIntegral_tsum_indicator_const (hS : ∀ i, NullMeasurableSet (S i) μ) (c : ι → ℝ≥0∞)
    (A : Set α) :
    ∫⁻ x in A, ∑' i, (S i).indicator (fun _ ↦ c i) x ∂μ = ∑' i, c i * μ (S i ∩ A) := by
  have hS' (i : ι) : NullMeasurableSet (S i) (μ.restrict A) :=
    (hS i).mono_ac Measure.absolutelyContinuous_restrict
  rw [lintegral_tsum_indicator_const hS']
  exact tsum_congr fun i ↦ by rw [Measure.restrict_apply₀ (hS' i)]

end IndicatorConst

section HasSum

variable {ι ε : Type*} [Countable ι] [TopologicalSpace ε] [ESeminormedAddCommMonoid ε]

/-- If the series `∑ i, G i x` of countably many almost everywhere strongly measurable functions
converges unconditionally (`HasSum`) to `g x` for almost every `x`, then the lower integral of
`‖g‖ₑ` is at most the sum of the lower integrals of the `‖G i‖ₑ`. Both sides may be infinite. -/
theorem lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum {G : ι → α → ε} {g : α → ε}
    (hG : ∀ i, AEStronglyMeasurable (G i) μ) (hg : ∀ᵐ x ∂μ, HasSum (fun i ↦ G i x) (g x)) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∑' i, ∫⁻ x, ‖G i x‖ₑ ∂μ := by
  calc ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖G i x‖ₑ ∂μ := lintegral_mono_ae <|
        hg.mono fun x hx ↦ hx.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
    _ = ∑' i, ∫⁻ x, ‖G i x‖ₑ ∂μ := lintegral_tsum fun i ↦ (hG i).eNorm

end HasSum

/-- If the integrals of countably many almost everywhere measurable nonnegative functions have
finite sum, then the pointwise sum of the functions is finite almost everywhere. -/
theorem ae_tsum_ne_top_of_tsum_lintegral_ne_top {ι : Type*} [Countable ι] {F : ι → α → ℝ≥0∞}
    (hF : ∀ i, AEMeasurable (F i) μ) (hsum : ∑' i, ∫⁻ a, F i a ∂μ ≠ ∞) :
    ∀ᵐ a ∂μ, ∑' i, F i a ≠ ∞ := by
  rw [← lintegral_tsum hF] at hsum
  exact (ae_lt_top' (AEMeasurable.tsum hF) hsum).mono fun _ ha ↦ ha.ne

/-- **Almost everywhere summability from weighted second moments.** If countably many almost
everywhere measurable nonnegative functions `F i` have `∑ᵢ w i * ∫⁻ (F i)² < ∞` for weights `w i`
with `∑ᵢ (w i)⁻¹ < ∞`, then the pointwise sum of the `F i` is finite almost everywhere, since
`F i ≤ (w i)⁻¹ + w i * (F i)²`. -/
theorem ae_tsum_ne_top_of_tsum_mul_lintegral_sq_ne_top {ι : Type*} [Countable ι]
    {F : ι → α → ℝ≥0∞} (hF : ∀ i, AEMeasurable (F i) μ) {w : ι → ℝ≥0∞} (hw : ∑' i, (w i)⁻¹ ≠ ∞)
    (hsum : ∑' i, w i * ∫⁻ a, F i a ^ 2 ∂μ ≠ ∞) :
    ∀ᵐ a ∂μ, ∑' i, F i a ≠ ∞ := by
  simp_rw [← lintegral_const_mul'' _ ((hF _).pow_const 2)] at hsum
  filter_upwards [ae_tsum_ne_top_of_tsum_lintegral_ne_top
    (fun i ↦ ((hF i).pow_const 2).const_mul _) hsum] with a ha
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hw, ha⟩) ?_
  rw [← tsum_add]
  exact _root_.tsum_le_tsum fun i ↦ by
    simpa [add_comm] using ENNReal.mul_le_mul_sq_add_inv_mul_sq (w i) (F i a) 1

/-- If the nonnegative functions `F j` are almost everywhere measurable and
`∑ⱼ 2 ^ j * ∫⁻ (F j)² < ∞`, then the pointwise sum of the `F j` is finite almost everywhere. -/
theorem ae_tsum_ne_top_of_tsum_two_pow_mul_lintegral_sq_ne_top {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ j, AEMeasurable (F j) μ) (hsum : ∑' j, 2 ^ j * ∫⁻ a, F j a ^ 2 ∂μ ≠ ∞) :
    ∀ᵐ a ∂μ, ∑' j, F j a ≠ ∞ :=
  ae_tsum_ne_top_of_tsum_mul_lintegral_sq_ne_top hF (by simp [ENNReal.inv_pow]) hsum

end TauCeti
