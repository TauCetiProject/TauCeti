/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lebesgue integrals of countable sums

Sums over arbitrary index types are a.e. measurable and commute with the lower integral when
all coordinates are a.e. measurable and vanish outside one countable set almost everywhere.

If a countable series of almost everywhere strongly measurable functions `G i` converges
unconditionally to `g x` for almost every `x`, then the lower integral of `‖g‖ₑ` is at most the
sum of the lower integrals of the `‖G i‖ₑ`.

If moreover the integrals of the norms are summable, the partial sums of the series converge
to its a.e. sum in `L¹`.

## Main statements

* `Set.Countable.aemeasurable_tsum_of_ae_support`: a.e. measurability of a sum with countable
  support.
* `Set.Countable.lintegral_tsum_of_ae_support`: Tonelli's theorem for such a sum.
* `TauCeti.lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum`: the bound
  `∫⁻ ‖g‖ₑ ≤ ∑' i, ∫⁻ ‖G i‖ₑ` for an a.e. sum of a series.
* `TauCeti.tendsto_lintegral_eNorm_sum_range_sub`: if the integrals of the norms are
  summable, the partial sums converge to the a.e. sum in `L¹`.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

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

variable {α ι ε : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι] [TopologicalSpace ε]
  [ESeminormedAddCommMonoid ε]

/-- If the series `∑ i, G i x` of countably many almost everywhere strongly measurable functions
converges unconditionally (`HasSum`) to `g x` for almost every `x`, then the lower integral of
`‖g‖ₑ` is at most the sum of the lower integrals of the `‖G i‖ₑ`. Both sides may be infinite. -/
theorem lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum {G : ι → α → ε} {g : α → ε}
    (hG : ∀ i, AEStronglyMeasurable (G i) μ) (hg : ∀ᵐ x ∂μ, HasSum (fun i ↦ G i x) (g x)) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∑' i, ∫⁻ x, ‖G i x‖ₑ ∂μ := by
  calc ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖G i x‖ₑ ∂μ := lintegral_mono_ae <|
        hg.mono fun x hx ↦ hx.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
    _ = ∑' i, ∫⁻ x, ‖G i x‖ₑ ∂μ := lintegral_tsum fun i ↦ (hG i).eNorm

/-- If a series of almost everywhere strongly measurable functions `u n` converges unconditionally
(`HasSum`) to `g x` for almost every `x` and the lower integrals of the norms are summable, then
its partial sums converge to `g` in `L¹`. -/
theorem tendsto_lintegral_eNorm_sum_range_sub {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → α → E} {g : α → E}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ u n x) (g x))
    (hfin : ∑' n, ∫⁻ x, ‖u n x‖ₑ ∂μ ≠ ∞) :
    Tendsto (fun N ↦ ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  have htail : Tendsto (fun N ↦ ∑' n, ∫⁻ x, ‖u (n + N) x‖ₑ ∂μ) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add _ hfin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    fun N ↦ ?_
  have hae : ∀ᵐ x ∂μ, HasSum (fun n ↦ u (n + N) x) (g x - ∑ n ∈ Finset.range N, u n x) := by
    filter_upwards [hsum] with x hx
    refine (hasSum_nat_add_iff (f := fun n ↦ u n x)
      (g := g x - ∑ n ∈ Finset.range N, u n x) N).2 ?_
    rwa [sub_add_cancel]
  calc ∫⁻ x, ‖(∑ n ∈ Finset.range N, u n x) - g x‖ₑ ∂μ
      = ∫⁻ x, ‖g x - ∑ n ∈ Finset.range N, u n x‖ₑ ∂μ := by
        simp_rw [eNorm_sub_rev]
    _ ≤ ∑' n, ∫⁻ x, ‖u (n + N) x‖ₑ ∂μ :=
        lintegral_eNorm_le_tsum_lintegral_eNorm_of_ae_hasSum (fun n ↦ hu (n + N)) hae

end TauCeti
