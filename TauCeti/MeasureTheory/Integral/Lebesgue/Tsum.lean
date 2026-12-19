/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lebesgue integrals of sums with countable support

Sums over arbitrary index types are a.e. measurable and commute with the lower integral when
all coordinates are a.e. measurable and vanish outside one countable set almost everywhere.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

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
  exact tsum_subtype_eq_of_support_subset (s := s) (f := f t) fun i hi ↦ by
    by_contra hn
    exact hi (ht i hn)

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
      exact (tsum_subtype_eq_of_support_subset fun i hi ↦ by
        by_contra hn
        exact hi (ht i hn)).symm
    _ = ∑' i : s, ∫⁻ t, f t i ∂μ := lintegral_tsum fun i ↦ hf i
    _ = _ := tsum_subtype_eq_of_support_subset (s := s) (f := fun i ↦ ∫⁻ t, f t i ∂μ) fun i hi ↦ by
      by_contra hn
      apply hi
      simpa using lintegral_congr_ae (hsupp.mono fun t ht ↦ ht i hn)

end TauCeti
