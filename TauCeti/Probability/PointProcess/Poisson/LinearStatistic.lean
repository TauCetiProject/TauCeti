/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic

import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.Probability.PointProcess.Poisson.Mecke

/-!
# The Mecke equation for linear statistics seen from a point

For a Poisson random measure `N` with σ-finite intensity `Λ` and a measurable kernel `g ≥ 0`, the
linear statistic `∫ g(x, y) N(dy)` collects the contributions to the point `x` of all points of
`N`, the point `x` included. Adding a point at `x` to `N` raises it by `g(x, x)`. The Mecke
equation then reads
`𝔼 ∫ F(x, ∫ g(x, y) N(dy)) N(dx) = ∫ 𝔼 F(x, ∫ g(x, y) N(dy) + g(x, x)) Λ(dx)`.
With `g` the indicator of a set of pairs, the linear statistic is the number of neighbours of `x`.

The functional `(x, μ) ↦ F(x, ∫ g(x, y) μ(dy))` need not be measurable on the space of all
measures, as the Mecke equation asks, but it is so on the measures that are finite on each set of a
countable cover, and almost every realization of `N` is such a measure.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke_lintegral`: the Mecke equation for a
  function of the point and of a linear statistic.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- **The Mecke equation for a linear statistic**: for a Poisson random measure `N` with σ-finite
intensity `Λ` and measurable `F, g ≥ 0`, the mean of `∫ F(x, ∫ g(x, y) N(dy)) N(dx)` is
`∫ 𝔼 F(x, ∫ g(x, y) N(dy) + g(x, x)) Λ(dx)`. -/
theorem IsPoissonRandomMeasure.lintegral_mecke_lintegral [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) {g : X → X → ℝ≥0∞} (hg : Measurable (uncurry g))
    {F : X → ℝ≥0∞ → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    ∫⁻ ω, ∫⁻ x, F x (∫⁻ y, g x y ∂N ω) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ω, F x (∫⁻ y, g x y ∂N ω + g x x) ∂P ∂Λ := by
  set G : Set (X × Measure X) := {p | ∀ n, p.2 (spanningSets Λ n) ≠ ∞}
  -- Off the measures finite on the spanning sets, replace the linear statistic by `0`.
  let m (x : X) (μ : Measure X) : ℝ≥0∞ := G.indicator (fun p ↦ ∫⁻ y, g p.1 y ∂p.2) (x, μ)
  have hm : Measurable (uncurry m) :=
    hg.indicator_lintegral_measure (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ)
  have hmeq {x : X} {μ : Measure X} (hμ : ∀ n, μ (spanningSets Λ n) ≠ ∞) :
      m x μ = ∫⁻ y, g x y ∂μ := indicator_of_mem (s := G) hμ _
  have hfin : ∀ᵐ ω ∂P, ∀ n, N ω (spanningSets Λ n) ≠ ∞ := ae_all_iff.2 fun n ↦
    (h.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)).mono
      fun _ hω ↦ hω.ne
  have hmecke := h.lintegral_mecke (f := fun x μ ↦ F x (m x μ))
    (hF.comp (measurable_fst.prodMk hm))
  refine Eq.trans (lintegral_congr_ae ?_) (hmecke.trans (lintegral_congr fun x ↦ ?_))
  · filter_upwards [hfin] with ω hω
    simp only [hmeq hω]
  · refine lintegral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    rw [hmeq fun n ↦ by simp [hω n], lintegral_add_measure,
      lintegral_dirac' x hg.of_uncurry_left]

end TauCeti.Probability
