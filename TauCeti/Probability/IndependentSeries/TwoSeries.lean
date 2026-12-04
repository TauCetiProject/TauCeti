/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Martingale.Difference.Series

/-!
# Kolmogorov's two-series theorem

Let `X i` be independent square-integrable real random variables. If the series of variances
`∑ Var(X i)` is finite, then the centred series `∑ (X i - E X i)` converges almost surely; if
moreover the series of means `∑ E X i` converges, then the series `∑ X i` converges almost surely.
It is the key input to the sufficiency half of Kolmogorov's three-series theorem, which applies it
to truncated variables, and with Kronecker's lemma it gives the strong law of large numbers with
norming constants.

The centred terms `X (i + 1) - E X (i + 1)` are martingale differences for the natural filtration
of the `X i`, and their second moments are the variances, so the series converges by the almost
everywhere convergence of `L²`-bounded martingales
(`TauCeti.MeasureTheory.exists_ae_tendsto_sum_range_of_summable_integral_sq`). No measurability of
the `X i` is assumed beyond the almost everywhere strong measurability that square integrability
provides: the statements pass to measurable modifications.

## Main results

* `TauCeti.Probability.ae_exists_tendsto_sum_sub_integral_of_summable_variance`: for independent
  square-integrable `X i` with `∑ Var(X i) < ∞`, the series `∑ (X i - E X i)` converges almost
  surely.
* `TauCeti.Probability.ae_exists_tendsto_partialSum_of_summable_variance`: the two-series
  theorem; if moreover `∑ E X i` converges, then `∑ X i` converges almost surely.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Theorem 2.5.6.
* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Theorem 8.11.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The centred two-series theorem for strongly measurable summands, which carry a natural
filtration. -/
private theorem ae_exists_tendsto_sum_sub_integral_of_stronglyMeasurable (X : ℕ → Ω → ℝ)
    (hX : ∀ i, StronglyMeasurable (X i)) (hind : iIndepFun X μ) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hvar : Summable fun i ↦ variance (X i) μ) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum (fun i ω ↦ X i ω - μ[X i]) n ω) atTop (𝓝 l) := by
  have := hind.isProbabilityMeasure
  -- The terms after the first are martingale differences for the natural filtration of `X`.
  let ℱ := Filtration.natural X hX
  let Y : ℕ → Ω → ℝ := fun s ω ↦ X (s + 1) ω - μ[X (s + 1)]
  have hYm (s : ℕ) : StronglyMeasurable[ℱ (s + 1)] (Y s) :=
    (Filtration.stronglyAdapted_natural hX (s + 1)).sub stronglyMeasurable_const
  have hYL2 (s : ℕ) : MemLp (Y s) 2 μ := (hL2 (s + 1)).sub (memLp_const _)
  have hYc (s : ℕ) : μ[Y s | ℱ s] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub ((hL2 (s + 1)).integrable one_le_two)
      (integrable_const μ[X (s + 1)]) (ℱ s), hind.condExp_natural_ae_eq_of_lt hX s.lt_succ_self]
      with ω h₁ h₂
    simp only [Y, Pi.sub_def] at h₁ ⊢
    rw [h₁, h₂, condExp_const (ℱ.le s), Pi.zero_apply, sub_self]
  have hsum : Summable fun s ↦ ∫ ω, Y s ω ^ 2 ∂μ := by
    simpa only [Y, ← variance_eq_integral (hX _).measurable.aemeasurable] using
      (summable_nat_add_iff 1).2 hvar
  filter_upwards [TauCeti.MeasureTheory.exists_ae_tendsto_sum_range_of_summable_integral_sq
    hYm hYL2 hYc hsum] with ω ⟨l, hl⟩
  refine ⟨l + (X 0 ω - μ[X 0]), (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  simpa only [partialSum_apply, sum_range_succ'] using hl.add_const (X 0 ω - μ[X 0])

/-- **Kolmogorov's two-series theorem, centred form.** If independent square-integrable real
random variables have a finite series of variances, the series of their centred values
`∑ (X i - E X i)` converges almost surely. -/
theorem ae_exists_tendsto_sum_sub_integral_of_summable_variance (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hvar : Summable fun i ↦ variance (X i) μ) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum (fun i ω ↦ X i ω - μ[X i]) n ω) atTop (𝓝 l) := by
  -- Pass to strongly measurable modifications, which have the same law, means and variances.
  let X' : ℕ → Ω → ℝ := fun i ↦ (hL2 i).aestronglyMeasurable.mk (X i)
  have hXX' (i : ℕ) : X i =ᵐ[μ] X' i := (hL2 i).aestronglyMeasurable.ae_eq_mk
  have hmean (i : ℕ) : μ[X i] = μ[X' i] := integral_congr_ae (hXX' i)
  filter_upwards [ae_exists_tendsto_sum_sub_integral_of_stronglyMeasurable X'
      (fun i ↦ (hL2 i).aestronglyMeasurable.stronglyMeasurable_mk) (hind.congr hXX')
      (fun i ↦ (hL2 i).ae_eq (hXX' i)) (by simpa only [variance_congr (hXX' _)] using hvar),
    ae_all_iff.2 hXX'] with ω ⟨l, hl⟩ hω
  exact ⟨l, by simpa only [partialSum_apply, hω, hmean] using hl⟩

/-- **Kolmogorov's two-series theorem.** If independent square-integrable real random variables
have a convergent series of means and a finite series of variances, the series `∑ X i` converges
almost surely. -/
theorem ae_exists_tendsto_partialSum_of_summable_variance (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∃ m, Tendsto (fun n ↦ ∑ i ∈ range n, μ[X i]) atTop (𝓝 m))
    (hvar : Summable fun i ↦ variance (X i) μ) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  obtain ⟨m, hm⟩ := hmean
  filter_upwards [ae_exists_tendsto_sum_sub_integral_of_summable_variance X hind hL2 hvar]
    with ω ⟨l, hl⟩
  refine ⟨l + m, (hl.add hm).congr fun n ↦ ?_⟩
  -- The centred terms are `X` minus the constant sequence of means.
  rw [show (fun i ω ↦ X i ω - μ[X i]) = X - fun i _ ↦ μ[X i] from rfl, partialSum_sub]
  simp only [Pi.sub_apply, partialSum_apply, sub_add_cancel]

end TauCeti.Probability
