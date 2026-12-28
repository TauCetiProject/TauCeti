/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.GrowingWindow
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Int
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Probability.LocalLimit.CharFun

/-!
# The lattice local limit theorem with a general norming

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that
`(Sₙ - b n) / a n` converges in distribution to a law `ν` with density `f`. The sum `Sₙ` lives on
`n c + dℤ`, and the local limit theorem says that, uniformly over the `k` in this coset,

`a n / d · P(Sₙ = k) - f((k - b n) / a n) → 0`.

No particular form of the limit law or of the norming constants is assumed: the theorem
isolates what the Fourier-analytic proof needs beyond convergence in distribution and the span
condition, namely `a n → ∞` and an integrable bound `G` for the characteristic functions
`t ↦ φ(t / a n) ^ n` on a window `|t| ≤ δ a n`. The finite variance case
at span one, with `a n = √n` and a Gaussian `G`, is
`TauCeti.Probability.localLimit_lattice_of_memLp`; the case
of normal attraction to a stable law, with `a n = n ^ (1 / α)`, is
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure`. If
`a n > 0` for large `n` and `ν` is not a point mass, then both conditions hold, and the theorem
without them is `ProbabilityTheory.iIndepFun.localLimit_stable_lattice`.

## Proof

Let `ψₙ` be the characteristic function of `(Sₙ - b n) / a n`, so that `|ψₙ(t)| = |φ(t / a n)| ^ n`.
Inversion on the coset `n c + dℤ` and Fourier inversion for `ν` give, with `x = (k - b n) / a n`,

`a n / d · P(Sₙ = k) - f(x) = (2π)⁻¹ ∫ exp (-i t x) (1_{|t| ≤ π a n / d} ψₙ(t) - charFun ν t) dt`,

which is bounded independently of `k` by `(2π)⁻¹ ∫ |1_{|t| ≤ π a n / d} ψₙ(t) - charFun ν t| dt`.
This integral tends to `0`: on `|t| ≤ δ a n` by dominated convergence, and on
`δ a n < |t| ≤ π a n / d` because the span condition gives `|φ(v)| ≤ η < 1` for `δ ≤ |v| ≤ π / d`,
so that `|ψₙ| ≤ η ^ n` there, while `a n η ^ n → 0` because of the bound `G`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution`: the lattice local
  limit theorem for a general norming, centering and span.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, and its proof.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.3 (p. 162).
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The error bound behind the lattice local limit theorem: for identically distributed integer
random variables whose law is carried by `c + dℤ`, and `a ≥ 0`, the distance between
`(a / d) P(Sₙ = k)` and the density of `ν` at `(k - b) / a` is bounded, uniformly over the `k` in
`n c + dℤ`, by an integral comparing the characteristic functions of `(Sₙ - b) / a` and `ν`. -/
private theorem abs_div_mul_measureReal_sum_sub_charFunDensity_le [IsFiniteMeasure P]
    {X : ℕ → Ω → ℤ} (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hc : ∀ᵐ k ∂P.map (X 0), (d : ℤ) ∣ k - c) {ν : Measure ℝ} (hν : Integrable (charFun ν))
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {n : ℕ} {k : ℤ} (hk : (d : ℤ) ∣ k - n * c) :
    |a / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} - ν.charFunDensity ((k - b) / a)| ≤
      (2 * π)⁻¹ * ∫ t, ‖(Set.Ioc (-(π / d * a)) (π / d * a)).indicator
        (charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b) / a)) t - charFun ν t‖ := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hS : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P := by fun_prop
  have hcarrier : ∀ᵐ l ∂P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω), (d : ℤ) ∣ l - n * c :=
    (ae_map_iff hS MeasurableSet.of_discrete).2 (ae_dvd_sum_range_sub_of_identDistrib hident hc n)
  have h := abs_div_mul_measureReal_singleton_sub_charFunDensity_le hcarrier hk hν ha b
  rw [map_measureReal_apply_of_aemeasurable hS (measurableSet_singleton k),
    AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable hS] at h
  simpa only [Function.comp_def, Int.cast_sum, Set.preimage, Set.mem_singleton_iff] using h

/-- **The lattice local limit theorem with a general norming.** Let `X 0, X 1, …` be independent
identically distributed integer random variables whose law has maximal span `d` on `c + dℤ`, and
let `Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that `(Sₙ - b n) / a n` converges in distribution to `ν`,
where `a n → ∞`, and that for some `δ > 0` and some integrable `G`, eventually
`‖φ(t / a n)‖ ^ n ≤ G t` for `|t| ≤ δ a n`, where `φ` is the characteristic function of `X 0`. Then,
uniformly over the integers `k` in `n c + dℤ`,
`a n / d · P(Sₙ = k) - f((k - b n) / a n) → 0`, where `f` is the continuous density
`Measure.charFunDensity ν` of `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν)
    {δ : ℝ} (hδ : 0 < δ) {G : ℝ → ℝ} (hG : Integrable G)
    (hdom : ∀ᶠ n in atTop, ∀ t, |t| ≤ δ * a n →
      ‖charFun (P.map fun ω ↦ (X 0 ω : ℝ)) (t / a n)‖ ^ n ≤ G t) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        ν.charFunDensity ((k - b n) / a n)| ≤ ε := by
  intro ε hε
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hd : 0 < (d : ℝ) := Nat.cast_pos.2 hspan.pos
  set φ := charFun (P.map fun ω ↦ (X 0 ω : ℝ))
  -- `ψ n` is the characteristic function of `(Sₙ - b n) / a n`.
  set ψ : ℕ → ℝ → ℂ := fun n ↦
    charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
  have hψ (n : ℕ) (t : ℝ) : ‖ψ n t‖ = ‖φ (t / a n)‖ ^ n := by
    exact iIndepFun.norm_charFun_map_sum_range_sub_div (X := fun i ω ↦ (X i ω : ℝ))
      (hindep.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ hcast) (fun i ↦ (hident i).comp hcast)
      n (a n) (b n) t
  have hlim (t : ℝ) : Tendsto (fun n ↦ ψ n t) atTop (𝓝 (charFun ν t)) := by
    simpa using hconv.tendsto_charFun t
  have hsmall : ∀ᶠ n in atTop, ∀ t, |t| ≤ δ * a n → ‖ψ n t‖ ≤ G t := by
    simpa only [hψ] using hdom
  -- Away from the origin, the span condition bounds `‖φ‖` by some `η < 1`.
  obtain ⟨η₀, hη₀, hfar₀⟩ := hspan.exists_lt_one_forall_norm_charFun_le_of_le_abs hδ
  rw [AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable (hX 0), Function.comp_def] at hfar₀
  set η := max η₀ (1 / 2)
  have hfar : ∀ᶠ n in atTop, ∀ t, δ * a n < |t| → |t| ≤ π / d * a n → ‖ψ n t‖ ≤ η ^ n := by
    filter_upwards [ha.eventually_gt_atTop 0] with n hn t h₁ h₂
    rw [hψ]
    gcongr
    refine (hfar₀ _ ?_ ?_).trans (le_max_left _ _)
    · rw [abs_div, abs_of_pos hn, le_div_iff₀ hn]
      exact h₁.le
    · rwa [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hν := ha.integrable_of_norm_le_of_abs_le_mul (.of_forall fun n ↦
    TauCeti.continuous_charFun_of_opensMeasurableSpace.aestronglyMeasurable)
    (.of_forall hlim) hδ hG hsmall
  have hη : |η| < 1 := by
    rw [abs_of_pos (lt_max_of_lt_right (by norm_num))]
    exact max_lt hη₀ (by norm_num)
  have := (Measure.isProbabilityMeasure_map_iff (hcast.comp_aemeasurable (hX 0))).2 ‹_›
  have hgrowth := (TauCeti.continuous_charFun_of_opensMeasurableSpace (μ := P.map fun ω ↦
    (X 0 ω : ℝ))).continuousAt.tendsto_mul_pow_of_norm_comp_div_pow_le (by simp)
    (ha.eventually_ge_atTop 0) hδ hG hdom hη
  have hcore := ha.tendsto_integral_norm_indicator_Ioc_sub (.of_forall hlim) hG hsmall
    (div_pos pi_pos hd) hfar hgrowth
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε)),
    ha.eventually_gt_atTop 0] with n hn han k hk
  exact (abs_div_mul_measureReal_sum_sub_charFunDensity_le hident hspan.ae_dvd_sub hν han.le (b n)
    hk).trans hn

end TauCeti.Probability
