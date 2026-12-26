/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.LargestProbability
public import TauCeti.Probability.LocalLimit.Stable.NormalAttraction
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.LocalLimit.Stable.SlowVariation

/-!
# The largest probability of an interval: examples

* For the simple random walk, `√n max_k P(S n = k) → 2 / √(2π)`. The factor `2` is the span.
* For real summands carried by a coset of `δℤ`, with `δ` maximal, `√n max_x P(S n = x)` tends to
  `δ / √(2πσ²)`, and the limit is the same for the intervals of a length less than `δ`.
* For nonlattice summands of any law, atoms or not, `√n sup_x P(S n = x) → 0`.
* For integer summands in the domain of normal attraction of a stable law of index `α`, the limit of
  `n ^ (1 / α) max_k P(S n = k)` is the span times the largest value of the stable density.
* For integer summands with infinite variance and tails `P(|X 0| > x) ∼ v / x²`, the scale is
  `√(n log n)` and the limit is `d / √(2πv)`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitLargestProbability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For the simple random walk, `√n max_k P(S n = k) → 2 / √(2π)`. -/
example {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ⨆ k : ℤ, P.real {ω | ∑ i ∈ Finset.range n, ξ i ω = k}) atTop
      (𝓝 (2 / √(2 * Real.pi))) := by
  have hspan : (P.map (ξ 0)).HasMaximalSpan 1 2 := (h.hasLaw 0).map_eq ▸ hasMaximalSpan_signLaw
  have hlim := h.indep.tendsto_sqrt_mul_iSup_measureReal_intCast_sum_mem_Icc (h.identDistrib · 0)
    hspan le_rfl
  simpa [← Int.cast_sum, Measure.iSup_measureReal_comp_eq _ _ Int.cast_injective,
    (h.hasLaw 0).intCast_of_signLaw.variance_rademacherMeasure] using hlim

/-- For real lattice summands of maximal span `δ`, the largest probabilities of a single value and
of an interval of length `h < δ` have the same limit `δ / √(2πσ²)` at the scale `√n`. The span may
be irrational. If `X 0` is not square integrable, then `σ² = 0` by convention and the limit is `0`.
-/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {x₀ δ h : ℝ} (hcarrier : P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = x₀ + δ * j} = 0)
    (hspan : ∀ x' δ' : ℝ, δ < δ' → P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = x' + δ' * j} ≠ 0)
    (hh : 0 ≤ h) (hhδ : h < δ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω = x}) atTop
        (𝓝 (δ / √(2 * Real.pi * Var[X 0; P]))) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) *
          ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)}) atTop
        (𝓝 (δ / √(2 * Real.pi * Var[X 0; P]))) := by
  have hfloor : ⌊h / δ⌋₊ = 0 := Nat.floor_eq_zero.2 ((div_lt_one (hh.trans_lt hhδ)).2 hhδ)
  constructor
  · simpa using hindep.tendsto_sqrt_mul_iSup_measureReal_sum_mem_Icc_of_lattice hident hcarrier
      hspan le_rfl
  · simpa [hfloor] using hindep.tendsto_sqrt_mul_iSup_measureReal_sum_mem_Icc_of_lattice hident
      hcarrier hspan hh

/-- For nonlattice summands the largest probability of a single value is of smaller order than
`1 / √n`, even if the law of the summands has atoms. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω = x}) atTop
      (𝓝 0) := by
  simpa using hindep.tendsto_sqrt_mul_iSup_measureReal_sum_mem_Icc hident hlattice le_rfl

/-- For integer summands of maximal span `d` whose characteristic function agrees at the origin with
that of a stable law of index `α`, up to `o(|t| ^ α)`, the largest probability of a value is of
order `n ^ (-1 / α)`, with the span times the largest value of the stable density as constant. -/
example {α β m : ℝ} {s : ℝ≥0} {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s)
    (hφ : (fun t ↦ charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α⁻¹ *
        ⨆ k : ℤ, P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}) atTop
      (𝓝 (d * ⨆ y, stablePDFReal α β s m y)) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P := by
    have := (hident 0).aemeasurable_fst
    fun_prop
  have := (Measure.isProbabilityMeasure_map_iff hX0).2 inferInstance
  have hα := (mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure (by simp) hφ).1.1
  have hlim := tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc_of_localLimit hident hspan.pos.ne'
    hspan.ae_dvd_sub ((tendsto_rpow_atTop (inv_pos.2 hα)).comp tendsto_natCast_atTop_atTop)
    (continuous_stablePDFReal α β s m) ⟨_, forall_mem_range.2 (stablePDFReal_le hα.le β s m)⟩ le_rfl
    (hindep.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure hident hspan hs hφ)
  simpa [← Int.cast_sum, Measure.iSup_measureReal_comp_eq _ _ Int.cast_injective] using hlim

/-- For integer summands of maximal span `d` with `x² P(|X 0| > x) → v > 0`, whose variance is
infinite, `√(n log n) max_k P(S n = k) → d / √(2πv)`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) {v : ℝ≥0} (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(X 0 ω : ℝ)|}) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ √(n * Real.log n) *
        ⨆ k : ℤ, P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}) atTop
      (𝓝 (d / √(2 * Real.pi * v))) := by
  have := hindep.isProbabilityMeasure
  have ha : Tendsto (fun n : ℕ ↦ √(n * Real.log n)) atTop atTop :=
    TauCeti.Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc_of_localLimit hident hspan.pos.ne'
    hspan.ae_dvd_sub ha (contDiff_gaussianPDFReal 0 v (n := 0)).continuous
    ⟨_, forall_mem_range.2 (gaussianPDFReal_le 0 v)⟩ le_rfl
    (hindep.localLimit_lattice_of_tendsto_sq_mul_tail hident hspan hv htail)
  simpa [← Int.cast_sum, Measure.iSup_measureReal_comp_eq _ _ Int.cast_injective,
    iSup_gaussianPDFReal, div_eq_mul_inv] using hlim

end TauCeti.Examples.LocalLimitLargestProbability
