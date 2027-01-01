/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.LargestProbability
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.MeasureTheory.Measure.Map.Basic

/-!
# The largest probability of an interval at the scale `√n`: examples

* For the simple random walk, `√n max_k P(S n = k) → 2 / √(2π)`. The factor `2` is the span.
* For real summands carried by a coset of `δℤ`, with `δ` maximal, `√n max_x P(S n = x)` tends to
  `δ / √(2πσ²)`, and the limit is the same for the intervals of a length less than `δ`.
* For nonlattice summands of any law, atoms or not, `√n sup_x P(S n = x) → 0`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped Topology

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

end TauCeti.Examples.LocalLimitLargestProbability
