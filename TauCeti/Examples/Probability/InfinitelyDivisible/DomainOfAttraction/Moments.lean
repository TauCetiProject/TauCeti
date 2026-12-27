/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments

/-!
# Centering at the mean: examples

* When normalized sums of centered variables converge to a normal law, the centering constants can
  be dropped, and the limit then has mean `0`.
* The steps `ξ - 1` of the walk that codes a critical branching process, whose offspring law has
  mean `1`, need no centering.
* The condition `α > 1` is necessary: for Cauchy variables, of index `1`, the variables have no
  mean, and dropping the centering changes the limit.
-/

open MeasureTheory ProbabilityTheory Filter TauCeti
open scoped NNReal Topology

namespace TauCeti.Examples.DomainOfAttractionMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- If `(S n - b n) / a n` converges to the normal law with mean `m` and variance `v ≠ 0`, for
centered summands, then `S n / a n` converges to the normal law with mean `0` and variance `v`. -/
example {a b : ℕ → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hmean : P[X 0] = 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (gaussianReal m v)) :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id
      (fun _ ↦ P) (gaussianReal 0 v) := by
  simpa only [hmean, mul_zero, sub_zero, integral_id_gaussianReal, gaussianReal_map_sub_const,
    sub_self] using
    hindep.tendstoInDistribution_sum_range_sub_mul_integral_div hident
      (isStableLawWithIndex_two_gaussianReal m hv) hconv one_lt_two

/-- Let `μ` be an offspring law on `ℕ` with mean `1`, and let the law of `ξ - 1`, for `ξ` with law
`μ`, lie in the domain of attraction of a stable law with index `α > 1`. Then the sums of
independent copies of `ξ - 1`, divided by suitable `a n > 0` and not centered, converge in
distribution to a stable law with index `α` and mean `0`. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : ∫ k, (k : ℝ) ∂μ = 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {α : ℝ}
    (hν : IsStableLawWithIndex α ν) (hα : 1 < α)
    (h : IsInDomainOfAttraction (μ.map fun k : ℕ ↦ (k : ℝ) - 1) ν) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∃ (ν' : Measure ℝ) (_ : IsProbabilityMeasure ν'),
      IsStableLawWithIndex α ν' ∧ ∫ x, x ∂ν' = 0 ∧
      TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i) / a n) atTop id
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ.map fun k : ℕ ↦ (k : ℝ) - 1) ν' := by
  obtain ⟨a, ha, hconv⟩ := h.exists_tendstoInDistribution_sub_mul_integral hν hα
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
    .of_integral_ne_zero (hμ.trans_ne one_ne_zero)
  have hstep : ∫ x, x ∂(μ.map fun k : ℕ ↦ (k : ℝ) - 1) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_sub hint (integrable_const _), hμ]
    simp
  refine ⟨a, ha, _, inferInstance, ?_, ?_, by simpa [hstep] using hconv⟩
  · simpa [sub_eq_add_neg] using hν.map_mul_add one_ne_zero (-∫ y, y ∂ν)
  · have hid : Integrable (fun x ↦ x) ν := hν.integrable_id_iff.2 hα
    rw [integral_map (by fun_prop) (by fun_prop), integral_sub hid (integrable_const _)]
    simp

/-- For independent Cauchy variables with location `1` and scale `1`, `(S n - n) / n` converges to
the Cauchy law with location `0`, while `S n / n` converges to the one with location `1`. The
variables are not integrable, so the integral of `X 0` is `0` by convention, and the second limit is
not the one that the centering theorem would give for the index `α = 1`. Moments of order `q = α`
can also be infinite. -/
example (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 1 1) P) :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - n) / n) atTop id
        (fun _ ↦ P) (cauchyMeasure 0 1) ∧
      TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / n) atTop id
        (fun _ ↦ P) (cauchyMeasure 1 1) ∧
      ¬ MemLp (X 0) 1 P := by
  have hX (i : ℕ) := (hlaw i).aemeasurable
  have hnot : ¬ Integrable (X 0) P := fun h ↦
    Probability.not_integrable_id_cauchyMeasure 1 one_ne_zero (by
      rw [← (hlaw 0).map_eq]
      exact (integrable_map_measure aestronglyMeasurable_id (hX 0)).2 h)
  -- `(S n - c n) / n` has the Cauchy law with location `1 - c`.
  have key (c : ℝ) : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - n * c) / n) atTop id (fun _ ↦ P)
      (cauchyMeasure (1 - c) 1) := by
    rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id]
    refine fun t ↦ tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have := Fin.pos_iff_nonempty.1 hn
    have h := (hindep.precomp (g := ((↑) : Fin n → ℕ))
      Fin.val_injective).hasLaw_average_cauchyMeasure fun i ↦ hlaw i
    beta_reduce
    rw [Measure.map_id, sub_eq_add_neg 1 c, ← Probability.cauchyMeasure_map_add_const, ← h.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable]
    congr 2 with ω
    simp only [Function.comp_apply, Fintype.card_fin, Finset.sum_range]
    field_simp
    ring
  refine ⟨by simpa using key 1, ?_, fun h ↦ hnot (memLp_one_iff_integrable.1 h)⟩
  simpa [integral_undef hnot] using key 0

end TauCeti.Examples.DomainOfAttractionMoments
