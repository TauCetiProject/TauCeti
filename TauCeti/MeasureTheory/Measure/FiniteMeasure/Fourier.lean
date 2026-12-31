/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Equicontinuous

/-!
# Fourier criteria for weak convergence on the circle

Finite measures on an additive circle converge narrowly to a finite measure `μ` exactly when each of
their integer Fourier moments converges to that of `μ`
(`MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto`), and the same criterion
characterizes weak convergence of probability measures
(`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto`). In particular,
probability measures converge weakly to Haar probability exactly when every nonconstant Fourier
moment tends to zero (`MeasureTheory.ProbabilityMeasure.tendsto_haarAddCircle_iff`). This detects
uniform limits of wrapped distributions without requiring a density representation.

A finite measure on an additive circle is determined by its Fourier moments of nonnegative frequency
(`MeasureTheory.Measure.ext_of_forall_integral_fourier_eq`), since those of negative frequency are
their complex conjugates.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory

variable {T : ℝ} [Fact (0 < T)]

/-- Finite measures on an additive circle converge narrowly to a finite measure `μ` if and only if
each of their integer Fourier moments converges to the corresponding moment of `μ`. -/
theorem FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto {ι : Type*} {L : Filter ι}
    {μs : ι → FiniteMeasure (AddCircle T)} {μ : FiniteMeasure (AddCircle T)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ n : ℤ,
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L
        (𝓝 (∫ x, AddCircle.fourier n x ∂(μ : Measure (AddCircle T)))) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense_span
    (Submodule.dense_iff_topologicalClosure_eq_top.2 AddCircle.span_fourier_closure_eq_top),
    forall_mem_range]

/-- Probability measures on an additive circle converge weakly to a probability measure `μ` if and
only if each of their integer Fourier moments converges to the corresponding moment of `μ`. -/
theorem ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (AddCircle T)} {μ : ProbabilityMeasure (AddCircle T)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ n : ℤ,
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L
        (𝓝 (∫ x, AddCircle.fourier n x ∂(μ : Measure (AddCircle T)))) := by
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds,
    FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto]
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]

/-- Circle probability measures tend weakly to Haar probability exactly when every nonzero
integer Fourier moment tends to zero. -/
theorem ProbabilityMeasure.tendsto_haarAddCircle_iff {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (AddCircle T)} :
    Tendsto μs L (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) ↔ ∀ n : ℤ, n ≠ 0 →
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L (𝓝 0) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto]
  simp only [Measure.coe_toProbabilityMeasure, AddCircle.integral_fourier_haarAddCircle]
  refine ⟨fun h n hn ↦ by simpa [hn] using h n, fun h n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℂ)) L (𝓝 1))
  · simpa [hn] using h n hn

/-- Two finite measures on an additive circle with the same Fourier moments of nonnegative frequency
are equal. -/
theorem Measure.ext_of_forall_integral_fourier_eq {μ ν : Measure (AddCircle T)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, AddCircle.fourier n x ∂μ = ∫ x, AddCircle.fourier n x ∂ν) :
    μ = ν := by
  have hint (n : ℤ) : ∫ x, AddCircle.fourier n x ∂μ = ∫ x, AddCircle.fourier n x ∂ν := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact h m
    · simp only [AddCircle.fourier_neg, integral_conj, h m]
  let μf : FiniteMeasure (AddCircle T) := ⟨μ, ‹_›⟩
  let νf : FiniteMeasure (AddCircle T) := ⟨ν, ‹_›⟩
  have hlim : Tendsto (fun _ : ℕ ↦ μf) atTop (𝓝 νf) :=
    FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto.2 fun n ↦ by
      simpa only [μf, νf, FiniteMeasure.toMeasure_mk, hint n] using tendsto_const_nhds
  exact congrArg FiniteMeasure.toMeasure (tendsto_const_nhds_iff.1 hlim)

end MeasureTheory
