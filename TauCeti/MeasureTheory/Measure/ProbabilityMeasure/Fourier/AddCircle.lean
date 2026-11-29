/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.DenseSpan

/-!
# Fourier criteria for weak convergence on the circle

Applying Stone–Weierstrass density of trigonometric polynomials (`span_fourier_closure_eq_top`) to
`DenseSpan`, probability measures on `AddCircle T` (`T > 0`) converge weakly to a proposed limit
measure `μ` iff all Fourier moments converge to the corresponding moments of `μ`, and are
determined by them.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.ProbabilityMeasure

variable {T : ℝ} [Fact (0 < T)] {ι : Type*} {L : Filter ι}
  {μs : ι → ProbabilityMeasure (AddCircle T)} {μ : ProbabilityMeasure (AddCircle T)}

/-- Weak convergence of probability measures on `AddCircle T` (`T > 0`) to `μ` iff all Fourier
moments converge to the corresponding Fourier moments of `μ`. -/
theorem tendsto_iff_forall_integral_fourier_tendsto :
    Tendsto μs L (𝓝 μ) ↔ ∀ n : ℤ,
      Tendsto (fun i ↦ ∫ x, fourier n x ∂(μs i : Measure (AddCircle T))) L
        (𝓝 (∫ x, fourier n x ∂(μ : Measure (AddCircle T)))) := by
  rw [tendsto_iff_forall_integral_tendsto_of_span_closure_eq_top ℂ (span_fourier_closure_eq_top)]
  simp

/-- Probability measures on `AddCircle T` (`T > 0`) tend weakly to Haar probability iff the Fourier
moment at each nonzero integer frequency tends to zero. -/
theorem tendsto_haarAddCircle_iff :
    Tendsto μs L (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) ↔ ∀ n : ℤ, n ≠ 0 →
      Tendsto (fun i ↦ ∫ x, fourier n x ∂(μs i : Measure (AddCircle T))) L (𝓝 0) := by
  rw [tendsto_iff_forall_integral_fourier_tendsto]
  simp only [Measure.coe_toProbabilityMeasure, AddCircle.integral_fourier_haarAddCircle]
  refine ⟨fun h n hn ↦ by simpa [hn] using h n, fun h n ↦ ?_⟩
  by_cases hn : n = 0
  · subst n; simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℂ)) L (𝓝 1))
  · simpa [hn] using h n hn

/-- A probability measure on `AddCircle T` (`T > 0`) is determined by its integer Fourier
moments. -/
theorem ext_of_forall_integral_fourier_eq {ν : ProbabilityMeasure (AddCircle T)}
    (h : ∀ n : ℤ, ∫ x, fourier n x ∂(μ : Measure (AddCircle T)) =
      ∫ x, fourier n x ∂(ν : Measure (AddCircle T))) : μ = ν :=
  ext_of_forall_integral_eq_of_span_closure_eq_top ℂ span_fourier_closure_eq_top (by simpa using h)

end MeasureTheory.ProbabilityMeasure
