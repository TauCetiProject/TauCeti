/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.DenseSpan
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Fourier criteria for weak convergence on the circle

Probability measures on an additive circle converge weakly exactly when all their integer
Fourier moments converge. In particular, convergence to Haar probability is equivalent to
vanishing of every nonconstant Fourier moment. This detects the uniform limits of wrapped
distributions without requiring a density representation. Applied to a constant sequence, the
criterion shows that a circle probability measure is determined by its Fourier moments.

The proof uses Mathlib's `span_fourier_closure_eq_top`, the Stone–Weierstrass density of
trigonometric polynomials. Integration against a probability measure is uniformly Lipschitz
in the supremum norm, so convergence extends from this span to every continuous function.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.ProbabilityMeasure

variable {T : ℝ} [Fact (0 < T)] {ι : Type*} {L : Filter ι}
  {μs : ι → ProbabilityMeasure (AddCircle T)} {μ : ProbabilityMeasure (AddCircle T)}

/-- Weak convergence of circle probability measures is equivalent to convergence of all
integer Fourier moments. -/
theorem tendsto_iff_forall_integral_fourier_tendsto :
    Tendsto μs L (𝓝 μ) ↔ ∀ n : ℤ,
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L
        (𝓝 (∫ x, AddCircle.fourier n x ∂(μ : Measure (AddCircle T)))) :=
  TauCeti.tendsto_probability_iff_of_dense_span AddCircle.fourier
    AddCircle.span_fourier_closure_eq_top

/-- Circle probability measures tend weakly to Haar probability exactly when every nonzero
integer Fourier moment tends to zero. -/
theorem tendsto_haarAddCircle_iff :
    Tendsto μs L (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) ↔ ∀ n : ℤ, n ≠ 0 →
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L (𝓝 0) :=
  TauCeti.tendsto_probability_iff_of_dense_span_nonzero AddCircle.fourier
    AddCircle.span_fourier_closure_eq_top (by ext x; exact AddCircle.fourier_zero) (by
      intro k hk
      simp only [Measure.coe_toProbabilityMeasure, AddCircle.integral_fourier_haarAddCircle,
        ite_eq_right hk])

/-- A probability measure on an additive circle is determined by its integer Fourier moments. -/
theorem ext_of_forall_integral_fourier_eq {ν : ProbabilityMeasure (AddCircle T)}
    (h : ∀ n : ℤ, ∫ x, AddCircle.fourier n x ∂(μ : Measure (AddCircle T)) =
      ∫ x, AddCircle.fourier n x ∂(ν : Measure (AddCircle T))) :
    μ = ν :=
  TauCeti.probability_ext_of_dense_span AddCircle.fourier AddCircle.span_fourier_closure_eq_top h

end MeasureTheory.ProbabilityMeasure
