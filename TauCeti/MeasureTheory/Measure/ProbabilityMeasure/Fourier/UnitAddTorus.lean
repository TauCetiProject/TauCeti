/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.DenseSpan

/-!
# Fourier criteria for weak convergence on `UnitAddTorus d`

Applying Stone–Weierstrass density of trigonometric polynomials
(`UnitAddTorus.span_mFourier_closure_eq_top`) to `DenseSpan`, probability measures on
`UnitAddTorus d` converge weakly to a proposed limit measure `μ` iff all integer Fourier moments
converge to the corresponding moments of `μ`, and are determined by them.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.ProbabilityMeasure

variable {d : Type*} [Fintype d] {ι : Type*} {L : Filter ι}
  {μs : ι → ProbabilityMeasure (UnitAddTorus d)} {μ : ProbabilityMeasure (UnitAddTorus d)}

/-- Weak convergence on `UnitAddTorus d` to `μ` iff all integer Fourier moments converge to the
corresponding Fourier moments of `μ`. -/
theorem tendsto_iff_forall_integral_mFourier_tendsto :
    Tendsto μs L (𝓝 μ) ↔ ∀ k : d → ℤ,
      Tendsto (fun i ↦ ∫ x, UnitAddTorus.mFourier k x ∂(μs i : Measure (UnitAddTorus d))) L
        (𝓝 (∫ x, UnitAddTorus.mFourier k x ∂(μ : Measure (UnitAddTorus d)))) := by
  rw [tendsto_iff_forall_integral_tendsto_of_span_closure_eq_top ℂ
    UnitAddTorus.span_mFourier_closure_eq_top]; simp

/-- Probability measures on `UnitAddTorus d` tend weakly to Haar probability (`volume`) iff the
Fourier moment at each nonzero integer frequency vector tends to zero. -/
theorem tendsto_volume_unitAddTorus_iff :
    Tendsto μs L (𝓝 (volume : Measure (UnitAddTorus d)).toProbabilityMeasure) ↔ ∀ k : d → ℤ,
      k ≠ 0 → Tendsto (fun i ↦ ∫ x, UnitAddTorus.mFourier k x ∂(μs i : Measure (UnitAddTorus d)))
        L (𝓝 0) := by
  rw [tendsto_iff_forall_integral_mFourier_tendsto]
  simp only [Measure.coe_toProbabilityMeasure, TauCeti.UnitAddTorus.integral_mFourier]
  refine ⟨fun h k hk ↦ by simpa [hk] using h k, fun h k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; simpa [UnitAddTorus.mFourier_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℂ)) L (𝓝 1))
  · simpa [hk] using h k hk

/-- A probability measure on `UnitAddTorus d` is determined by its integer Fourier moments. -/
theorem ext_of_forall_integral_mFourier_eq {ν : ProbabilityMeasure (UnitAddTorus d)}
    (h : ∀ k : d → ℤ, ∫ x, UnitAddTorus.mFourier k x ∂(μ : Measure (UnitAddTorus d)) =
      ∫ x, UnitAddTorus.mFourier k x ∂(ν : Measure (UnitAddTorus d))) : μ = ν :=
  ext_of_forall_integral_eq_of_span_closure_eq_top ℂ UnitAddTorus.span_mFourier_closure_eq_top
    (by simpa using h)

end MeasureTheory.ProbabilityMeasure
