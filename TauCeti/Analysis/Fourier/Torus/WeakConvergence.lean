/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.DenseSpan
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Weak convergence via Fourier characters

The characters of a finite torus have dense complex linear span, so their integrals
determine probability measures and test weak convergence. For convergence to Haar
probability it suffices to check vanishing at every nonzero frequency.

## References

* T. Tao, *Higher Order Fourier Analysis*, §1.1.1, proof of Proposition 1.1.2.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open scoped Topology

namespace TauCeti

variable {d : Type*} [Fintype d]

/-- Character integrals test weak convergence to any probability on a finite torus. -/
theorem tendsto_probability_iff_mFourier {γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure (UnitAddTorus d)} {μ : ProbabilityMeasure (UnitAddTorus d)} :
    Tendsto p l (𝓝 μ) ↔ ∀ k : d → ℤ, Tendsto
      (fun n ↦ ∫ x, mFourier k x ∂(p n : Measure _)) l
      (𝓝 (∫ x, mFourier k x ∂(μ : Measure _))) :=
  tendsto_probability_iff_of_dense_span mFourier span_mFourier_closure_eq_top

/-- Two probability laws on the torus agreeing on all characters coincide. -/
theorem probability_ext_mFourier {μ ν : ProbabilityMeasure (UnitAddTorus d)}
    (h : ∀ k : d → ℤ, (∫ x, mFourier k x ∂(μ : Measure _)) =
      ∫ x, mFourier k x ∂(ν : Measure _)) : μ = ν :=
  probability_ext_of_dense_span mFourier span_mFourier_closure_eq_top h

/-- Weak convergence to Haar probability amounts to decay at every nonzero frequency. -/
theorem tendsto_probability_haar_iff_mFourier {γ : Type*} {l : Filter γ}
    {p : γ → ProbabilityMeasure (UnitAddTorus d)} :
    Tendsto p l (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus d))) ↔
      ∀ k : d → ℤ, k ≠ 0 → Tendsto
        (fun n ↦ ∫ x, mFourier k x ∂(p n : Measure _)) l (𝓝 0) :=
  tendsto_probability_iff_of_dense_span_nonzero mFourier span_mFourier_closure_eq_top
    mFourier_zero (by
      intro k hk
      change (∫ x, mFourier k x) = 0
      simp [UnitAddTorus.integral_mFourier, hk])

end TauCeti
