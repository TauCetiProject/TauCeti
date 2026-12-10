/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Hypotheses on the kernels of determinantal point processes

A kernel `K : S → S → 𝕜` on a measure space `(S, μ)` enters the theory of determinantal point
processes through the determinants `det [K (xᵢ, xⱼ)]` of its kernel matrices. This file states
the two standing hypotheses on such kernels:

* `TauCeti.IsAEPSDKernel`: the kernel matrices `[K (xᵢ, xⱼ)]` are positive semidefinite at
  almost every tuple of points;
* `TauCeti.IsLocallyIntegrableDiagonal`: the positive part of the real part of the diagonal
  `x ↦ K x x` has finite lower Lebesgue integral over every bounded window, a measurable set
  with compact closure.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), §4.2.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- The kernel matrices `[K (xᵢ, xⱼ)]` are positive semidefinite at almost every tuple of
points. -/
def IsAEPSDKernel (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ((Matrix.of K).submatrix x x).PosSemidef

/-- The defining property of an almost everywhere positive semidefinite kernel, usable without
unfolding the predicate. -/
theorem isAEPSDKernel_iff {K : S → S → 𝕜} {μ : Measure S} :
    IsAEPSDKernel K μ ↔
      ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ((Matrix.of K).submatrix x x).PosSemidef :=
  (Iff.rfl)

variable [TopologicalSpace S]

/-- The positive part of the real part of the diagonal `x ↦ K x x` has finite lower Lebesgue
integral over every bounded window, a measurable set with compact closure. For spectral kernels
the diagonal is real and nonnegative almost everywhere on each window, so this bounds the
integral of the diagonal itself. -/
def IsLocallyIntegrableDiagonal (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞

/-- The defining property of a locally integrable diagonal, usable without unfolding the
predicate. -/
theorem isLocallyIntegrableDiagonal_iff {K : S → S → 𝕜} {μ : Measure S} :
    IsLocallyIntegrableDiagonal K μ ↔
      ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
        ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞ :=
  (Iff.rfl)

end TauCeti
