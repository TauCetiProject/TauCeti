/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Fourier multipliers on `L²` with operator-valued symbols

Let `E` be a finite-dimensional real inner product space and `F`, `G` complex Hilbert spaces. For an
essentially bounded operator-valued symbol `m ∈ L^∞(E; F →L[ℂ] G)`, the **Fourier multiplier**
with symbol `m` is the operator

`T_m f = 𝓕⁻ (ξ ↦ m(ξ) (𝓕 f)(ξ))`

from `L²(E, F)` to `L²(E, G)`. By Plancherel's theorem it is conjugate to the pointwise
multiplication `MeasureTheory.Lp.operatorMultiplication`, so `‖T_m‖ ≤ ‖m‖_∞`. Matrix-valued symbols
such as that of the Leray projection, `1 - ξ ⊗ ξ / ‖ξ‖²`, are of this kind. For scalar symbols see
`MeasureTheory.Lp.fourierMultiplierCLM`.

## Main declarations

* `MeasureTheory.Lp.fourierOperatorMultiplierCLM`: the Fourier multiplier on `L²` with symbol in
  `L^∞(E; F →L[ℂ] G)`.
* `MeasureTheory.Lp.coeFn_fourier_fourierOperatorMultiplierCLM`: `(T_m f)^(ξ) = m(ξ) f̂(ξ)` for
  almost every `ξ`, and `MeasureTheory.Lp.fourierOperatorMultiplierCLM_eq_iff`, which characterizes
  `T_m f` by it.
* `MeasureTheory.Lp.norm_fourierOperatorMultiplierCLM_le`: the bound `‖T_m‖ ≤ ‖m‖_∞`.
-/

public section

noncomputable section

open scoped ENNReal
open FourierTransform

namespace MeasureTheory.Lp

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The **Fourier multiplier** from `L²(E, F)` to `L²(E, G)` with operator-valued symbol
`m ∈ L^∞(E; F →L[ℂ] G)`: the bounded operator `f ↦ 𝓕⁻ (ξ ↦ m(ξ) (𝓕 f)(ξ))`, where `𝓕` is the
Fourier transform on `L²`. -/
def fourierOperatorMultiplierCLM (m : Lp (F →L[ℂ] G) ∞ (volume : Measure E)) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp G 2 (volume : Measure E) :=
  (fourierTransformₗᵢ E G).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    operatorMultiplication 2 m ∘L
      (fourierTransformₗᵢ E F).toContinuousLinearEquiv.toContinuousLinearMap

variable (m : Lp (F →L[ℂ] G) ∞ (volume : Measure E)) (f : Lp F 2 (volume : Measure E))

/-- On the Fourier side, the multiplier with symbol `m` is the pointwise multiplication by `m`. -/
theorem fourier_fourierOperatorMultiplierCLM :
    𝓕 (fourierOperatorMultiplierCLM m f) = operatorMultiplication 2 m (𝓕 f) :=
  fourier_fourierInv_eq _

/-- **The symbol of an operator-valued multiplier**: `(T_m f)^(ξ) = m(ξ) f̂(ξ)` for almost every
`ξ`. -/
theorem coeFn_fourier_fourierOperatorMultiplierCLM :
    𝓕 (fourierOperatorMultiplierCLM m f) =ᵐ[volume] fun ξ ↦ m ξ (𝓕 f ξ) := by
  rw [fourier_fourierOperatorMultiplierCLM]
  exact operatorMultiplication_ae m (𝓕 f)

/-- For a bounded symbol given by a function `m`, the Fourier transform of `T_m f` is
`ξ ↦ m ξ (𝓕 f ξ)` almost everywhere. -/
theorem coeFn_fourier_fourierOperatorMultiplierCLM_toLp {m : E → F →L[ℂ] G}
    (hm : MemLp m ∞ volume) :
    𝓕 (fourierOperatorMultiplierCLM (hm.toLp m) f) =ᵐ[volume] fun ξ ↦ m ξ (𝓕 f ξ) := by
  filter_upwards [coeFn_fourier_fourierOperatorMultiplierCLM (hm.toLp m) f, hm.coeFn_toLp]
    with ξ h₁ h₂
  rw [h₁, h₂]

variable {m f} in
/-- The multiplier is characterized by its symbol: `T_m f = g` exactly when `m(ξ) f̂(ξ) = ĝ(ξ)` for
almost every `ξ`. -/
theorem fourierOperatorMultiplierCLM_eq_iff {g : Lp G 2 (volume : Measure E)} :
    fourierOperatorMultiplierCLM m f = g ↔ ∀ᵐ ξ, m ξ (𝓕 f ξ) = 𝓕 g ξ := by
  refine ⟨fun h ↦ h ▸ (coeFn_fourier_fourierOperatorMultiplierCLM m f).symm, fun h ↦ ?_⟩
  exact (fourierTransformₗᵢ E G).injective
    (Lp.ext ((coeFn_fourier_fourierOperatorMultiplierCLM m f).trans h))

/-- The multiplier with symbol `m` changes the `L²` norm by at most the factor `‖m‖_∞`. -/
theorem norm_fourierOperatorMultiplierCLM_apply_le :
    ‖fourierOperatorMultiplierCLM m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← norm_fourier_eq, fourier_fourierOperatorMultiplierCLM, ← norm_fourier_eq f]
  exact norm_operatorMultiplication_apply_le m (𝓕 f)

/-- **Plancherel bound** for operator-valued multipliers: `‖T_m‖ ≤ ‖m‖_∞`. -/
theorem norm_fourierOperatorMultiplierCLM_le : ‖fourierOperatorMultiplierCLM m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m)
    (norm_fourierOperatorMultiplierCLM_apply_le m)

end MeasureTheory.Lp
