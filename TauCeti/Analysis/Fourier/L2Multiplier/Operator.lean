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
  `L^∞(E; F →L[ℂ] G)`, unfolded by `MeasureTheory.Lp.fourierOperatorMultiplierCLM_apply`.
* `MeasureTheory.Lp.coeFn_fourier_fourierOperatorMultiplierCLM`: `(T_m f)^(ξ) = m(ξ) f̂(ξ)` for
  almost every `ξ`, and `MeasureTheory.Lp.fourierOperatorMultiplierCLM_eq_iff`, which characterizes
  `T_m f` by it.
* `MeasureTheory.Lp.norm_fourierOperatorMultiplierCLM_le`: the bound `‖T_m‖ ≤ ‖m‖_∞`.
* `MeasureTheory.Lp.isStarProjection_fourierOperatorMultiplierCLM`: a symbol that is almost
  everywhere an orthogonal projection gives an orthogonal projection.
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

/-- The multiplier with symbol `m` is `f ↦ 𝓕⁻ (ξ ↦ m(ξ) (𝓕 f)(ξ))`. This unfolds the definition:
on `L²`, `𝓕` and `𝓕⁻` are by definition `fourierTransformₗᵢ` and its inverse. -/
theorem fourierOperatorMultiplierCLM_apply :
    fourierOperatorMultiplierCLM m f = 𝓕⁻ (operatorMultiplication 2 m (𝓕 f)) := by
  simp only [fourierOperatorMultiplierCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  -- the instances define `𝓕` and `𝓕⁻` on `L²` as `fourierTransformₗᵢ` and its inverse
  rfl

/-- On the Fourier side, the multiplier with symbol `m` is the pointwise multiplication by `m`. -/
@[simp]
theorem fourier_fourierOperatorMultiplierCLM :
    𝓕 (fourierOperatorMultiplierCLM m f) = operatorMultiplication 2 m (𝓕 f) := by
  rw [fourierOperatorMultiplierCLM_apply, fourier_fourierInv_eq]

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

section StarProjection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A Fourier multiplier on `L²(E, F)` whose symbol is almost everywhere an orthogonal projection is
an orthogonal projection: it is the multiplication by the star projection `m` of `L^∞`, conjugated
by the Fourier transform. -/
theorem isStarProjection_fourierOperatorMultiplierCLM {m : Lp (F →L[ℂ] F) ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ, IsStarProjection (m ξ)) : IsStarProjection (fourierOperatorMultiplierCLM m) := by
  have hm' : IsStarProjection m := by
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [Lp.coeFn_mul m m, hm] with ξ hmul h
      rw [hmul, Pi.mul_apply, h.isIdempotentElem.eq]
    · filter_upwards [Lp.coeFn_star m, hm] with ξ hstar h
      rw [hstar, Pi.star_apply, h.isSelfAdjoint.star_eq]
  have h : fourierOperatorMultiplierCLM m = (fourierTransformₗᵢ E F).symm.conjStarAlgEquiv
      (operatorMultiplicationStarAlgHom ℂ F volume m) := by
    ext1 f
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      operatorMultiplicationStarAlgHom_apply, LinearIsometryEquiv.eq_symm_apply]
    -- the Fourier transform `𝓕` on `L²` is `fourierTransformₗᵢ` by definition of the instance
    exact fourier_fourierOperatorMultiplierCLM m f
  rw [h]
  exact (hm'.map _).map _

end StarProjection

end MeasureTheory.Lp
