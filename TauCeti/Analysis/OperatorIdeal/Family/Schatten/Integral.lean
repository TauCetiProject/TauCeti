/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Minkowski's integral inequality for the Schatten gauge

Let `X₁, …, Xₙ` be operators of finite extended Schatten gauge `‖·‖_p` (`TauCeti.schattenGauge`)
between Hilbert spaces over `ℝ` or `ℂ`, and let `f₁, …, fₙ` be integrable scalar functions. Then
`‖∑ᵢ (∫ fᵢ) Xᵢ‖_p ≤ ∫ ‖∑ᵢ fᵢ(x) Xᵢ‖_p dx`
(`TauCeti.schattenGauge_sum_integral_smul_le`). The sum `∑ᵢ (∫ fᵢ) Xᵢ` is the Bochner integral of
`x ↦ ∑ᵢ fᵢ(x) Xᵢ` in the Schatten class `S_p`, which is a Banach space normed by the gauge, so this
is the triangle inequality for the Bochner integral there.

Representing a coefficient as an integral, for instance by Fourier inversion, this bounds a
combination of fixed operators, such as a Schur multiplier acting on the blocks of an operator,
by an average of combinations whose gauges are known.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Minkowski's integral inequality for the Schatten gauge.** For operators `Xᵢ` of finite
extended Schatten gauge and integrable coefficients `fᵢ`,
`‖∑ᵢ (∫ fᵢ) Xᵢ‖_p ≤ ∫ ‖∑ᵢ fᵢ(x) Xᵢ‖_p dx`. -/
theorem schattenGauge_sum_integral_smul_le {s : Finset ι} {X : ι → E →L[𝕜] F}
    (hX : ∀ i ∈ s, schattenGauge p (X i) < ∞) {f : α → ι → 𝕜}
    (hf : ∀ i ∈ s, Integrable (fun x ↦ f x i) μ) :
    schattenGauge p (∑ i ∈ s, (∫ x, f x i ∂μ) • X i) ≤
      ∫⁻ x, schattenGauge p (∑ i ∈ s, f x i • X i) ∂μ := by
  classical
  -- The Bochner integral in `S_p` uses its real structure.
  let _ : NormedSpace ℝ (SchattenClass 𝕜 p E F) := NormedSpace.restrictScalars ℝ 𝕜 _
  -- The operators `Xᵢ` as elements of `S_p`.
  let Y : ι → SchattenClass 𝕜 p E F := fun i ↦
    if h : schattenGauge p (X i) < ∞ then
      ⟨X i, by rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]; exact h⟩
    else 0
  have hY (c : ι → 𝕜) : ‖∑ i ∈ s, c i • Y i‖ₑ = schattenGauge p (∑ i ∈ s, c i • X i) := by
    rw [SchattenClass.enorm_eq_schattenGauge, ← OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    simp [Y, hX i hi, OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  have hint : ∑ i ∈ s, (∫ x, f x i ∂μ) • Y i = ∫ x, ∑ i ∈ s, f x i • Y i ∂μ := by
    rw [integral_finsetSum _ fun i hi ↦ (hf i hi).smul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_smul_const _ _).symm
  simpa only [← hY, hint] using eNorm_integral_le_lintegral_eNorm (μ := μ)
    fun x ↦ ∑ i ∈ s, f x i • Y i

end TauCeti
