/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Carrier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Minkowski's integral inequality for operator gauges

Let `g` be an operator gauge (`TauCeti.OperatorGauge`) whose carrier `g.Carrier` is complete, for
example the Schatten gauge `‖·‖_p` or any lower semicontinuous gauge into a Banach space. Let
`X₁, …, Xₙ` be operators of finite gauge and let `f₁, …, fₙ` be integrable scalar functions. Then
`g(∑ᵢ (∫ fᵢ) Xᵢ) ≤ ∫ g(∑ᵢ fᵢ(x) Xᵢ) dx`
(`TauCeti.OperatorGauge.map_sum_integral_smul_le`). The sum `∑ᵢ (∫ fᵢ) Xᵢ` is the Bochner
integral of `x ↦ ∑ᵢ fᵢ(x) Xᵢ` in the Banach space `g.Carrier`, which is normed by the gauge, so
this is the triangle inequality for the Bochner integral there.

Representing a coefficient as an integral, for instance by Fourier inversion, this bounds a
combination of fixed operators, such as a Schur multiplier acting on the blocks of an operator,
by an average of combinations whose gauges are known.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.OperatorGauge

variable {ι α 𝕜 E F : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (g : OperatorGauge 𝕜 E F) [CompleteSpace g.Carrier]

/-- **Minkowski's integral inequality for an operator gauge.** If the carrier of `g` is complete,
then for operators `Xᵢ` of finite gauge and integrable coefficients `fᵢ`,
`g(∑ᵢ (∫ fᵢ) Xᵢ) ≤ ∫ g(∑ᵢ fᵢ(x) Xᵢ) dx`. -/
theorem map_sum_integral_smul_le {s : Finset ι} {X : ι → E →L[𝕜] F}
    (hX : ∀ i ∈ s, g (X i) < ∞) {f : α → ι → 𝕜}
    (hf : ∀ i ∈ s, Integrable (fun x ↦ f x i) μ) :
    g (∑ i ∈ s, (∫ x, f x i ∂μ) • X i) ≤ ∫⁻ x, g (∑ i ∈ s, f x i • X i) ∂μ := by
  classical
  -- The Bochner integral in the carrier uses its real structure.
  let _ : NormedSpace ℝ g.Carrier := NormedSpace.restrictScalars ℝ 𝕜 _
  -- The operators `Xᵢ` as elements of the carrier.
  let Y : ι → g.Carrier := fun i ↦
    if h : g (X i) < ∞ then ⟨X i, g.mem_finiteSubmodule.2 h⟩ else 0
  have hY (c : ι → 𝕜) : ‖∑ i ∈ s, c i • Y i‖ₑ = g (∑ i ∈ s, c i • X i) := by
    rw [Carrier.enorm_eq_gauge, ← Carrier.toContinuousLinearMapL_apply, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    simp [Y, hX i hi]
  have hint : ∑ i ∈ s, (∫ x, f x i ∂μ) • Y i = ∫ x, ∑ i ∈ s, f x i • Y i ∂μ := by
    rw [integral_finsetSum _ fun i hi ↦ (hf i hi).smul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_smul_const _ _).symm
  simpa only [← hY, hint] using eNorm_integral_le_lintegral_eNorm (μ := μ)
    fun x ↦ ∑ i ∈ s, f x i • Y i

end TauCeti.OperatorGauge
