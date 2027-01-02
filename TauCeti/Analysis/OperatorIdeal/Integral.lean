/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Carrier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Finset

/-!
# Minkowski's integral inequality for operator gauges

Let `g` be an operator gauge (`TauCeti.OperatorGauge`), for example the Schatten gauge `‖·‖_p`.
Let `X₁, …, Xₙ` be operators of finite gauge and let `f₁, …, fₙ` be integrable scalar functions.
Then `g(∑ᵢ (∫ fᵢ) Xᵢ) ≤ ∫ g(∑ᵢ fᵢ(x) Xᵢ) dx`
(`TauCeti.OperatorGauge.map_sum_integral_smul_le`). The carrier `g.Carrier` is normed by the
gauge, so this is Jensen's inequality for finite sums with integrable scalar weights in a
normed space that need not be complete (`MeasureTheory.norm_sum_integral_smul_le_integral_norm`).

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
  (g : OperatorGauge 𝕜 E F)

/-- **Minkowski's integral inequality for an operator gauge.** For operators `Xᵢ` of finite gauge
and integrable coefficients `fᵢ`, `g(∑ᵢ (∫ fᵢ) Xᵢ) ≤ ∫ g(∑ᵢ fᵢ(x) Xᵢ) dx`. -/
theorem map_sum_integral_smul_le {s : Finset ι} {X : ι → E →L[𝕜] F}
    (hX : ∀ i ∈ s, g (X i) < ∞) {f : α → ι → 𝕜}
    (hf : ∀ i ∈ s, Integrable (fun x ↦ f x i) μ) :
    g (∑ i ∈ s, (∫ x, f x i ∂μ) • X i) ≤ ∫⁻ x, g (∑ i ∈ s, f x i • X i) ∂μ := by
  classical
  -- The operators `Xᵢ`, `i ∈ s`, as elements of the carrier.
  let Y : s → g.Carrier := fun i ↦ ⟨X i, g.mem_finiteSubmodule.2 (hX i i.property)⟩
  have hY (c : ι → 𝕜) : ‖∑ i : s, c i • Y i‖ₑ = g (∑ i ∈ s, c i • X i) := by
    rw [Carrier.enorm_eq_gauge, ← Carrier.toContinuousLinearMapL_apply, map_sum,
      ← Finset.sum_coe_sort s]
    simp [Y]
  rw [← hY, lintegral_congr fun x ↦ (hY (f x)).symm]
  by_cases htop : ∫⁻ x, ‖∑ i : s, f x i • Y i‖ₑ ∂μ = ∞
  · exact htop ▸ le_top
  have hm : AEStronglyMeasurable (fun x ↦ ∑ i : s, f x i • Y i) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦
      (hf i i.property).aestronglyMeasurable.smul_const _
  have h := norm_sum_integral_smul_le_integral_norm (w := fun (i : s) x ↦ f x i)
    (fun i ↦ hf i i.property) Y
  rw [integral_norm_eq_lintegral_eNorm hm, ← ENNReal.ofReal_le_iff_le_toReal htop] at h
  rwa [ofReal_norm] at h

end TauCeti.OperatorGauge
