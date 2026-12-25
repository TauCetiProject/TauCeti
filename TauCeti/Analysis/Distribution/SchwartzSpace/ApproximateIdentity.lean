/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.MaximalFunction.ApproximateIdentity

/-!
# Schwartz kernels at Lebesgue points

A Schwartz function `ψ` on a finite-dimensional real normed space is dominated by the radially
nonincreasing integrable profile `y ↦ K (1 + ‖y‖) ^ (-(n + 1))`, where `n` is the dimension
(`SchwartzMap.exists_antitoneOn_lintegral_ne_top_eNorm_le`). Its dilations therefore form an
approximate identity at every Lebesgue point of an `Lᵖ` function, `1 ≤ p ≤ ∞`, in the strong
form of a vanishing weighted oscillation:

`∫ ‖ψ y‖ * ‖f (x + ε • y) - v‖ dy → 0` as `ε → 0⁺`

(`SchwartzMap.tendsto_integral_norm_mul_norm_comp_add_smul_sub`). The kernel need not have
compact support. This controls Fourier packets `η ↦ ψ η • g (x + ε • η)` concentrating at a
Lebesgue point `x` of a frequency symbol `g`, uniformly in the physical variable.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2, Theorem 2.
-/

public section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A Schwartz function has a radially nonincreasing majorant `y ↦ ρ ‖y‖` of finite integral
against any additive Haar measure. -/
theorem exists_antitoneOn_lintegral_ne_top_eNorm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (ψ : 𝓢(E, F)) :
    ∃ ρ : ℝ → ℝ≥0∞, AntitoneOn ρ (Ici 0) ∧ ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞ ∧ ∀ y, ‖ψ y‖ₑ ≤ ρ ‖y‖ := by
  refine ⟨fun r ↦ ENNReal.ofReal (2 ^ (finrank ℝ E + 1) *
      (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ (finrank ℝ E + 1) 0 ψ)) *
        ENNReal.ofReal ((1 + r) ^ (-((finrank ℝ E + 1 : ℕ) : ℝ))),
    fun a ha b hb hab ↦ mul_le_mul_right
      (TauCeti.antitoneOn_ofReal_one_add_rpow_neg (Nat.cast_nonneg _) ha hb hab) _,
    ?_, ψ.eNorm_le_ofReal_mul_ofReal_one_add_norm_rpow_neg (finrank ℝ E + 1)⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (finite_integral_one_add_norm (E := E) (μ := μ) (r := ((finrank ℝ E + 1 : ℕ) : ℝ))
      (by push_cast; linarith)).ne

/-- **Schwartz kernels at Lebesgue points.** If `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, and the mean oscillation
`⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`, then for every Schwartz function `ψ`

`∫ ‖ψ y‖ * ‖f (x + ε • y) - v‖ dy → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_norm_mul_norm_comp_add_smul_sub (μ : Measure E) [μ.IsAddHaarMeasure]
    (ψ : 𝓢(E, F)) {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → G}
    (hf : MemLp f p μ) {x : E} {v : G}
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y, ‖ψ y‖ * ‖f (x + ε • y) - v‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ, hρ, hmass, hψ⟩ := ψ.exists_antitoneOn_lintegral_ne_top_eNorm_le μ
  have hlim := TauCeti.tendsto_lintegral_mul_eNorm_comp_sub_smul_sub hρ hmass
    hf.aestronglyMeasurable
    (TauCeti.maximalFunction_lt_top_of_tendsto_setAverage_norm_sub μ hp hf hv).ne hv
  have hlim' : Tendsto (fun ε : ℝ ↦ (∫⁻ y, ρ ‖y‖ * ‖f (x - ε • y) - v‖ₑ ∂μ).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity) ?_ hlim'
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with ε hlt
  -- Reflect `y ↦ -y`, then compare the Bochner integral with the lower integral.
  rw [← integral_neg_eq_self]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_mono (hlt.trans ENNReal.one_lt_top).ne (lintegral_mono fun y ↦ ?_)))
  simp only [smul_neg, ← sub_eq_add_neg, norm_mul, norm_norm]
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  gcongr
  simpa only [norm_neg] using hψ (-y)

end SchwartzMap
