/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Data.ENNReal.Mul

/-!
# Cauchy–Schwarz inequality for three measures

Let `ρ`, `μ` and `ν` be measures with `ρ s ^ 2 ≤ μ s * ν s` for every measurable set `s`. Then, for
all `H, K ≥ 0` with `H` a.e.-measurable for `μ` and `K` a.e.-measurable for `ν`,
`(∫⁻ x, H x * K x ∂ρ) ^ 2 ≤ (∫⁻ x, H x ^ 2 ∂μ) * ∫⁻ x, K x ^ 2 ∂ν`.
No measurability with respect to `ρ` is needed, since `ρ` is absolutely continuous with respect to
`μ` and `ν`. For `ρ = μ = ν` this is the Cauchy–Schwarz inequality.

For σ-finite `μ` and `ν`, the hypothesis on sets follows from the linear inequalities
`2 ρ ≤ q μ + q⁻¹ ν`, `q > 0`, by `MeasureTheory.Measure.sq_apply_le_mul_of_forall_two_smul_le`.

## Main results

* `MeasureTheory.sq_lintegral_mul_le_of_forall_sq_apply_le`: the inequality for integrals.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {ρ μ ν : Measure α}

/-- The inequality `sq_lintegral_mul_le_of_forall_sq_apply_le` for simple functions. -/
private theorem sq_lintegral_simpleFunc_mul_le
    (h : ∀ s, MeasurableSet s → ρ s ^ 2 ≤ μ s * ν s) (F G : SimpleFunc α ℝ≥0∞) :
    (∫⁻ x, F x * G x ∂ρ) ^ 2 ≤ (∫⁻ x, F x ^ 2 ∂μ) * ∫⁻ x, G x ^ 2 ∂ν := by
  have e (m : Measure α) (φ : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) : ∫⁻ x, φ (F x, G x) ∂m =
      ∑ c ∈ (F.pair G).range, φ c * m (F.pair G ⁻¹' {c}) := by
    rw [← SimpleFunc.map_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
    simp only [SimpleFunc.map_apply, SimpleFunc.pair_apply]
  rw [e ρ fun c ↦ c.1 * c.2, e μ fun c ↦ c.1 ^ 2, e ν fun c ↦ c.2 ^ 2]
  refine ENNReal.sum_sq_le_sum_mul_sum_of_sq_le_mul _ fun c _ ↦ ?_
  calc (c.1 * c.2 * ρ (F.pair G ⁻¹' {c})) ^ 2
      = c.1 ^ 2 * c.2 ^ 2 * ρ (F.pair G ⁻¹' {c}) ^ 2 := by ring
    _ ≤ c.1 ^ 2 * c.2 ^ 2 * (μ (F.pair G ⁻¹' {c}) * ν (F.pair G ⁻¹' {c})) := by
      gcongr; exact h _ (SimpleFunc.measurableSet_fiber _ _)
    _ = _ := by ring

/-- **Cauchy–Schwarz inequality for three measures.** If `ρ s ^ 2 ≤ μ s * ν s` for every measurable
set `s`, then `(∫⁻ x, H x * K x ∂ρ) ^ 2 ≤ (∫⁻ x, H x ^ 2 ∂μ) * ∫⁻ x, K x ^ 2 ∂ν` for all
`H, K ≥ 0` with `H` a.e.-measurable for `μ` and `K` a.e.-measurable for `ν`. -/
theorem sq_lintegral_mul_le_of_forall_sq_apply_le
    (h : ∀ s, MeasurableSet s → ρ s ^ 2 ≤ μ s * ν s) {H K : α → ℝ≥0∞}
    (hH : AEMeasurable H μ) (hK : AEMeasurable K ν) :
    (∫⁻ x, H x * K x ∂ρ) ^ 2 ≤ (∫⁻ x, H x ^ 2 ∂μ) * ∫⁻ x, K x ^ 2 ∂ν := by
  have hρμ : ρ ≪ μ := .mk fun s hs h0 ↦ by simpa [h0] using h s hs
  have hρν : ρ ≪ ν := .mk fun s hs h0 ↦ by simpa [h0] using h s hs
  wlog hm : Measurable H ∧ Measurable K generalizing H K
  · have := this hH.measurable_mk.aemeasurable hK.measurable_mk.aemeasurable
      ⟨hH.measurable_mk, hK.measurable_mk⟩
    have e₁ : ∫⁻ x, H x ^ 2 ∂μ = ∫⁻ x, hH.mk H x ^ 2 ∂μ :=
      lintegral_congr_ae (hH.ae_eq_mk.fun_comp (· ^ 2))
    have e₂ : ∫⁻ x, K x ^ 2 ∂ν = ∫⁻ x, hK.mk K x ^ 2 ∂ν :=
      lintegral_congr_ae (hK.ae_eq_mk.fun_comp (· ^ 2))
    have e₃ : ∫⁻ x, H x * K x ∂ρ = ∫⁻ x, hH.mk H x * hK.mk K x ∂ρ :=
      lintegral_congr_ae ((hρμ.ae_eq hH.ae_eq_mk).mul (hρν.ae_eq hK.ae_eq_mk))
    rwa [e₁, e₂, e₃]
  obtain ⟨hH, hK⟩ := hm
  have hle {F : α → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (x : α) : SimpleFunc.eapprox F n x ≤ F x :=
    (le_iSup (SimpleFunc.eapprox F · x) n).trans_eq (SimpleFunc.iSup_eapprox_apply hF x)
  have hmono (x : α) : Monotone fun n ↦ SimpleFunc.eapprox H n x * SimpleFunc.eapprox K n x :=
    fun m n hmn ↦ mul_le_mul' (SimpleFunc.monotone_eapprox H hmn x)
      (SimpleFunc.monotone_eapprox K hmn x)
  have hlim : Tendsto (fun n ↦ ∫⁻ x, SimpleFunc.eapprox H n x * SimpleFunc.eapprox K n x ∂ρ) atTop
      (𝓝 (∫⁻ x, H x * K x ∂ρ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (SimpleFunc.measurable _).mul (SimpleFunc.measurable _) |>.aemeasurable)
      (ae_of_all _ hmono) (ae_of_all _ fun x ↦ ?_)
    have hsup : ⨆ n, SimpleFunc.eapprox H n x * SimpleFunc.eapprox K n x = H x * K x := by
      rw [← ENNReal.iSup_mul_iSup_of_monotone (fun _ _ h ↦ SimpleFunc.monotone_eapprox H h x)
        fun _ _ h ↦ SimpleFunc.monotone_eapprox K h x, SimpleFunc.iSup_eapprox_apply hH,
        SimpleFunc.iSup_eapprox_apply hK]
    exact hsup ▸ tendsto_atTop_iSup (hmono x)
  refine le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hlim) fun n ↦
    (sq_lintegral_simpleFunc_mul_le h _ _).trans ?_
  gcongr with x x
  · exact hle hH n x
  · exact hle hK n x

end MeasureTheory
