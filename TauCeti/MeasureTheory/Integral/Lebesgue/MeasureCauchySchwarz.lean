/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.MeanInequalities.Holder

/-!
# Cauchy–Schwarz inequality for three measures

Let `ρ`, `μ` and `ν` be measures with `ρ s ^ 2 ≤ μ s * ν s` for every measurable set `s`. Then, for
all functions `H, K ≥ 0`,
`(∫⁻ x, H x * K x ∂ρ) ^ 2 ≤ (∫⁻ x, H x ^ 2 ∂μ) * ∫⁻ x, K x ^ 2 ∂ν`.
For `ρ = μ = ν` this is the Cauchy–Schwarz inequality.

The hypothesis on sets is quadratic in the measures. For σ-finite `μ` and `ν` it follows from
the family of linear inequalities `2 ρ ≤ q μ + q⁻¹ ν`, `q > 0`, which is easier to check, since an
inequality between combinations of measures can be tested on fewer sets.

## Main results

* `MeasureTheory.Measure.sq_apply_le_mul_of_forall_two_smul_le`: if `2 ρ ≤ q μ + q⁻¹ ν` for all
  `q > 0`, then `ρ s ^ 2 ≤ μ s * ν s` for every set `s`.
* `MeasureTheory.sq_lintegral_mul_le_of_forall_sq_apply_le`: the inequality for integrals.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {ρ μ ν : Measure α}

/-- If `2 r ≤ q a + q⁻¹ b` for all `q > 0`, then `r ^ 2 ≤ a b`. -/
private theorem sq_le_mul_of_forall_two_mul_le {r a b : ℝ≥0}
    (h : ∀ q : ℝ≥0, q ≠ 0 → 2 * r ≤ q * a + q⁻¹ * b) : r ^ 2 ≤ a * b := by
  have key : discrim (a : ℝ) (-(2 * r)) b ≤ 0 := by
    refine discrim_le_zero fun x ↦ ?_
    rcases le_or_gt x 0 with hx | hx
    · nlinarith [mul_nonneg a.coe_nonneg (mul_self_nonneg x),
        mul_nonneg r.coe_nonneg (neg_nonneg.2 hx), b.coe_nonneg]
    · lift x to ℝ≥0 using hx.le
      have hx0 : (x : ℝ) ≠ 0 := hx.ne'
      have h1 : (2 * r : ℝ) ≤ x * a + (x : ℝ)⁻¹ * b := mod_cast h x (mod_cast hx0)
      have h2 := mul_le_mul_of_nonneg_left h1 hx.le
      rw [mul_add, mul_inv_cancel_left₀ hx0] at h2
      linarith
  rw [discrim] at key
  exact_mod_cast (by linarith : (r : ℝ) ^ 2 ≤ a * b)

/-- If `2 ρ ≤ q μ + q⁻¹ ν` for all `q > 0`, with `μ` and `ν` σ-finite, then
`ρ s ^ 2 ≤ μ s * ν s` for every set `s`. -/
theorem Measure.sq_apply_le_mul_of_forall_two_smul_le [SigmaFinite μ] [SigmaFinite ν]
    (h : ∀ q : ℝ≥0, q ≠ 0 → (2 : ℝ≥0) • ρ ≤ q • μ + q⁻¹ • ν) (s : Set α) :
    ρ s ^ 2 ≤ μ s * ν s := by
  let S := spanningSets (μ + ν)
  have hS (n : ℕ) : ρ (s ∩ S n) ^ 2 ≤ μ s * ν s := by
    have hfin : μ (s ∩ S n) + ν (s ∩ S n) < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top (μ + ν) n)
    have key (q : ℝ≥0) (hq : q ≠ 0) :
        2 * ρ (s ∩ S n) ≤ q * μ (s ∩ S n) + (q⁻¹ : ℝ≥0) * ν (s ∩ S n) := by
      simpa only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_ofNat] using h q hq (s ∩ S n)
    refine le_trans ?_ (mul_le_mul' (measure_mono (μ := μ) (inter_subset_left (t := S n)))
      (measure_mono (μ := ν) (inter_subset_left (t := S n))))
    have hρ : ρ (s ∩ S n) ≠ ∞ := by
      refine ne_top_of_le_ne_top hfin.ne ?_
      calc ρ (s ∩ S n) ≤ 2 * ρ (s ∩ S n) := le_mul_of_one_le_left' one_le_two
        _ ≤ _ := by simpa using key 1 one_ne_zero
    generalize ρ (s ∩ S n) = r at *
    generalize μ (s ∩ S n) = a at *
    generalize ν (s ∩ S n) = b at *
    lift r to ℝ≥0 using hρ
    lift a to ℝ≥0 using (ENNReal.add_lt_top.1 hfin).1.ne
    lift b to ℝ≥0 using (ENNReal.add_lt_top.1 hfin).2.ne
    exact_mod_cast sq_le_mul_of_forall_two_mul_le fun q hq ↦ mod_cast key q hq
  have hmono : Monotone fun n ↦ s ∩ S n :=
    fun m n hmn ↦ inter_subset_inter_right s (monotone_spanningSets (μ + ν) hmn)
  have hlim := tendsto_measure_iUnion_atTop (μ := ρ) hmono
  rw [← inter_iUnion, iUnion_spanningSets, inter_univ] at hlim
  exact le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hlim) hS

/-- The inequality `sq_lintegral_mul_le_of_forall_sq_apply_le` for simple functions. -/
private theorem sq_lintegral_simpleFunc_mul_le
    (h : ∀ s, MeasurableSet s → ρ s ^ 2 ≤ μ s * ν s) (F G : SimpleFunc α ℝ≥0∞) :
    (∫⁻ x, F x * G x ∂ρ) ^ 2 ≤ (∫⁻ x, F x ^ 2 ∂μ) * ∫⁻ x, G x ^ 2 ∂ν := by
  have e (m : Measure α) (φ : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) : ∫⁻ x, φ (F x, G x) ∂m =
      ∑ c ∈ (F.pair G).range, φ c * m (F.pair G ⁻¹' {c}) := by
    rw [← SimpleFunc.map_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
    rfl
  rw [e ρ fun c ↦ c.1 * c.2, e μ fun c ↦ c.1 ^ 2, e ν fun c ↦ c.2 ^ 2]
  refine ENNReal.sum_sq_le_sum_mul_sum_of_sq_le_mul _ fun c _ ↦ ?_
  calc (c.1 * c.2 * ρ (F.pair G ⁻¹' {c})) ^ 2
      = c.1 ^ 2 * c.2 ^ 2 * ρ (F.pair G ⁻¹' {c}) ^ 2 := by ring
    _ ≤ c.1 ^ 2 * c.2 ^ 2 * (μ (F.pair G ⁻¹' {c}) * ν (F.pair G ⁻¹' {c})) := by
      gcongr; exact h _ (SimpleFunc.measurableSet_fiber _ _)
    _ = _ := by ring

/-- **Cauchy–Schwarz inequality for three measures.** If `ρ s ^ 2 ≤ μ s * ν s` for every measurable
set `s`, then `(∫⁻ x, H x * K x ∂ρ) ^ 2 ≤ (∫⁻ x, H x ^ 2 ∂μ) * ∫⁻ x, K x ^ 2 ∂ν`. -/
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
      refine le_antisymm (iSup_le fun n ↦ mul_le_mul' (hle hH n x) (hle hK n x)) ?_
      rw [← SimpleFunc.iSup_eapprox_apply hH, ← SimpleFunc.iSup_eapprox_apply hK, ENNReal.iSup_mul]
      refine iSup_le fun m ↦ (ENNReal.mul_iSup _ _).trans_le (iSup_le fun n ↦ ?_)
      exact (mul_le_mul' (SimpleFunc.monotone_eapprox H (le_max_left m n) x)
        (SimpleFunc.monotone_eapprox K (le_max_right m n) x)).trans
          (le_iSup (fun n ↦ SimpleFunc.eapprox H n x * SimpleFunc.eapprox K n x) (max m n))
    exact hsup ▸ tendsto_atTop_iSup (hmono x)
  refine le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hlim) fun n ↦
    (sq_lintegral_simpleFunc_mul_le h _ _).trans ?_
  gcongr with x x
  · exact hle hH n x
  · exact hle hK n x

end MeasureTheory
