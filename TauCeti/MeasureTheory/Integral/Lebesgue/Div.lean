/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.Normed.Group.InvOneAdd

/-!
# Integrals of ratios of functions with values in `[0, ∞]`

For functions `X` and `Y` with values in `[0, ∞]`, this file considers the integral of `Y / X`, with
the conventions of `ℝ≥0∞` for quotients. The results on zeros and infinities and Fatou's lemma only
assume that the ratios, with their weights if any, are almost everywhere measurable; the functions
themselves need not be. The mean-square bound assumes that the functions and the weights are almost
everywhere measurable.

## Main results

* `AEMeasurable.ae_eq_zero_imp_eq_zero_of_lintegral_div_ne_top`,
  `AEMeasurable.ae_eq_top_imp_eq_top_of_lintegral_div_ne_top`: if `Y / X` is almost everywhere
  measurable and its integral is finite, then almost everywhere `Y` vanishes where `X` does, and `X`
  is infinite where `Y` is.
* `AEMeasurable.ae_eq_zero_imp_eq_zero_and_eq_top_imp_eq_top_of_lintegral_div_mul_ne_top`: if the
  weighted ratio is almost everywhere measurable and its integral is finite, then the same holds
  almost everywhere where the weight is not `0`.
* `AEMeasurable.lintegral_sq_eNorm_toReal_inv_one_add_sub_le`: for a finite measure, if `X` is
  positive and finite almost everywhere and the integrals of the two ratios of `X` and `Y`, with
  almost everywhere measurable weights, are at most the total mass, then `(1 + X)⁻¹` and `(1 + Y)⁻¹`
  are close in mean square when the weights are close to `1`.
* `TauCeti.MeasureTheory.lintegral_liminf_div_limsup_le_liminf_lintegral_div`: Fatou's lemma for the
  ratios `Y i / X i`, along a countably generated filter: the integral of `liminf Y / limsup X` is
  at most the lower limit of the integrals.
* `TauCeti.MeasureTheory.lintegral_div_le_liminf_lintegral_div`: the case where `Y i` and `X i`
  converge almost everywhere.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AEMeasurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ≥0∞}

/-- Let `X` and `Y` be functions with values in `[0, ∞]` such that `Y / X` is almost everywhere
measurable. If `∫⁻ Y / X ∂μ` is finite, then at almost every point `Y` vanishes if `X` does. -/
theorem ae_eq_zero_imp_eq_zero_of_lintegral_div_ne_top
    (hYX : AEMeasurable (fun ω ↦ Y ω / X ω) μ) (h : ∫⁻ ω, Y ω / X ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, X ω = 0 → Y ω = 0 := by
  filter_upwards [ae_lt_top' hYX h] with ω hω hX0
  by_contra hY0
  simp [hX0, ENNReal.div_zero hY0] at hω

/-- Let `X` and `Y` be functions with values in `[0, ∞]` such that `Y / X` is almost everywhere
measurable. If `∫⁻ Y / X ∂μ` is finite, then at almost every point `X` is infinite if `Y` is. -/
theorem ae_eq_top_imp_eq_top_of_lintegral_div_ne_top
    (hYX : AEMeasurable (fun ω ↦ Y ω / X ω) μ) (h : ∫⁻ ω, Y ω / X ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Y ω = ∞ → X ω = ∞ := by
  filter_upwards [ae_lt_top' hYX h] with ω hω hY_top
  by_contra hX_top
  simp [hY_top, ENNReal.top_div_of_ne_top hX_top] at hω

/-- Let `X`, `Y` and `a` be functions with values in `[0, ∞]` such that the weighted ratio
`Y / X * a` is almost everywhere measurable. If `∫⁻ Y / X * a ∂μ` is finite, then at almost every
point where the weight `a` is not `0`, `Y` vanishes if `X` does, and `X` is infinite if `Y` is. -/
theorem ae_eq_zero_imp_eq_zero_and_eq_top_imp_eq_top_of_lintegral_div_mul_ne_top {a : Ω → ℝ≥0∞}
    (hYXa : AEMeasurable (fun ω ↦ Y ω / X ω * a ω) μ) (h : ∫⁻ ω, Y ω / X ω * a ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, a ω ≠ 0 → (X ω = 0 → Y ω = 0) ∧ (Y ω = ∞ → X ω = ∞) := by
  filter_upwards [ae_lt_top' hYXa h] with ω hω ha0
  refine ⟨fun hX0 ↦ ?_, fun hY_top ↦ ?_⟩
  · by_contra hY0
    simp [hX0, ENNReal.div_zero hY0, ENNReal.top_mul ha0] at hω
  · by_contra hX_top
    simp [hY_top, ENNReal.top_div_of_ne_top hX_top, ENNReal.top_mul ha0] at hω

/-- Let `μ` be a finite measure, `X` and `Y` almost everywhere measurable functions, with `X`
positive and finite almost everywhere, and `a` and `b` almost everywhere measurable weights. If
`∫⁻ Y / X * a ∂μ` and `∫⁻ X / Y * b ∂μ` are at most the mass of `μ`, then the integral of the
square of the distance between `(1 + X)⁻¹` and `(1 + Y)⁻¹` is at most the sum of the integrals of
`3 * (1 - a)` and `3 * (1 - b)`. -/
theorem lintegral_sq_eNorm_toReal_inv_one_add_sub_le [IsFiniteMeasure μ] {a b : Ω → ℝ≥0∞}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) (hX_ne : ∀ᵐ ω ∂μ, X ω ≠ 0 ∧ X ω ≠ ∞)
    (hXY : ∫⁻ ω, Y ω / X ω * a ω ∂μ ≤ μ Set.univ)
    (hYX : ∫⁻ ω, X ω / Y ω * b ω ∂μ ≤ μ Set.univ) :
    ∫⁻ ω, ‖(1 + X ω)⁻¹.toReal - (1 + Y ω)⁻¹.toReal‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ ω, 3 * (1 - a ω) ∂μ + ∫⁻ ω, 3 * (1 - b ω) ∂μ := by
  let d (ω : Ω) : ℝ≥0∞ := ‖(1 + X ω)⁻¹.toReal - (1 + Y ω)⁻¹.toReal‖ₑ ^ 2
  have h : 2 * μ Set.univ + ∫⁻ ω, d ω ∂μ ≤ 2 * μ Set.univ +
      (∫⁻ ω, 3 * (1 - a ω) ∂μ + ∫⁻ ω, 3 * (1 - b ω) ∂μ) := by
    calc 2 * μ Set.univ + ∫⁻ ω, d ω ∂μ
        = ∫⁻ ω, 2 + d ω ∂μ := by rw [lintegral_add_left measurable_const, lintegral_const]
      _ ≤ ∫⁻ ω, Y ω / X ω * a ω + X ω / Y ω * b ω + (3 * (1 - a ω) + 3 * (1 - b ω)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hX_ne] with ω hXω
          exact ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le hXω.1 hXω.2 _ _
      _ = ∫⁻ ω, Y ω / X ω * a ω ∂μ + ∫⁻ ω, X ω / Y ω * b ω ∂μ +
            (∫⁻ ω, 3 * (1 - a ω) ∂μ + ∫⁻ ω, 3 * (1 - b ω) ∂μ) := by
          rw [lintegral_add_left' (by fun_prop), lintegral_add_left' (by fun_prop),
            lintegral_add_left' (by fun_prop)]
      _ ≤ _ := by
          rw [two_mul]
          gcongr
  exact (ENNReal.add_le_add_iff_left (by finiteness)).1 h

end AEMeasurable

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Fatou's lemma for ratios**, without convergence. Let `X i` and `Y i` be functions with values
in `[0, ∞]` such that the ratios `Y i / X i` are almost everywhere measurable, for `i` in a type
with a countably generated filter `l`. Then the integral of `liminf Y / limsup X` is at most
`liminf ∫⁻ Y i / X i ∂μ`, where all the limits are along `l`. -/
theorem lintegral_liminf_div_limsup_le_liminf_lintegral_div {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {X Y : ι → Ω → ℝ≥0∞}
    (hYX : ∀ i, AEMeasurable (fun ω ↦ Y i ω / X i ω) μ) :
    ∫⁻ ω, liminf (fun i ↦ Y i ω) l / limsup (fun i ↦ X i ω) l ∂μ
      ≤ liminf (fun i ↦ ∫⁻ ω, Y i ω / X i ω ∂μ) l := by
  refine (lintegral_mono fun ω ↦ ?_).trans (lintegral_liminf_le' hYX)
  rw [div_eq_mul_inv, ENNReal.inv_limsup]
  simpa only [Pi.mul_def, div_eq_mul_inv] using
    ENNReal.le_liminf_mul (f := l) (u := fun i ↦ Y i ω) (v := fun i ↦ (X i ω)⁻¹)

/-- **Fatou's lemma for ratios.** Let `X i` and `Y i` be functions with values in `[0, ∞]` such
that the ratios `Y i / X i` are almost everywhere measurable, for `i` in a type with a countably
generated filter `l`. If, almost everywhere, `Y i` tends to `V` and `X i` tends to `Z` along `l`,
then `∫⁻ V / Z ∂μ ≤ liminf ∫⁻ Y i / X i ∂μ`, where the lower limit is along `l`. -/
theorem lintegral_div_le_liminf_lintegral_div {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {X Y : ι → Ω → ℝ≥0∞} {V Z : Ω → ℝ≥0∞}
    (hYX : ∀ i, AEMeasurable (fun ω ↦ Y i ω / X i ω) μ)
    (hY_lim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ Y i ω) l (𝓝 (V ω)))
    (hXZ : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω))) :
    ∫⁻ ω, V ω / Z ω ∂μ ≤ liminf (fun i ↦ ∫⁻ ω, Y i ω / X i ω ∂μ) l := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  refine le_trans (lintegral_mono_ae ?_)
    (lintegral_liminf_div_limsup_le_liminf_lintegral_div hYX)
  filter_upwards [hY_lim, hXZ] with ω hYω hXω
  rw [hYω.liminf_eq, hXω.limsup_eq]

end TauCeti.MeasureTheory
