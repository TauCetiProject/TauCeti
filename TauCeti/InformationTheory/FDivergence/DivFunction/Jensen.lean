/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.InformationTheory.FDivergence.DivFunction.Basic
import TauCeti.InformationTheory.FDivergence.DivFunction.RealFun

/-!
# Jensen's inequality for divergence functions

For a divergence function `f`, a probability measure `μ` and an a.e. measurable function `g` with
values in `[0, ∞]`, `f (∫⁻ g dμ) ≤ ∫⁻ f ∘ g dμ`. Mathlib's Jensen inequality is for real-valued
convex functions and integrable `g` and `f ∘ g`. Here `f` may be infinite on part of `[0, ∞)`, and
no integral has to be finite: if `∫⁻ g dμ = ∞`, then either `f ∞ = 0`, or `f` grows at least
linearly and `∫⁻ f ∘ g dμ = ∞`.

This inequality gives the lower bound of an `f`-divergence by the masses of the two measures, and
the data processing inequality.

## Main results

* `TauCeti.DivFunction.map_lintegral_le`: Jensen's inequality for a probability measure.
* `TauCeti.DivFunction.map_laverage_le`: Jensen's inequality for averages with respect to a finite
  nonzero measure.

## Provenance

The statements are those of Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean` by Rémy Degenne and Lorenzo Luccioli, declarations
`DivFunction.map_lintegral_le` and `DivFunction.map_laverage_le`, there for `g` with finite
integral.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DivFunction

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} (f : DivFunction)

/-- **Jensen's inequality** for a divergence function and a probability measure. -/
theorem map_lintegral_le [IsProbabilityMeasure μ] {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    f (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f (g x) ∂μ := by
  rcases eq_or_ne (∫⁻ x, g x ∂μ) ∞ with hg_int | hg_int
  · rw [hg_int]
    rcases eq_or_ne (f ∞) 0 with hf | hf
    · simp [hf]
    obtain ⟨c, d, hc, h⟩ := exists_mul_le_apply_add hf
    have h_int := lintegral_mono (μ := μ) fun x ↦ h (g x)
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, hg_int,
      ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc), lintegral_add_right _ measurable_const] at h_int
    simp_all
  have hg_top : ∀ᵐ x ∂μ, g x < ∞ := ae_lt_top' hg hg_int
  have hg_int' : Integrable (fun x ↦ (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg hg_int
  -- it suffices to bound the values at the mean of the supporting lines, which are means of values
  rw [apply_eq_iSup_rat hg_int, ← integral_toReal hg hg_top]
  refine iSup₂_le fun q hq ↦ ?_
  set l : X → ℝ := fun x ↦ f.realFun q + f.rightDeriv q * ((g x).toReal - q)
  have h_sub : Integrable (fun x ↦ (g x).toReal - (q : ℝ)) μ := hg_int'.sub (integrable_const _)
  have hl : Integrable l μ := (integrable_const _).add (h_sub.const_mul _)
  have hl_eq : f.realFun q + f.rightDeriv q * (∫ x, (g x).toReal ∂μ - q) = ∫ x, l x ∂μ := by
    simp only [l]
    rw [integral_add (integrable_const _) (h_sub.const_mul _),
      integral_const_mul, integral_sub hg_int' (integrable_const _)]
    simp
  calc ENNReal.ofReal (f.realFun q + f.rightDeriv q * (∫ x, (g x).toReal ∂μ - q))
      ≤ ∫⁻ x, ENNReal.ofReal (l x) ∂μ := by
        rw [hl_eq]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hl]
        exact sub_le_self _ ENNReal.toReal_nonneg
    _ ≤ ∫⁻ x, f (g x) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hg_top] with x hx
        exact ofReal_realFun_add_rightDeriv_mul_sub_le hq hx.ne

/-- **Jensen's inequality** for a divergence function and the average with respect to a finite
nonzero measure. The measure must be nonzero: averages for the zero measure are `0`, and `f 0` can
be positive. -/
theorem map_laverage_le [IsFiniteMeasure μ] [NeZero μ] {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    f (⨍⁻ x, g x ∂μ) ≤ ⨍⁻ x, f (g x) ∂μ := by
  rw [laverage_eq', laverage_eq']
  exact f.map_lintegral_le (hg.smul_measure _)

end TauCeti.DivFunction
