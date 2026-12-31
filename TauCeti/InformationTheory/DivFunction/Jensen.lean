/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.InformationTheory.DivFunction.RealFun

import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Jensen's inequality for divergence functions

For a divergence function `f`, a probability measure `μ` and an a.e. measurable `g` with values in
`[0, ∞]`, `f (∫⁻ g dμ) ≤ ∫⁻ f ∘ g dμ`. Neither `f` nor `g` has to be finite or integrable: when the
mean of `g` is infinite, either `f ∞ = 0` or `f` grows at least linearly at infinity, and then the
right side is infinite. For finite measures `μ ≪ ν` with `ν ≠ 0`, applied to the density `dμ/dν`,
this bounds the `f`-divergence of `μ` and `ν` from below by a function of the masses of the two
measures. Without `μ ≪ ν`, the density only sees the mass of the absolutely continuous part of `μ`.

## Main statements

* `TauCeti.DivFunction.map_lintegral_le`: Jensen's inequality for a probability measure.
* `TauCeti.DivFunction.map_laverage_le`: Jensen's inequality for averages with respect to a finite
  nonzero measure.

## Provenance

The statements are adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean` by Rémy Degenne and Lorenzo Luccioli, theorems
`DivFunction.map_lintegral_le` and `DivFunction.map_laverage_le`, which assume that the mean of `g`
is finite.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace DivFunction

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f : DivFunction} {g : X → ℝ≥0∞}

/-- **Jensen's inequality** for a divergence function and a probability measure. The mean of `g` may
be infinite. -/
theorem map_lintegral_le [IsProbabilityMeasure μ] (hg : AEMeasurable g μ) :
    f (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f (g x) ∂μ := by
  by_cases hfg : ∫⁻ x, f (g x) ∂μ = ∞
  · simp [hfg]
  by_cases hg_top : ∫⁻ x, g x ∂μ = ∞
  · -- if `f ∞ ≠ 0`, the linear growth of `f` bounds the mean of `g`
    rw [hg_top]
    by_contra! h
    obtain ⟨c, hc, d, hd, hcd⟩ := exists_mul_le_apply_add h.ne_bot
    have hle : ∫⁻ x, c * g x ∂μ ≤ ∫⁻ x, (f (g x) + d) ∂μ := lintegral_mono fun x ↦ hcd (g x)
    rw [lintegral_const_mul'' _ hg, hg_top, ENNReal.mul_top hc] at hle
    simp [hfg, hd] at hle
  -- otherwise each supporting line at a rational point passes under the integral
  have hg_int : Integrable (fun x ↦ (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg hg_top
  rw [← iSup_ennrealOfReal_realFun_add_rightDeriv_mul hg_top]
  refine iSup₂_le fun q hq ↦ ?_
  have hsub_int : Integrable (fun x ↦ f.rightDeriv q * ((g x).toReal - q)) μ :=
    (hg_int.sub (integrable_const _)).const_mul _
  have hline : f.realFun q + f.rightDeriv q * ((∫⁻ x, g x ∂μ).toReal - q)
      = ∫ x, (f.realFun q + f.rightDeriv q * ((g x).toReal - q)) ∂μ := by
    rw [← integral_toReal hg (ae_lt_top' hg hg_top), integral_add (integrable_const _) hsub_int,
      integral_const_mul, integral_sub hg_int (integrable_const _)]
    simp
  rw [hline]
  refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_lt_top' hg hg_top] with x hx
  exact ennrealOfReal_realFun_add_rightDeriv_mul_le hq hx.ne

/-- **Jensen's inequality** for a divergence function and averages with respect to a finite nonzero
measure. The average of `g` may be infinite. -/
theorem map_laverage_le [IsFiniteMeasure μ] [NeZero μ] (hg : AEMeasurable g μ) :
    f (⨍⁻ x, g x ∂μ) ≤ ⨍⁻ x, f (g x) ∂μ := by
  rw [laverage_eq', laverage_eq']
  exact map_lintegral_le (hg.smul_measure _)

end DivFunction

end TauCeti
