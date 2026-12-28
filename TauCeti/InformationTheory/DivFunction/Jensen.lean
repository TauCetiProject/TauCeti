/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.InformationTheory.DivFunction.RealFun

/-!
# Jensen's inequality for divergence functions

For a divergence function `f`, a probability measure `μ` and an a.e. measurable `g` with values in
`[0, ∞]`, `f (∫⁻ g dμ) ≤ ∫⁻ f ∘ g dμ`. Neither `f` nor `g` has to be finite or integrable: when the
mean of `g` is infinite, either `f ∞ = 0` or `f` grows at least linearly at infinity, and then the
right side is infinite. Applied to a density `dμ/dν`, this bounds an `f`-divergence from below by a
function of the masses of the two measures.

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

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

namespace DivFunction

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f : DivFunction} {g : X → ℝ≥0∞}

/-- A divergence function which does not vanish at `∞` grows at least linearly. -/
private lemma exists_mul_le_apply_add (hf : f ∞ ≠ 0) :
    ∃ c ≠ 0, ∃ d ≠ ∞, ∀ y, c * y ≤ f y + d := by
  obtain ⟨x, hx1, hx, hfx⟩ : ∃ x, 1 < x ∧ x ≠ ∞ ∧ f x ≠ 0 := by
    by_contra! h
    refine hf ((isClosed_eq f.continuous continuous_const).closure_subset_iff.2
      (fun x (hx : x ∈ Ioo 1 ∞) ↦ h x hx.1 hx.2.ne) ?_)
    rw [closure_Ioo ENNReal.one_ne_top]
    exact right_mem_Icc.2 le_top
  -- a supporting line which is positive at `x > 1` is nonpositive at `1`, so its slope is positive
  rw [← iSup_ofReal_realFun_add_rightDeriv_mul hx] at hfx
  simp only [ne_eq, ENNReal.iSup_eq_zero, not_forall, ENNReal.ofReal_eq_zero, not_le] at hfx
  obtain ⟨q, hq, hpos⟩ := hfx
  have h1 := realFun_add_rightDeriv_mul_le (y := 1) hq zero_le_one (by simp)
  rw [realFun_one] at h1
  have hx1' : 1 < x.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hx).2 hx1
  have hc : 0 < f.rightDeriv q := by nlinarith
  refine ⟨ENNReal.ofReal (f.rightDeriv q), by simpa using hc,
    ENNReal.ofReal (f.rightDeriv q * q - f.realFun q), ENNReal.ofReal_ne_top, fun y ↦ ?_⟩
  have hclosed : IsClosed {y | ENNReal.ofReal (f.rightDeriv q) * y
      ≤ f y + ENNReal.ofReal (f.rightDeriv q * q - f.realFun q)} :=
    isClosed_le (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top) (by fun_prop)
  have hy_mem : y ∈ closure (Iio ∞) := by
    rw [closure_Iio' ⟨0, mem_Iio.2 ENNReal.zero_lt_top⟩]
    exact mem_Iic.2 le_top
  refine hclosed.closure_subset_iff.2 (fun y hy ↦ ?_) hy_mem
  rw [mem_Iio] at hy
  rw [mem_ofPred_eq]
  calc ENNReal.ofReal (f.rightDeriv q) * y
    _ = ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q)
          + (f.rightDeriv q * q - f.realFun q)) := by
      rw [← ENNReal.ofReal_toReal hy.ne, ← ENNReal.ofReal_mul hc.le,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_add_le.trans
      (add_le_add_left (ofReal_realFun_add_rightDeriv_mul_le hq hy.ne) _)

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
    rw [lintegral_const_mul'' _ hg, hg_top, ENNReal.mul_top hc,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      top_le_iff] at hle
    exact ENNReal.add_ne_top.2 ⟨hfg, hd⟩ hle
  -- otherwise each supporting line at a rational point passes under the integral
  have hfg_meas : AEMeasurable (fun x ↦ f (g x)) μ := f.measurable.comp_aemeasurable hg
  have hg_int : Integrable (fun x ↦ (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg hg_top
  have hsub_int (a b : ℝ) : Integrable (fun x ↦ b * ((g x).toReal - a)) μ :=
    (hg_int.sub (integrable_const a)).const_mul b
  rw [← iSup_ofReal_realFun_add_rightDeriv_mul hg_top]
  refine iSup₂_le fun q hq ↦ ?_
  rw [ENNReal.ofReal_le_iff_le_toReal hfg,
    ← integral_toReal hg (ae_lt_top' hg hg_top),
    ← integral_toReal hfg_meas (ae_lt_top' hfg_meas hfg)]
  calc f.realFun q + f.rightDeriv q * (∫ x, (g x).toReal ∂μ - q)
    _ = ∫ x, (f.realFun q + f.rightDeriv q * ((g x).toReal - q)) ∂μ := by
      rw [integral_add (integrable_const _) (hsub_int _ _),
        integral_const_mul, integral_sub hg_int (integrable_const _)]
      simp
    _ ≤ ∫ x, (f (g x)).toReal ∂μ := by
      refine integral_mono_ae ((integrable_const _).add (hsub_int _ _))
        (integrable_toReal_of_lintegral_ne_top hfg_meas hfg) ?_
      filter_upwards [ae_lt_top' hg hg_top, ae_lt_top' hfg_meas hfg] with x hx hfx
      exact (ENNReal.ofReal_le_iff_le_toReal hfx.ne).1
        (ofReal_realFun_add_rightDeriv_mul_le hq hx.ne)

/-- **Jensen's inequality** for a divergence function and averages with respect to a finite nonzero
measure. The average of `g` may be infinite. -/
theorem map_laverage_le [IsFiniteMeasure μ] [NeZero μ] (hg : AEMeasurable g μ) :
    f (⨍⁻ x, g x ∂μ) ≤ ⨍⁻ x, f (g x) ∂μ := by
  rw [laverage_eq', laverage_eq']
  exact map_lintegral_le (hg.smul_measure _)

end DivFunction

end TauCeti
