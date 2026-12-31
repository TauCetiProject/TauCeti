/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Measure.Real

/-!
# Even extensions in `Lᵖ`

Folding the real line by absolute value extends `Lᵖ` functions from the nonnegative half-line
under a reflection-invariant measure. A finite atom at zero is harmless when the value at zero
has finite extended norm. The case `p = 1` gives integrability on the whole line
from integrability on the positive half-line.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- The even extension of an `Lᵖ` function on the nonnegative half-line is in `Lᵖ` for a
reflection-invariant measure. -/
theorem MemLp.comp_abs {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure ℝ} [μ.IsNegInvariant] {f : ℝ → E} {p : ℝ≥0∞}
    (hf : MemLp f p (μ.restrict (Ici 0))) :
    MemLp (fun x ↦ f |x|) p μ := by
  have hm : MemLp f p (μ.map (|·|)) := by
    rw [Measure.map_abs_eq_restrict_add_restrict, Measure.neg_eq_self]
    apply hf.of_measure_le_smul (c := 2) (by norm_num)
    rw [two_smul]
    exact add_le_add_right (Measure.restrict_mono_set μ Ioi_subset_Ici_self) _
  exact hm.comp_of_map (by fun_prop)

/-- The even extension of an `Lᵖ` function on the positive half-line is in `Lᵖ` for a
reflection-invariant measure with finite mass at zero, provided the value at zero has finite
extended norm. -/
theorem MemLp.comp_abs_of_measure_singleton_ne_top {E : Type*}
    [TopologicalSpace E] [ESeminormedAddMonoid E] {μ : Measure ℝ} [μ.IsNegInvariant]
    {f : ℝ → E} {p : ℝ≥0∞} (hf : MemLp f p (μ.restrict (Ioi 0)))
    (h0 : μ {0} ≠ ∞) (hf0 : ‖f 0‖ₑ ≠ ∞ := by finiteness) :
    MemLp (fun x ↦ f |x|) p μ := by
  apply MemLp.comp_abs
  have hpos : MemLp f p ((μ.restrict (Ici 0)).restrict (Ioi 0)) := by
    rwa [Measure.restrict_restrict_of_subset Ioi_subset_Ici_self]
  have hzero : MemLp f p ((μ.restrict (Ici 0)).restrict (Ioi 0)ᶜ) := by
    rw [compl_Ioi, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici, Icc_self,
      Measure.restrict_singleton]
    exact (memLp_dirac hf0.lt_top).smul_measure h0
  simpa only [piecewise_same] using MemLp.piecewise measurableSet_Ioi.nullMeasurableSet hpos hzero

end MeasureTheory

namespace TauCeti.MeasureTheory

open _root_.MeasureTheory

/-- An even function obtained by composing with absolute value is integrable on the whole real
line whenever the original function is integrable on the positive half-line, for any
reflection-invariant measure with finite mass at zero, provided the value at zero has finite
extended norm. -/
theorem integrable_comp_abs {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {μ : Measure ℝ} [μ.IsNegInvariant] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0) μ)
    (h0 : μ {0} ≠ ∞ := by exact isCompact_singleton.measure_lt_top.ne)
    (hf0 : ‖f 0‖ₑ ≠ ∞ := by finiteness) :
    Integrable (fun x : ℝ => f |x|) μ := by
  exact memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hf).comp_abs_of_measure_singleton_ne_top h0 hf0)

end TauCeti.MeasureTheory
