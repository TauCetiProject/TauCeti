/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Positivity of a left-invariant measure from a nontrivial Lᵖ space

If `Lp E p μ` has a nonzero element for some `p ≠ ∞` and `μ` is a left-invariant measure that is
inner regular on sets of finite measure, on a group with continuous left translations, then `μ` is
positive on every nonempty open set.
-/

public section

open TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

/-- A nonzero finite-exponent Lᵖ class for a left-invariant measure inner regular on
finite-measure sets forces every nonempty open set to have positive measure. -/
theorem isOpenPosMeasure_of_ne_zero {G E : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [MeasurableSpace G] [MeasurableConstSMul G G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop] [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Lp E p μ} (hf : f ≠ 0) : μ.IsOpenPosMeasure := by
  obtain ⟨s, hs, hpos, hfin⟩ := ((nontrivial_Lp_iff hp).mp (nontrivial_of_ne _ _ hf)).2
  obtain ⟨K, -, hK, hμK⟩ := hs.exists_lt_isCompact_of_ne_top hfin (pos_iff_ne_zero.mpr hpos)
  exact ⟨fun _ hU hne ↦
    (measure_isOpen_pos_of_smulInvariant_of_compact_ne_zero G hK hμK.ne' hU hne).ne'⟩

end MeasureTheory.Lp
