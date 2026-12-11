/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.MeasurableSpace.Collapse

/-!
# Conditional expectation with respect to a collapsed set

For a measurable set `s`, the σ-algebra `m.collapse s` keeps every measurable subset of `sᶜ`
but sees `s` only as a whole. This file shows that the trimmed measure stays σ-finite when `s`
has finite measure, and that conditioning on `m.collapse s` replaces an integrable function on
`s` by its average over `s`.

## Main declarations

* `MeasureTheory.sigmaFinite_trim_collapse`: if `μ` is σ-finite and `μ s < ∞`, then `μ` trimmed
  to `m.collapse s` is σ-finite.
* `MeasureTheory.measure_ne_top_of_sigmaFinite_trim_collapse`: conversely, if the trimmed measure
  is σ-finite, then `μ s < ∞`.
* `MeasureTheory.condExp_collapse_of_mem`: on `s`, the conditional expectation of an integrable
  function with respect to `m.collapse s` is its average over `s`.
-/

public section

open Set

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {s : Set Ω}

/-- If `μ` is σ-finite and `s` has finite measure, then `μ` trimmed to the σ-algebra collapsing
`s` is σ-finite. -/
theorem sigmaFinite_trim_collapse [SigmaFinite μ] (hμs : μ s ≠ ⊤) :
    SigmaFinite (μ.trim (m.collapse_le s)) := by
  -- Adjoin a measurable hull of `s` to each spanning set of `μ`.
  set T := toMeasurable μ s
  have hmeas (n : ℕ) : MeasurableSet[m.collapse s] (spanningSets μ n ∪ T) :=
    MeasurableSpace.measurableSet_collapse_of_subset
      ((measurableSet_spanningSets μ n).union (measurableSet_toMeasurable μ s))
      ((subset_toMeasurable μ s).trans subset_union_right)
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ)
    ⟨fun n => spanningSets μ n ∪ T, fun _ => trivial, fun n => ?_,
      eq_univ_of_subset (iUnion_mono fun n => subset_union_left) (iUnion_spanningSets μ)⟩
  rw [trim_measurableSet_eq _ (hmeas n)]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
    ⟨measure_spanningSets_lt_top μ n, (measure_toMeasurable s).symm ▸ hμs.lt_top⟩)

/-- If `μ` trimmed to the σ-algebra collapsing `s` is σ-finite, then `s` has finite measure. -/
theorem measure_ne_top_of_sigmaFinite_trim_collapse
    [SigmaFinite (μ.trim (m.collapse_le s))] : μ s ≠ ⊤ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  set ν := μ.trim (m.collapse_le s)
  set S := spanningSets ν (spanningSetsIndex ν x)
  have hS : MeasurableSet[m.collapse s] S := measurableSet_spanningSets ν _
  -- The spanning set through `x` meets `s`, so it contains `s`.
  have hsS : s ⊆ S := ((MeasurableSpace.measurableSet_collapse_iff.1 hS).2.resolve_right
    (not_disjoint_iff.2 ⟨x, mem_spanningSetsIndex ν x, hx⟩))
  refine ((measure_mono hsS).trans_lt ?_).ne
  rw [← trim_measurableSet_eq (m.collapse_le s) hS]
  exact measure_spanningSets_lt_top ν _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}

/-- **Conditional expectation on a collapsed set.** If `s` is a measurable set of positive
measure and `μ` trimmed to `m.collapse s` is σ-finite, then at every point of `s` the conditional
expectation of an integrable `f` with respect to `m.collapse s` is the average of `f` over `s`. -/
theorem condExp_collapse_of_mem [SigmaFinite (μ.trim (m.collapse_le s))] (hs : MeasurableSet s)
    (hμs : μ s ≠ 0) (hf : Integrable f μ) {x : Ω} (hx : x ∈ s) :
    μ[f | m.collapse s] x = ⨍ y in s, f y ∂μ := by
  have hμs' : μ s ≠ ⊤ := measure_ne_top_of_sigmaFinite_trim_collapse
  -- The conditional expectation is constant on `s`, with the same integral over `s` as `f`.
  have hconst : ∀ y ∈ s, μ[f | m.collapse s] y = μ[f | m.collapse s] x := fun y hy =>
    stronglyMeasurable_condExp.apply_eq_of_collapse hy hx
  have hint : ∫ y in s, f y ∂μ = μ.real s • μ[f | m.collapse s] x := by
    rw [← setIntegral_condExp (m.collapse_le s) hf (MeasurableSpace.measurableSet_collapse_self hs),
      setIntegral_congr_fun hs hconst, setIntegral_const]
  rw [setAverage_eq, hint, inv_smul_smul₀ ((measureReal_ne_zero_iff hμs').2 hμs)]

end MeasureTheory
