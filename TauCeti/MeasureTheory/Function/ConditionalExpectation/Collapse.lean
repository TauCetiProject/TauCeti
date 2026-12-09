/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.MeasurableSpace.Collapse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional expectation with respect to a collapsed set

For a measurable set `s`, the σ-algebra `m.collapse s` keeps every measurable subset of `sᶜ`
but sees `s` only as a whole. This file shows that the trimmed measure stays σ-finite when `s`
has finite measure. If moreover `s` has positive measure, conditioning on `m.collapse s` replaces
an integrable function on `s` by its average over `s`, while off `s` it leaves the function
unchanged almost everywhere.

## Main declarations

* `MeasureTheory.sigmaFinite_trim_collapse`: if `μ` is σ-finite and `μ s < ∞`, then `μ` trimmed
  to `m.collapse s` is σ-finite.
* `MeasureTheory.measure_ne_top_of_sigmaFinite_trim_collapse`: conversely, if the trimmed measure
  is σ-finite, then `μ s < ∞`.
* `MeasureTheory.condExp_collapse_of_mem`: if `s` is measurable with positive measure and `μ`
  trimmed to `m.collapse s` is σ-finite, then on `s` the conditional expectation of an integrable
  function with respect to `m.collapse s` is its average over `s`.
* `MeasureTheory.condExp_collapse_ae_eq_restrict_compl`: under the same σ-finiteness assumption,
  for measurable `s` the conditional expectation of an integrable function agrees with it almost
  everywhere on `sᶜ`.
-/

public section

open Filter Set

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
  rw [setAverage_eq, ← setIntegral_condExp (m.collapse_le s) hf
      (MeasurableSpace.measurableSet_collapse_self hs), ← setAverage_eq,
    setAverage_congr_fun hs (Eventually.of_forall hconst), setAverage_const hμs hμs']

/-- Off a measurable set `s`, conditioning an integrable `f` on the σ-algebra collapsing `s`
changes nothing: if `μ` trimmed to `m.collapse s` is σ-finite, then the conditional expectation of
`f` with respect to `m.collapse s` agrees with `f` almost everywhere on `sᶜ`. -/
theorem condExp_collapse_ae_eq_restrict_compl [SigmaFinite (μ.trim (m.collapse_le s))]
    (hs : MeasurableSet s) (hf : Integrable f μ) : μ[f | m.collapse s] =ᵐ[μ.restrict sᶜ] f := by
  -- `σ`-finiteness of `μ` itself, needed to condition on `m`.
  have : SigmaFinite (μ.trim (le_refl m)) := sigmaFiniteTrim_mono le_rfl (m.collapse_le s)
  -- On `sᶜ` the two σ-algebras `m.collapse s` and `m` have the same measurable sets.
  have heq (t : Set Ω) : MeasurableSet[m.collapse s] (sᶜ ∩ t) ↔ MeasurableSet[m] (sᶜ ∩ t) :=
    ⟨fun ht => (MeasurableSpace.measurableSet_collapse_iff.1 ht).1, fun ht =>
      MeasurableSpace.measurableSet_collapse_of_disjoint ht
        (disjoint_compl_left.mono_left inter_subset_left)⟩
  refine (condExp_ae_eq_restrict_of_measurableSpace_eq_on (m.collapse_le s) le_rfl
    (MeasurableSpace.measurableSet_collapse_of_disjoint hs.compl disjoint_compl_left) heq).trans ?_
  exact ae_restrict_of_ae (condExp_of_aestronglyMeasurable' le_rfl hf.1 hf)

end MeasureTheory
