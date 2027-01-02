/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Gluing locally integrable functions across a set

Two functions, locally integrable on `s` up to the closures of a null-measurable set `t` and of
its complement respectively, glue along `t` to a function locally integrable on `s`. Each piece is
cut off to its side by `MeasureTheory.LocallyIntegrableOn.indicator_of_closure`, and the two
integrable pieces are combined by `MeasureTheory.Integrable.piecewise`.

## Main results

* `MeasureTheory.LocallyIntegrableOn.piecewise`: the gluing `t.piecewise f g` is locally
  integrable on `s`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.LocallyIntegrableOn

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : X → ε} {s t : Set X}

/-- Gluing a function locally integrable on `s` up to the closure of a null-measurable set `t`
with one locally integrable on `s` up to the closure of `tᶜ` gives a function locally integrable
on `s`. -/
theorem piecewise [DecidablePred (· ∈ t)]
    (hf : LocallyIntegrableOn f (s ∩ closure t) μ) (hg : LocallyIntegrableOn g (s ∩ closure tᶜ) μ)
    (ht : NullMeasurableSet t μ) : LocallyIntegrableOn (t.piecewise f g) s μ := by
  intro x hx
  obtain ⟨U, hU, hfU⟩ := hf.indicator_of_closure ht x hx
  obtain ⟨V, hV, hgV⟩ := hg.indicator_of_closure ht.compl x hx
  have h₀ : NullMeasurableSet t (μ.restrict (U ∩ V)) := ht.mono Measure.restrict_le_self
  refine ⟨U ∩ V, Filter.inter_mem hU hV, Integrable.piecewise h₀ ?_ ?_⟩
  · rw [IntegrableOn, Measure.restrict_restrict₀ h₀]
    exact ((integrableOn_indicator_iff ht).1 hfU).mono_set
      (inter_subset_inter_right _ inter_subset_left)
  · rw [IntegrableOn, Measure.restrict_restrict₀ h₀.compl]
    exact ((integrableOn_indicator_iff ht.compl).1 hgV).mono_set
      (inter_subset_inter_right _ inter_subset_right)

end MeasureTheory.LocallyIntegrableOn
