/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Support

/-!
# Iterated integrals of continuous functions with compact support

This file proves that the sections and the partial integral of a continuous compactly supported
function on a product are integrable for measures that are finite on compact sets. The measures
need not be s-finite, as Mathlib's Fubini theorem for the product measure requires.

* `Continuous.integrable_section_of_hasCompactSupport_uncurry`: the sections are integrable.
* `Continuous.integrable_integral_of_hasCompactSupport_uncurry`: the partial integral is
  integrable.
-/

public section

open Function MeasureTheory Set

namespace TauCeti

variable {α β E : Type*} [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace β]
  [OpensMeasurableSpace β] {ν : Measure β} [IsFiniteMeasureOnCompacts ν] [NormedAddCommGroup E]
  {f : α → β → E}

/-- Every section `f x` of a continuous compactly supported function of `(x, y)` is integrable for
a measure that is finite on compact sets. -/
theorem _root_.Continuous.integrable_section_of_hasCompactSupport_uncurry
    (hf : Continuous (uncurry f)) (hfc : HasCompactSupport (uncurry f)) (x : α) :
    Integrable (f x) ν :=
  (hf.comp (.prodMk_right x)).integrable_of_hasCompactSupport (hfc.comp_prodMk_right x)

/-- Integrating a continuous compactly supported function of `(x, y)` in `y` gives an integrable
function of `x`, for measures that are finite on compact sets. They need not be s-finite. -/
theorem _root_.Continuous.integrable_integral_of_hasCompactSupport_uncurry
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    [NormedSpace ℝ E] (hf : Continuous (uncurry f)) (hfc : HasCompactSupport (uncurry f)) :
    Integrable (fun x ↦ ∫ y, f x y ∂ν) μ :=
  (continuous_integral_of_compact_support ν (hfc.image continuous_snd) hf fun x y h ↦
    ⟨(x, y), subset_tsupport _ h, rfl⟩).integrable_of_support_subset_isCompact
      (hfc.image continuous_fst) fun x hx ↦
        have ⟨y, hy⟩ := exists_ne_zero_of_integral_ne_zero (mem_support.1 hx)
        ⟨(x, y), subset_tsupport _ hy, rfl⟩

end TauCeti
