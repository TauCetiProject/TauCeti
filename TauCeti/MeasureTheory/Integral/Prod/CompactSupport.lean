/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Iterated integrals of continuous functions with compact support

Let `f : α → β → E` be jointly continuous with compact support, and let `μ` on `α` and `ν` on `β`
be finite on compact sets. Then every section `f x` is `ν`-integrable and the partial integral
`x ↦ ∫ y, f x y ∂ν` is `μ`-integrable. The measures need not be s-finite, so Fubini's theorem for
the product measure does not apply; Mathlib's `integral_integral_swap_of_hasCompactSupport` is the
interchange of the two integrals under the same hypotheses. Integrability of both integrals is what
linearity of an iterated integral needs.

Continuity and compact support of the partial integral itself are
`TauCeti.continuous_integral_of_hasCompactSupport_uncurry` and
`TauCeti.hasCompactSupport_integral_of_hasCompactSupport_uncurry`.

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
theorem _root_.Continuous.integrable_section_of_hasCompactSupport_uncurry [R1Space β]
    (hf : Continuous (uncurry f)) (hfc : HasCompactSupport (uncurry f)) (x : α) :
    Integrable (f x) ν :=
  (hf.comp (.prodMk_right x)).integrable_of_hasCompactSupport <|
    .intro (hfc.image continuous_snd) fun y hy ↦
      image_eq_zero_of_notMem_tsupport (f := uncurry f) fun h ↦ hy ⟨(x, y), h, rfl⟩

/-- Integrating a continuous compactly supported function of `(x, y)` in `y` gives an integrable
function of `x`, for measures that are finite on compact sets. They need not be s-finite. -/
theorem _root_.Continuous.integrable_integral_of_hasCompactSupport_uncurry [R1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    [NormedSpace ℝ E] (hf : Continuous (uncurry f)) (hfc : HasCompactSupport (uncurry f)) :
    Integrable (fun x ↦ ∫ y, f x y ∂ν) μ :=
  (continuous_integral_of_compact_support ν (hfc.image continuous_snd) hf fun x y h ↦
    ⟨(x, y), subset_tsupport _ h, rfl⟩).integrable_of_hasCompactSupport
      (hasCompactSupport_integral_of_hasCompactSupport_uncurry hfc)

end TauCeti
