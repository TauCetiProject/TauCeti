/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMeasure.Intensity

import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.Kernel.Finite

/-!
# S-finiteness of the intensity of a random measure

The intensity measure `B ↦ 𝔼 N(B)` of a random measure `N` can be infinite on every set of positive
mass, even when `N` is almost surely finite on each member of a countable measurable cover.
If the base measure is s-finite, the intensity is then s-finite, so Tonelli's theorem applies.

## Main results

* `AEMeasurable.sFinite_intensity`: the intensity of a random measure on an s-finite
  space is s-finite when the random measure is almost surely finite on each set of some countable
  measurable cover.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X}

/-- **S-finiteness of the intensity.** If countably many measurable sets, on each of which a random
measure `N` on an s-finite space `(Ω, P)` is almost surely finite, cover `X`, then the intensity
measure of `N` is s-finite. The mean masses of these sets may be infinite. -/
theorem _root_.AEMeasurable.sFinite_intensity [SFinite P] (hN : AEMeasurable N P)
    (h : IsCountablySpanning {D | MeasurableSet D ∧ ∀ᵐ ω ∂P, N ω D ≠ ∞}) :
    SFinite (intensity P N) := by
  obtain ⟨A, hA, hAu⟩ := h
  obtain ⟨κ, _, hκ⟩ := TauCeti.ProbabilityTheory.Kernel.exists_isSFiniteKernel_ae_eq hN
    (fun n ↦ (hA n).1) hAu (ae_all_iff.2 fun n ↦ (hA n).2)
  have heq : κ =ᵐ[P] N := hκ
  rw [intensity_congr heq.symm, intensity_def]
  infer_instance

end MeasureTheory.Measure
