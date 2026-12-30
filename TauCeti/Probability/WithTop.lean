/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.HasLaw

/-!
# Laws of random times that may be infinite

A random time that may be infinite, such as a hitting time, is a random variable with values in
`WithTop ι`, for a linear order `ι` such as `ℕ` or `ℝ≥0`. When its law is that of a measure `ρ` on
`ι`, it is almost surely finite (`TauCeti.Probability.ae_ne_top_of_map_eq_map_coe`), and read as an
element of `ι`, with any value at `∞`, it has law `ρ`
(`TauCeti.Probability.hasLaw_untopD_of_map_eq_map_coe`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] {τ : Ω → WithTop ι}
  {ρ : Measure ι}

/-- If a random time `τ` with values in `WithTop ι` has the law of a measure `ρ` on `ι`, then `τ` is
almost surely finite. -/
theorem ae_ne_top_of_map_eq_map_coe (hτ : AEMeasurable τ μ)
    (h : μ.map τ = ρ.map fun x : ι ↦ (x : WithTop ι)) : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
  refine ae_of_ae_map (p := fun t ↦ t ≠ ⊤) hτ ?_
  rw [h]
  exact (ae_map_iff WithTop.measurable_coe.aemeasurable (measurableSet_singleton ⊤).compl).2
    (.of_forall fun _ ↦ WithTop.coe_ne_top)

/-- If a random time `τ` with values in `WithTop ι` has the law of a measure `ρ` on `ι`, then `τ`
read as an element of `ι`, with the value `d` at `τ = ∞`, has law `ρ`. -/
theorem hasLaw_untopD_of_map_eq_map_coe (hτ : AEMeasurable τ μ)
    (h : μ.map τ = ρ.map fun x : ι ↦ (x : WithTop ι)) (d : ι) :
    HasLaw (fun ω ↦ (τ ω).untopD d) ρ μ := by
  refine HasLaw.comp_of_hasLaw_comp (WithTop.measurable_untopD d).aemeasurable
    (hasLaw_map WithTop.measurable_coe.aemeasurable) ⟨hτ, h⟩ ?_
  simpa only [WithTop.untopD_coe] using HasLaw.fun_id

end TauCeti.Probability
