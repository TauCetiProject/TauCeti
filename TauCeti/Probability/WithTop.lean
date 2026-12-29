/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.HasLaw
import Mathlib.Data.Nat.Cast.WithTop

/-!
# Laws of random times that may be infinite

A random time with values in `ℕ ∪ {∞}`, such as a hitting time, is a random variable with values in
`WithTop ℕ`. When its law is that of a measure `ρ` on `ℕ`, it is almost surely finite, and read as a
natural number, with any value at `∞`, it has law `ρ`
(`TauCeti.Probability.hasLaw_untopD_of_map_eq_map_natCast`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- If a random time `τ` with values in `WithTop ℕ` has the law of a measure `ρ` on `ℕ`, then `τ`
read as a natural number, with the value `d` at `τ = ∞`, has law `ρ`. -/
theorem hasLaw_untopD_of_map_eq_map_natCast {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {τ : Ω → WithTop ℕ} {ρ : Measure ℕ} (hτ : AEMeasurable τ μ)
    (h : μ.map τ = ρ.map (Nat.cast : ℕ → WithTop ℕ)) (d : ℕ) :
    HasLaw (fun ω ↦ (τ ω).untopD d) ρ μ where
  aemeasurable := (WithTop.measurable_untopD d).comp_aemeasurable hτ
  map_eq := by
    have hid : WithTop.untopD d ∘ (Nat.cast : ℕ → WithTop ℕ) = id := by
      funext k
      simp only [Function.comp_apply, Nat.cast_withTop, WithTop.untopD_coe, id_eq]
    have hcomp := AEMeasurable.map_map_of_aemeasurable
      (WithTop.measurable_untopD d).aemeasurable hτ
    rw [Function.comp_def] at hcomp
    rw [← hcomp, h, Measure.map_map (WithTop.measurable_untopD d) (measurable_of_countable _), hid,
      Measure.map_id]

end TauCeti.Probability
