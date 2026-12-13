/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.Basic

/-!
# One-period markets

The two charged states with opposite unit returns admit no arbitrage when the initial
information is trivial. Positive returns in both states admit arbitrage. A third, null state
with a positive return creates no arbitrage when returns vanish in the charged states.
These examples distinguish start-of-period holdings and almost sure gains from strategies
that know the next return or require nonnegativity at null states.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, §2.2.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Finance

/-- Opposite unit returns on two charged states give no arbitrage if holdings cannot
distinguish the states at time zero. No normalization of the reference measure is needed. -/
theorem noArbitrage_two_point {P : Measure Bool}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)} (hℱ : ℱ 0 = ⊥)
    (hu : P {true} ≠ 0) (hd : P {false} ≠ 0) :
    NoArbitrage P ℱ (fun t ω (_ : Fin 1) ↦
      if t = 0 then 0 else if ω then (1 : ℝ) else -1) 1 := by
  rw [noArbitrage_iff_ae_eq_zero]
  intro H hH hnonneg
  have hm := hH 0
  rw [hℱ, stronglyMeasurable_bot_iff] at hm
  obtain ⟨c, hc⟩ := hm
  have hup := (ae_iff_of_countable.mp hnonneg) true hu
  have hdown := (ae_iff_of_countable.mp hnonneg) false hd
  simp [gains_one, hc] at hup hdown
  have hc0 : c 0 = 0 := by linarith
  exact .of_forall fun ω ↦ by simp [gains_one, hc, hc0]

/-- A unit long position is an arbitrage when the two returns are `1` and `2`.
It is enough that the first state has positive mass. -/
theorem not_noArbitrage_two_point_positive {P : Measure Bool}
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (hu : P {true} ≠ 0) :
    ¬NoArbitrage P ℱ (fun t ω (_ : Fin 1) ↦
      if t = 0 then 0 else if ω then (1 : ℝ) else 2) 1 := by
  intro h
  apply (noArbitrage_def.mp h) (fun _ _ _ ↦ 1) (fun _ ↦ stronglyMeasurable_const)
  rw [isArbitrage_iff]
  refine ⟨Filter.EventuallyEq.rfl, .of_forall ?_, ?_⟩
  · intro ω
    cases ω <;> norm_num [gains_one]
  · exact (pos_iff_ne_zero.mpr hu).trans_le (measure_mono (by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst ω
      norm_num [gains_one]))

/-- Returns `(0, 0, 5)` create no arbitrage when the third state is null.
Holdings may even know the state at time zero. -/
theorem noArbitrage_three_point_null {P : Measure (Fin 3)}
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3))) (hnull : P {2} = 0) :
    NoArbitrage P ℱ (fun t ω (_ : Fin 1) ↦
      if t = 0 then 0 else if ω = 2 then (5 : ℝ) else 0) 1 := by
  apply noArbitrage_of_ae_eq
  intro s hs
  have hs0 : s = 0 := by omega
  subst s
  apply ae_iff_of_countable.mpr
  intro ω hω
  have hne : ω ≠ 2 := by
    rintro rfl
    exact hω hnull
  simp [hne]

end TauCeti.Finance
