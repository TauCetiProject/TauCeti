/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.Superhedging

/-!
# One-period markets

The two charged states with opposite unit returns admit no arbitrage when the initial
information is trivial. Positive returns in both states admit arbitrage. A third, null state
with a positive return creates no arbitrage when returns vanish in the charged states.
These examples distinguish start-of-period holdings and almost sure gains from strategies
that know the next return or require nonnegativity at null states.

In the trinomial market with returns `(1, 0, -1)` the call `(1, 0, 0)` has the superhedging
prices `[1/2, ∞)`; with returns `1` and `2` on two states every real number is a superhedging
price of every claim.
If the trinomial call can also be exercised initially for `c`, its American superhedging
prices are `[max c (1/2), ∞)`. In particular, the initial rewards `3/5` and `2/5` give
`[3/5, ∞)` and `[1/2, ∞)`, respectively.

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

/-- In the trinomial market with price `1` at time zero, returns `1, 0, -1`, trivial initial
information and charged outer states, the call `(X 1 - 1)⁺ = (1, 0, 0)` has the superhedging
prices `[1/2, ∞)`. -/
theorem superhedgingPrices_trinomial_call {P : Measure (Fin 3)}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3))} (hℱ : ℱ 0 = ⊥)
    (hP₀ : P {0} ≠ 0) (hP₂ : P {2} ≠ 0) :
    superhedgingPrices P ℱ (fun t (ω : Fin 3) (_ : Fin 1) ↦
      if t = 0 then (1 : ℝ) else 1 + ![1, 0, -1] ω) 1 (fun ω ↦ if ω = 0 then 1 else 0) =
      Set.Ici (1 / 2) := by
  ext a
  simp only [Set.mem_Ici]
  constructor
  · -- The outer states force `a + h ≥ 1` and `a - h ≥ 0`.
    intro ha
    obtain ⟨H, hH, hf⟩ := mem_superhedgingPrices_iff.1 ha
    have hm := hH 0
    rw [hℱ, stronglyMeasurable_bot_iff] at hm
    obtain ⟨c, hc⟩ := hm
    have h0 := (ae_iff_of_countable.mp hf) 0 hP₀
    have h2 := (ae_iff_of_countable.mp hf) 2 hP₂
    simp [gains_one, hc] at h0 h2
    linarith
  · -- Holding `1/2` attains `1/2`.
    intro ha
    refine mem_superhedgingPrices_iff.2
      ⟨fun _ _ _ ↦ 1 / 2, fun _ ↦ stronglyMeasurable_const, .of_forall fun ω ↦ ?_⟩
    fin_cases ω <;> simp [gains_one] <;> linarith

/-- In the trinomial market with trivial initial information and charged outer states,
the American claim paying `c` initially and the call `(1, 0, 0)` at time one has superhedging
prices `[max c (1/2), ∞)`, for every real `c`. Initial rewards `3/5` and `2/5` give least
capitals `3/5` and `1/2`, respectively. -/
theorem americanSuperhedgingPrices_trinomial_call {P : Measure (Fin 3)}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3))} (hℱ : ℱ 0 = ⊥)
    (hP₀ : P {0} ≠ 0) (hP₂ : P {2} ≠ 0) (c : ℝ) :
    americanSuperhedgingPrices P ℱ (fun t (ω : Fin 3) (_ : Fin 1) ↦
      if t = 0 then (1 : ℝ) else 1 + ![1, 0, -1] ω) 1
      (fun t ω ↦ if t = 0 then c else if ω = 0 then 1 else 0) =
      Set.Ici (max c (1 / 2)) := by
  rw [americanSuperhedgingPrices_one]
  simp only [Nat.one_ne_zero, ite_false, ite_true]
  rw [superhedgingPrices_trinomial_call hℱ hP₀ hP₂]
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, max_le_iff]
  constructor
  · rintro ⟨hc, hhalf⟩
    exact ⟨(ae_iff_of_countable.mp hc) 0 hP₀, hhalf⟩
  · rintro ⟨hc, hhalf⟩
    exact ⟨.of_forall fun _ ↦ hc, hhalf⟩

/-- With returns `1` and `2` the long position is an arbitrage, and every real number is a
superhedging price of every claim. -/
theorem superhedgingPrices_two_point_positive (P : Measure Bool)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (f : Bool → ℝ) :
    superhedgingPrices P ℱ (fun t ω (_ : Fin 1) ↦
      if t = 0 then 0 else if ω then (1 : ℝ) else 2) 1 f = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  -- A large enough long position covers both states.
  set h := |f true - a| + |f false - a|
  refine mem_superhedgingPrices_iff.2
    ⟨fun _ _ _ ↦ h, fun _ ↦ stronglyMeasurable_const, .of_forall fun ω ↦ ?_⟩
  have h1 := le_abs_self (f true - a)
  have h2 := le_abs_self (f false - a)
  have h3 := abs_nonneg (f true - a)
  have h4 := abs_nonneg (f false - a)
  cases ω <;> simp [gains_one, h] <;> linarith

end TauCeti.Finance
