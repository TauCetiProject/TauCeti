/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TopToRandom
import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Examples for the top-to-random shuffle

Inserting the top card of a deck of three cards at the last position turns the order `0, 1, 2` into
`1, 2, 0`. For a deck of two cards the two insertions are the identity and the transposition, so one
shuffle gives a uniform order and the separation distance after one step is `0`, while the bound
`n (1 - 1/n) ^ t` is `1`. For the empty deck there is no position to insert at, so the kernel is
zero and the hypothesis `n ≥ 1` of the results cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.TopToRandom

/-- Moving the top card of the deck `0, 1, 2` to the bottom gives the deck `1, 2, 0`. -/
example : ⇑(1 * Fin.cycleRange 2 : Equiv.Perm (Fin 3)) = ![1, 2, 0] := by decide

/-- For a deck of two cards, inserting the top card at the top changes nothing. -/
example : Fin.cycleRange (0 : Fin 2) = 1 := by decide

/-- For a deck of two cards, inserting the top card at the bottom exchanges the cards. -/
example : Fin.cycleRange (1 : Fin 2) = Equiv.swap 0 1 := by decide

section TwoCards

variable {_ : MeasurableSpace (Equiv.Perm (Fin 2))} [MeasurableSingletonClass (Equiv.Perm (Fin 2))]

/-- One top-to-random shuffle puts a deck of two cards in uniform random order. -/
theorem topToRandom_two_apply (σ : Equiv.Perm (Fin 2)) :
    topToRandom 2 σ = uniformOn Set.univ := by
  have h : Function.Bijective fun k : Fin 2 ↦ σ * Fin.cycleRange k :=
    (Equiv.mulLeft σ).bijective.comp (by decide)
  rw [topToRandom_apply]
  exact (Equiv.ofBijective _ h).map_uniformOn_univ

/-- For a deck of two cards, the separation distance after one shuffle is `0`. -/
example (σ : Equiv.Perm (Fin 2)) :
    (topToRandom 2).sepDist (uniformOn Set.univ) σ 1 = 0 := by
  have hpos (g : Equiv.Perm (Fin 2)) :
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin 2)))).real {g} ≠ 0 := by
    rw [measureReal_ne_zero_iff, uniformOn_univ]
    simp
  rw [Kernel.sepDist_def, pow_one, topToRandom_two_apply]
  simp [div_self (hpos _)]

/-- For a deck of two cards, the bound for the separation distance after one shuffle is `1`. -/
example : ((2 : ℕ) : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ)) ^ 1 = 1 := by norm_num

end TwoCards

/-- For the empty deck the kernel is zero, so it is not Markov. -/
example {_ : MeasurableSpace (Equiv.Perm (Fin 0))} [MeasurableSingletonClass (Equiv.Perm (Fin 0))] :
    ¬ IsMarkovKernel (topToRandom 0) := fun h ↦ by
  have h1 := h.isProbabilityMeasure 1
  rw [topToRandom_apply, Set.univ_eq_empty_iff.2 inferInstance, uniformOn_empty_meas,
    Measure.map_zero] at h1
  exact h1.ne_zero _ rfl

end TauCeti.Examples.TopToRandom
