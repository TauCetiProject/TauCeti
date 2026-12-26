/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RiffleShuffle.Separation
import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.RiffleShuffle.BayerDiaconis

/-!
# Examples for riffle shuffles

One `2`-shuffle of two cards gives the transposition the mass `1 / 4` and the identity the mass
`3 / 4`. Its separation distance from the uniform law is therefore `1 / 2`, and half of Mathlib's
total variation distance is `1 / 4`, while the bound `n (n - 1) / (2 q)` is `1 / 2`.

For a deck of `52` cards, the separation distance of repeated `2`-shuffles from the uniform law lies
between `0.47` and `0.48` after eleven shuffles and between `0.27` and `0.28` after twelve, while
the bound `n (n - 1) / (2 q ^ k)` for the total variation distance still exceeds `0.64` after
eleven.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset

namespace TauCeti.Examples.RiffleShuffle

section TwoCards

variable {_ : MeasurableSpace (Equiv.Perm (Fin 2))} [MeasurableSingletonClass (Equiv.Perm (Fin 2))]

/-- The separation distance of one `2`-shuffle of two cards is `1 / 2`. -/
example (x : Equiv.Perm (Fin 2)) :
    (Measure.multiplicativeWalk (riffleShuffle 2 2)).sepDist (uniformOn Set.univ) x 1 = 1 / 2 := by
  rw [sepDist_multiplicativeWalk_riffleShuffle two_ne_zero]
  norm_num [prod_range_succ]

/-- Half the total variation distance from one `2`-shuffle of two cards to the uniform law is
`1 / 4`. -/
example : tvDist (riffleShuffle 2 2) (uniformOn Set.univ) / 2 = 1 / 4 := by
  have h1 : #(descentSet ⇑(1 : Equiv.Perm (Fin 2))⁻¹) = 0 := by
    rw [Equiv.Perm.card_descentSet, inv_one, Equiv.Perm.descentCount_one]
  have h2 : #(descentSet ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹) = 1 := by
    rw [Equiv.Perm.card_descentSet, Equiv.Perm.descentCount_succ]
    decide
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, huniv, sum_pair (by decide)]
  simp only [riffleShuffle_real_singleton, uniformOn_univ_real_singleton, h1, h2,
    Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.choose]

end TwoCards

section FiftyTwoCards

variable {_ : MeasurableSpace (Equiv.Perm (Fin 52))}
  [MeasurableSingletonClass (Equiv.Perm (Fin 52))] (x : Equiv.Perm (Fin 52))

/-- After eleven `2`-shuffles of `52` cards, the separation distance lies between `0.47` and
`0.48`. -/
example : (Measure.multiplicativeWalk (riffleShuffle 2 52)).sepDist (uniformOn Set.univ) x 11 ∈
    Set.Ioo (0.47 : ℝ) 0.48 := by
  rw [sepDist_multiplicativeWalk_riffleShuffle two_ne_zero]
  norm_num [prod_range_succ]

/-- After twelve `2`-shuffles of `52` cards, the separation distance lies between `0.27` and
`0.28`. -/
example : (Measure.multiplicativeWalk (riffleShuffle 2 52)).sepDist (uniformOn Set.univ) x 12 ∈
    Set.Ioo (0.27 : ℝ) 0.28 := by
  rw [sepDist_multiplicativeWalk_riffleShuffle two_ne_zero]
  norm_num [prod_range_succ]

/-- For eleven `2`-shuffles of `52` cards, the bound for the total variation distance exceeds
`0.64`. -/
example : (0.64 : ℝ) < (52 : ℕ) * ((52 : ℕ) - 1) / (2 * (2 : ℕ) ^ 11) := by norm_num

end FiftyTwoCards

end TauCeti.Examples.RiffleShuffle
