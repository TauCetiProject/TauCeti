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
import TauCeti.Probability.RiffleShuffle.FixedPoints

/-!
# Examples for riffle shuffles

One `2`-shuffle of two cards gives the identity the mass `C(3, 2) / 4 = 3 / 4` and the
transposition the mass `C(2, 2) / 4 = 1 / 4`, so it has `3 / 4 · 2 = 1 + 1 / 2` fixed points on
average. Two successive `2`-shuffles give the identity the mass `9 / 16 + 1 / 16 = 5 / 8`, which is
the mass `C(5, 2) / 16` that the `4`-shuffle gives it. The separation distance of one `2`-shuffle
of two cards from the uniform law is `1 / 2`, and half of Mathlib's total variation distance is
`1 / 4`, while the bound `n (n - 1) / (2 q)` is `1 / 2`.

The `2`-shuffle of three cards gives the identity the mass `C(4, 3) / 8 = 1 / 2`, each of the four
permutations whose inverse has one descent the mass `C(3, 3) / 8 = 1 / 8`, and the reversal the
mass `C(2, 3) / 8 = 0`. The Bayer–Diaconis formula counts the descents of the inverse `w⁻¹`, not
those of `w`: the permutation `w = [2, 0, 3, 1]` of four cards has two descents, and its inverse
`[1, 3, 0, 2]` has one, so the `2`-shuffle gives it the mass `C(4, 4) / 16 = 1 / 16`, while two
descents would give `C(3, 4) / 16 = 0`.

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

/-- One `2`-shuffle of two cards gives the identity the mass `3 / 4`. -/
example : (riffleShuffle 2 2).real {1} = 3 / 4 := by
  rw [riffleShuffle_real_singleton, inv_one, Equiv.Perm.card_descentSet,
    Equiv.Perm.descentCount_one]
  norm_num [Nat.choose]

/-- One `2`-shuffle of two cards gives the transposition the mass `1 / 4`. -/
example : (riffleShuffle 2 2).real {Equiv.swap 0 1} = 1 / 4 := by
  rw [riffleShuffle_real_singleton, Equiv.Perm.card_descentSet, Equiv.Perm.descentCount_succ,
    show #{i : Fin 1 | (Equiv.swap (0 : Fin 2) 1)⁻¹ i.succ < (Equiv.swap 0 1)⁻¹ i.castSucc} = 1
      by decide]
  norm_num [Nat.choose]

/-- Two successive `2`-shuffles of two cards give the identity the mass `5 / 8`, the mass that the
`4`-shuffle gives it. -/
example [MeasurableMul₂ (Equiv.Perm (Fin 2))] :
    (riffleShuffle 2 2 ∗ₘ riffleShuffle 2 2).real {1} = 5 / 8 := by
  rw [riffleShuffle_mconv, riffleShuffle_real_singleton, inv_one, Equiv.Perm.card_descentSet,
    Equiv.Perm.descentCount_one]
  norm_num [Nat.choose]

/-- One `2`-shuffle of two cards has `3 / 2` fixed points on average. -/
example :
    ∑ w : Equiv.Perm (Fin 2), (riffleShuffle 2 2).real {w} * (#{j | w j = j} : ℝ) = 3 / 2 := by
  rw [sum_riffleShuffle_mul_card_fixed two_ne_zero]
  norm_num [sum_range_succ]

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

section ThreeCards

variable {_ : MeasurableSpace (Equiv.Perm (Fin 3))} [MeasurableSingletonClass (Equiv.Perm (Fin 3))]

/-- One `2`-shuffle of three cards gives the identity the mass `1 / 2`. -/
example : (riffleShuffle 2 3).real {1} = 1 / 2 := by
  rw [riffleShuffle_real_singleton, inv_one, Equiv.Perm.card_descentSet,
    Equiv.Perm.descentCount_one]
  norm_num [Nat.choose]

/-- One `2`-shuffle of three cards gives every permutation other than the identity and the reversal
the mass `1 / 8`: the inverse of each of these four permutations has exactly one descent. -/
example (w : Equiv.Perm (Fin 3)) (h1 : w ≠ 1) (hrev : w ≠ Fin.revPerm) :
    (riffleShuffle 2 3).real {w} = 1 / 8 := by
  have hd : w⁻¹.descentCount = 1 := by
    rw [Equiv.Perm.descentCount_succ]
    revert w
    decide
  rw [riffleShuffle_real_singleton, Equiv.Perm.card_descentSet, hd]
  norm_num [Nat.choose]

/-- One `2`-shuffle of three cards never reverses the deck. -/
example : (riffleShuffle 2 3).real {Fin.revPerm} = 0 := by
  rw [riffleShuffle_real_singleton, Equiv.Perm.card_descentSet, Equiv.Perm.descentCount_succ,
    show #{i : Fin 2 | (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ i.succ <
      (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ i.castSucc} = 2 by decide]
  norm_num [Nat.choose]

end ThreeCards

section FourCards

/-- The arrangement `[2, 0, 3, 1]` of four cards, whose inverse is `[1, 3, 0, 2]`. -/
def perm2031 : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

/-- The arrangement `[2, 0, 3, 1]` has two descents, while its inverse has one. -/
example : perm2031.descentCount = 2 ∧ perm2031⁻¹.descentCount = 1 := by
  simp only [Equiv.Perm.descentCount_succ]
  decide

variable {_ : MeasurableSpace (Equiv.Perm (Fin 4))} [MeasurableSingletonClass (Equiv.Perm (Fin 4))]

/-- One `2`-shuffle of four cards gives the arrangement `[2, 0, 3, 1]` the mass `1 / 16`, which is
governed by the single descent of its inverse. -/
example : (riffleShuffle 2 4).real {perm2031} = 1 / 16 := by
  rw [riffleShuffle_real_singleton, Equiv.Perm.card_descentSet, Equiv.Perm.descentCount_succ,
    show #{i : Fin 3 | perm2031⁻¹ i.succ < perm2031⁻¹ i.castSucc} = 1 by decide]
  norm_num [Nat.choose]

end FourCards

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
