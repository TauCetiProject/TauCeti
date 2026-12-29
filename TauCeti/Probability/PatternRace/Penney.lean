/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PatternRace.ConwayReply
public import TauCeti.Probability.PatternRace.Winner
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.PatternRace.TwoPatterns

/-!
# Penney's game

Two players choose different binary words of the same length `m`, and a fair coin is tossed until
one of the words appears; its owner wins. The second player, who knows the word `A` of the first,
can answer with Conway's reply `conwayReply A = ā₂ a₁ a₂ … a_{m-1}`. For `m ≥ 3` this reply comes
before `A` with probability greater than `1/2`, so the game favours the second player and no word
beats all the others. For `m = 3` Conway's reply is the unique best reply, and it wins with
probability `7/8`, `3/4` or `2/3`.

The race between `A` and `B` is run by the family `![A, B] : Fin 2 → List Bool` from the empty
history, so `firstWins ![A, B] [] X 1` is the event that `B` comes first. The fair coin is the
uniform law `uniformOn Set.univ` on `Bool`, with `true` read as heads.

## Main statements

* `TauCeti.Probability.PatternRace.penney_nontransitive`: Conway's reply to a word of length at
  least three comes first with probability greater than `1/2`.
* `TauCeti.Probability.PatternRace.exists_measureReal_firstWins_lt_half`: against some
  other word of the same length, a word of length at least three comes first with probability less
  than `1/2`.
* `TauCeti.Probability.PatternRace.penney_length_three`: for words of length three, Conway's reply
  is the unique best reply, with its winning probability.
* `TauCeti.Probability.PatternRace.penney_cycle_length_three`: the words `HHT`, `THH`, `TTH` and
  `HTT` form a cycle in which each word is beaten by the next.

## References

* J. B. Miller, *Penney's game odds from no-arbitrage*, arXiv:1904.09888v3 (31 May 2026),
  https://arxiv.org/abs/1904.09888v3, §1 and §2 (Penney's game with words of length three and the
  second player's advantage).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability.PatternRace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool} {A B : List Bool}

/-- **Penney's game is nontransitive.** For a fair coin and a binary word `A` of length at least
three, Conway's reply to `A` comes before `A` with probability greater than `1/2`. -/
theorem penney_nontransitive (hX : IsIIDLetters P X (uniformOn Set.univ)) (hA : 3 ≤ A.length) :
    1 / 2 < P.real (firstWins ![A, conwayReply A] [] X 1) := by
  have hlen := (length_conwayReply (A := A) (List.ne_nil_of_length_pos (by omega))).symm
  have hne := (conwayReply_ne_self (A := A) (by omega)).symm
  have hD := correlation_add_correlation_lt_of_length_eq hlen hne
  rw [measureReal_firstWins_pair_one_of_length_eq hX hlen hne,
    div_lt_div_iff₀ two_pos (by linarith)]
  linarith [conwayReply_margin A hA, pow_pos (two_pos (α := ℝ)) (A.length - 3)]

/-- For a fair coin, no binary word of length at least three beats every other: against some other
word of the same length, it comes first with probability less than `1/2`. -/
theorem exists_measureReal_firstWins_lt_half (hX : IsIIDLetters P X (uniformOn Set.univ))
    (hA : 3 ≤ A.length) :
    ∃ B : List Bool, B.length = A.length ∧ B ≠ A ∧
      P.real (firstWins ![A, B] [] X 0) < 1 / 2 := by
  have hlen := length_conwayReply (A := A) (List.ne_nil_of_length_pos (by omega))
  have hne := conwayReply_ne_self (A := A) (by omega)
  refine ⟨conwayReply A, hlen, hne, ?_⟩
  have hsum := sum_measureReal_firstWins_eq_one (A := ![A, conwayReply A]) (h := []) (j := 0) hX
    (fun a _ ↦ uniformOn_univ_real_singleton_pos a) (by
      simp only [Pairwise, Fin.forall_fin_two]
      simpa using And.intro (fun h : A <:+ conwayReply A ↦ hne (h.eq_of_length hlen.symm).symm)
        (fun h : conwayReply A <:+ A ↦ hne (h.eq_of_length hlen)))
  rw [Fin.sum_univ_two] at hsum
  linarith [penney_nontransitive hX hA]

/-- The comparison of winning probabilities behind `penney_length_three`, cleared of denominators:
if `A` has length three and `R` is Conway's reply to it, then
`(AA - AB) * (AA + RR - AR - RA) < (AA - AR) * (AA + BB - AB - BA)` for every other word `B` of
length three. -/
private theorem correlation_sub_mul_lt_of_length_three (a b c a' b' c' : Bool)
    (hBA : [a', b', c'] ≠ [a, b, c]) (hBR : [a', b', c'] ≠ [!b, a, b]) :
    let C := correlation (uniformOn (Set.univ : Set Bool))
    let A := [a, b, c]
    let B := [a', b', c']
    let R := [!b, a, b]
    (C A A - C A B) * (C A A + C R R - C A R - C R A) <
      (C A A - C A R) * (C A A + C B B - C A B - C B A) := by
  simp only [correlation_uniformOn_univ]
  norm_cast
  revert a b c a' b' c'
  decide

/-- **Penney's game with words of length three.** For a fair coin, Conway's reply to a binary word
`A` of length three is the unique best reply among the words of length three. It comes before `A`
with probability `7/8` if `A` is `HHH` or `TTT`, `3/4` if `A` is `HHT` or `TTH`, and `2/3`
otherwise. -/
theorem penney_length_three (hX : IsIIDLetters P X (uniformOn Set.univ)) (hA : A.length = 3) :
    (∀ B : List Bool, B.length = 3 → B ≠ A → B ≠ conwayReply A →
        P.real (firstWins ![A, B] [] X 1) < P.real (firstWins ![A, conwayReply A] [] X 1)) ∧
      P.real (firstWins ![A, conwayReply A] [] X 1) =
        if A = [true, true, true] ∨ A = [false, false, false] then 7 / 8
        else if A = [true, true, false] ∨ A = [false, false, true] then 3 / 4
        else 2 / 3 := by
  have hlen := (length_conwayReply (A := A) (List.ne_nil_of_length_pos (by omega))).symm
  have hne := (conwayReply_ne_self (A := A) (by omega)).symm
  have hR := correlation_add_correlation_lt_of_length_eq hlen hne
  have hqR := measureReal_firstWins_pair_one_of_length_eq hX hlen hne
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hA
  constructor
  · intro B hB hBA hBR
    have hD := correlation_add_correlation_lt_of_length_eq (hA.trans hB.symm) hBA.symm
    rw [measureReal_firstWins_pair_one_of_length_eq hX (hA.trans hB.symm) hBA.symm, hqR,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    obtain ⟨a', b', c', rfl⟩ := List.length_eq_three.1 hB
    simpa using correlation_sub_mul_lt_of_length_three a b c a' b' c' hBA (by simpa using hBR)
  · rw [hqR]
    simp only [conwayReply_cons_cons, List.dropLast_cons_cons, List.dropLast_singleton,
      correlation_uniformOn_univ]
    cases a <;> cases b <;> cases c <;> norm_num [Finset.sum_Icc_succ_top, List.rtake]

/-- **A cycle in Penney's game.** For a fair coin, `THH` beats `HHT` with probability `3/4`, `TTH`
beats `THH` with probability `2/3`, `HTT` beats `TTH` with probability `3/4`, and `HHT` beats `HTT`
with probability `2/3`. So each of the four words is beaten by the next one around the cycle. -/
theorem penney_cycle_length_three (hX : IsIIDLetters P X (uniformOn Set.univ)) :
    P.real (firstWins ![[true, true, false], [false, true, true]] [] X 1) = 3 / 4 ∧
      P.real (firstWins ![[false, true, true], [false, false, true]] [] X 1) = 2 / 3 ∧
      P.real (firstWins ![[false, false, true], [true, false, false]] [] X 1) = 3 / 4 ∧
      P.real (firstWins ![[true, false, false], [true, true, false]] [] X 1) = 2 / 3 := by
  have h (a b c : Bool) := (penney_length_three hX (A := [a, b, c]) rfl).2
  exact ⟨by simpa using h true true false, by simpa using h false true true,
    by simpa using h false false true, by simpa using h true false false⟩

end TauCeti.Probability.PatternRace
