/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Codes whose Hamming balls partition the space of words

The Hamming balls of radius `t` about the words of a code `C` with distances more than `2 t` are
disjoint. If moreover `|C| V_q(n, t) = q^n`, that is, if `C` attains the sphere-packing bound, then
the balls cover all words, so `C` is perfect of radius `t`.

## Main results

* `TauCeti.existsUnique_hammingDist_le_of_card_mul_hammingBallVolume_eq`: every word lies within
  distance `t` of exactly one word of such a code.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 1.7.2, p. 21, and
  Definition 1.7.3, p. 22.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **A code attaining the sphere-packing bound is perfect.** If distinct words of `C` are at
Hamming distance more than `2 t` and `|C| V_q(n, t) = q^n`, then every word lies within distance `t`
of exactly one word of `C`. -/
theorem existsUnique_hammingDist_le_of_card_mul_hammingBallVolume_eq {C : Finset (ι → α)} {t : ℕ}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y)
    (hcard : #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t =
      Fintype.card α ^ Fintype.card ι) (y : ι → α) :
    ∃! c, c ∈ C ∧ hammingDist y c ≤ t := by
  classical
  -- Two words of `C` within distance `t` of `y` are at distance at most `2 t`, hence equal.
  have hle (y : ι → α) : #{c ∈ C | hammingDist y c ≤ t} ≤ 1 := by
    refine card_le_one.2 fun c hc c' hc' ↦ by_contra fun hne ↦ ?_
    rw [mem_filter] at hc hc'
    have h := hC c hc.1 c' hc'.1 hne
    have := hammingDist_triangle_left c c' y
    omega
  -- The balls about the words of `C` have `q ^ n` words in total.
  have hball (c : ι → α) : #{y : ι → α | hammingDist y c ≤ t} =
      (Fintype.card α).hammingBallVolume (Fintype.card ι) t := by
    simp_rw [hammingDist_comm _ c]
    exact card_hammingBall c t
  have hsum : ∑ y, #{c ∈ C | hammingDist y c ≤ t} = ∑ _y : ι → α, 1 := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      fun y c ↦ hammingDist y c ≤ t).trans ?_
    simp only [bipartiteBelow, hball, sum_const, card_univ, Fintype.card_fun, smul_eq_mul,
      hcard, mul_one]
  have hone := (sum_eq_sum_iff_of_le fun y _ ↦ hle y).1 hsum y (mem_univ y)
  simpa only [card_eq_one_iff_existsUnique, mem_filter] using hone

end TauCeti
