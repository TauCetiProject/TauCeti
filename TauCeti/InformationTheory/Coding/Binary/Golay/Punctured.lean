/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Hamming.Basic
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
public import TauCeti.InformationTheory.Coding.ParityExtension
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.InformationTheory.Hamming.Ball

/-!
# The binary Golay code of length twenty-three

Deleting one coordinate from the extended binary Golay code leaves the binary Golay code with
parameters `[23, 12, 7]`. The dimension is unchanged because the extended code has minimum
distance eight, and the minimum distance drops by exactly one because every coordinate is met
by an octad, whose restriction is then a codeword of weight seven.

All weights of the extended code are even, so restoring the parity coordinate recovers it: the
parity extension of a punctured Golay code is the extended Golay code with its coordinates
relabelled, hence permutation equivalent to it. This is the exact sense in which the length-23
code determines the length-24 one. The punctured code is perfect of radius three: every word of
length twenty-three lies within distance three of exactly one codeword
(`isPerfect_punctureAt_code`, `isPerfectSet_punctureAt_code`).

The conventions are those of Huffman and Pless, *Fundamentals of Error-Correcting Codes*,
§1.5 and Chapter 9.
-/

public section

namespace TauCeti.BinaryGolay

variable (i : Fin 24)

/-- A punctured binary Golay code has dimension twelve. -/
@[simp]
theorem finrank_punctureAt_code :
    Module.finrank (ZMod 2) (punctureAt code i) = 12 := by
  rw [finrank_punctureAt_eq code i (by rw [hammingMinDist_code]; norm_num), finrank_code]

/-- A punctured binary Golay code has 4096 words. -/
@[simp↓]
theorem natCard_punctureAt_code : Nat.card (punctureAt code i) = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_punctureAt_code]
  norm_num [Nat.card_eq_fintype_card]

/-- A punctured binary Golay code has minimum distance seven. -/
@[simp]
theorem hammingMinDist_punctureAt_code :
    Set.hammingMinDist (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) = 7 := by
  obtain ⟨x, hx, hxw, hxi⟩ := exists_mem_code_hammingNorm_eq_eight_and_apply_ne_zero i
  have h := hammingMinDist_punctureAt_add_one_eq code i
    (by rw [hammingMinDist_code]; norm_num) hx (by simpa [hammingMinDist_code] using hxw) hxi
  rw [hammingMinDist_code] at h
  omega

/-- A punctured binary Golay code has parameters `[23, 12, 7]`: length twenty-three,
dimension twelve, and minimum distance seven. -/
theorem parameters_punctureAt_code :
    (Fintype.card ({i}ᶜ : Set (Fin 24)), Module.finrank (ZMod 2) (punctureAt code i),
      Set.hammingMinDist (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2))) =
        (23, 12, 7) := by
  rw [Fintype.card_compl_set, finrank_punctureAt_code, hammingMinDist_punctureAt_code]
  simp

/-- The punctured binary Golay code is a perfect code of radius three: every word of length
twenty-three lies within Hamming distance three of exactly one codeword. -/
theorem isPerfect_punctureAt_code :
    ∀ y : ({i}ᶜ : Set (Fin 24)) → ZMod 2,
      ∃! c, c ∈ (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) ∧
        hammingDist y c ≤ 3 := by
  classical
  set C : Finset (({i}ᶜ : Set (Fin 24)) → ZMod 2) :=
    (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).toFinset with hCdef
  have hmem (x) : x ∈ C ↔ x ∈ (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) :=
    Set.mem_toFinset
  have hcardC : C.card = 4096 := by
    rw [hCdef, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact natCard_punctureAt_code i
  have hlen : Fintype.card ({i}ᶜ : Set (Fin 24)) = 23 := by
    rw [Fintype.card_compl_set]; simp
  -- Two codewords within distance three of `y` are at distance at most six, hence equal.
  have hle (y) : (C.filter fun c ↦ hammingDist y c ≤ 3).card ≤ 1 := by
    refine Finset.card_le_one.2 fun c hc c' hc' ↦ by_contra fun hne ↦ ?_
    rw [Finset.mem_filter, hmem] at hc hc'
    have h7 := Set.hammingMinDist_le hc.1 hc'.1 hne
    rw [hammingMinDist_punctureAt_code] at h7
    have := hammingDist_triangle_left c c' y
    omega
  -- The balls about the codewords have `4096 * 2048 = 2 ^ 23` words in total.
  have hball (c : ({i}ᶜ : Set (Fin 24)) → ZMod 2) :
      (Finset.univ.filter fun y ↦ hammingDist y c ≤ 3).card = 2048 := by
    simp_rw [hammingDist_comm _ c]
    rw [card_hammingBall, hlen, ZMod.card, Nat.hammingBallVolume_def]
    decide
  have hsum : ∑ y, (C.filter fun c ↦ hammingDist y c ≤ 3).card =
      ∑ _y : ({i}ᶜ : Set (Fin 24)) → ZMod 2, 1 := by
    refine (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      fun y c ↦ hammingDist y c ≤ 3).trans ?_
    simp only [Finset.bipartiteBelow, hball, Finset.sum_const, hcardC, Finset.card_univ,
      Fintype.card_fun, hlen, ZMod.card]
    norm_num
  intro y
  have hone := (Finset.sum_eq_sum_iff_of_le fun y _ ↦ hle y).1 hsum y (Finset.mem_univ y)
  simpa only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter, hmem] using hone

/-- The punctured binary Golay code is a `{0, 1, 2, 3}`-perfect set of the binary Hamming
scheme. -/
theorem isPerfectSet_punctureAt_code :
    IsPerfectSet hammingRel {k | (k : ℕ) ≤ 3}
      ((punctureAt code i :
        Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).toFinite.toFinset) := by
  classical
  rw [isPerfectSet_hammingRel_iff]
  intro y
  simpa only [Set.Finite.mem_toFinset] using isPerfect_punctureAt_code i y

/-- Restoring the parity coordinate to a punctured binary Golay code gives back the extended
binary Golay code, with the deleted coordinate reinstated at `none`. -/
@[simp]
theorem parityExtension_punctureAt_code :
    parityExtension (punctureAt code i) = reindex code (Equiv.optionSubtypeNe i) :=
  parityExtension_punctureAt code i code_le_singleParityCheckCode

/-- Extending a punctured binary Golay code by its parity coordinate gives a code permutation
equivalent to the extended binary Golay code. -/
theorem isPermutationEquivalent_parityExtension_punctureAt_code :
    IsPermutationEquivalent (parityExtension (punctureAt code i)) code :=
  parityExtension_punctureAt_code i ▸ isPermutationEquivalent_reindex code
    (Equiv.optionSubtypeNe i)

end TauCeti.BinaryGolay
