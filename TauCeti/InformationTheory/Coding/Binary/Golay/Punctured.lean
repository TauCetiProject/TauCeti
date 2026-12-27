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
(`existsUnique_hammingDist_le_punctureAt_code`, `isPerfectSet_punctureAt_code`).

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
theorem existsUnique_hammingDist_le_punctureAt_code :
    ∀ y : ({i}ᶜ : Set (Fin 24)) → ZMod 2,
      ∃! c, c ∈ (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) ∧
        hammingDist y c ≤ 3 := by
  classical
  have hlen : Fintype.card ({i}ᶜ : Set (Fin 24)) = 23 := by
    rw [Fintype.card_compl_set]; simp
  have h := existsUnique_hammingDist_le_of_card_mul_hammingBallVolume_eq (t := 3)
    (C := (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).toFinset)
    (fun x hx y hy hxy ↦ by
      -- Distinct codewords are at distance at least seven.
      have h7 := Set.hammingMinDist_le (Set.mem_toFinset.1 hx) (Set.mem_toFinset.1 hy) hxy
      rw [hammingMinDist_punctureAt_code] at h7
      omega)
    (by
      -- The balls have `2048` words, and `4096 * 2048 = 2 ^ 23`.
      have hvol : Nat.hammingBallVolume 2 23 3 = 2048 := by
        rw [Nat.hammingBallVolume_def]
        decide
      -- The carrier set and the submodule have definitionally equal subtypes.
      have hcard : Nat.card (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) = 4096 :=
        natCard_punctureAt_code i
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard, hlen, ZMod.card, hvol]
      norm_num)
  simpa only [Set.mem_toFinset] using h

/-- The punctured binary Golay code is a `{0, 1, 2, 3}`-perfect set of the binary Hamming
scheme. -/
theorem isPerfectSet_punctureAt_code :
    IsPerfectSet hammingRel {k | (k : ℕ) ≤ 3}
      ((punctureAt code i :
        Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)).toFinite.toFinset) := by
  classical
  rw [isPerfectSet_hammingRel_iff]
  intro y
  simpa only [Set.Finite.mem_toFinset] using
    existsUnique_hammingDist_le_punctureAt_code i y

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
