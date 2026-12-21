/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Hamming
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
  let ι := ({i}ᶜ : Set (Fin 24))
  let C : Set (ι → ZMod 2) := (punctureAt code i : Set (ι → ZMod 2))
  let Cfin : Finset (ι → ZMod 2) := C.toFinset
  let ball : (ι → ZMod 2) → Finset (ι → ZMod 2) := fun c => {y | hammingDist c y ≤ 3}
  have hmem (x : ι → ZMod 2) : x ∈ Cfin ↔ x ∈ C := Set.mem_toFinset
  have hcardC : Cfin.card = 4096 := by
    rw [show Cfin = C.toFinset from rfl, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact natCard_punctureAt_code i
  have hcardι : Fintype.card ι = 23 := by
    change Fintype.card ({i}ᶜ : Set (Fin 24)) = 23; rw [Fintype.card_compl_set]; simp
  have hcardα : Fintype.card (ZMod 2) = 2 := by decide
  have hball (c : ι → ZMod 2) : (ball c).card = 2048 := by
    simp only [ball]; rw [TauCeti.card_hammingBall c 3, hcardι, hcardα, Nat.hammingBallVolume_def]
    decide
  have hdisj : (Cfin : Set (ι → ZMod 2)).PairwiseDisjoint ball := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, hmem] at hx hy
    refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
    have hxz : hammingDist x z ≤ 3 := by simpa [ball] using hzx
    have hyz : hammingDist y z ≤ 3 := by simpa [ball] using hzy
    have hdist : hammingDist x y ≤ 6 := by
      calc hammingDist x y ≤ hammingDist x z + hammingDist z y := hammingDist_triangle x z y
        _ ≤ 3 + 3 := add_le_add hxz (by simpa [hammingDist_comm] using hyz)
        _ = 6 := by norm_num
    have h7 : 7 ≤ hammingDist x y := by
      have hmin : Set.hammingMinDist C = 7 := by
        simpa only [C, ι] using hammingMinDist_punctureAt_code i
      rw [← hmin]; exact Set.hammingMinDist_le (C := C) hx hy hxy
    omega
  have hunion : (Cfin.biUnion ball).card = 4096 * 2048 := by
    rw [Finset.card_biUnion hdisj]; simp [hball, hcardC, Nat.mul_comm]
  have hcard_union : (Cfin.biUnion ball).card =
      (Finset.univ : Finset (ι → ZMod 2)).card := by
    rw [hunion, Finset.card_univ, Fintype.card_fun, hcardι, hcardα]; norm_num
  have heq : Cfin.biUnion ball = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_union.ge
  intro y
  have hy : y ∈ Cfin.biUnion ball := by rw [heq]; exact Finset.mem_univ y
  obtain ⟨c, hc, hcy⟩ := Finset.mem_biUnion.mp hy
  have hcy' : hammingDist y c ≤ 3 := by simpa [ball, hammingDist_comm] using hcy
  refine ⟨c, ⟨(hmem c).mp hc, hcy'⟩, ?_⟩
  rintro c' ⟨hc', hc'y⟩
  by_contra hne
  have hdis := hdisj hc ((hmem c').mpr hc') (Ne.symm hne)
  have hyball : y ∈ ball c := by simpa [ball, hammingDist_comm] using hcy'
  have hyball' : y ∈ ball c' := by simpa [ball, hammingDist_comm] using hc'y
  exact Finset.disjoint_left.mp hdis hyball hyball'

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
