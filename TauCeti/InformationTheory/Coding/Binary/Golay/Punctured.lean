/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
public import TauCeti.InformationTheory.Coding.ParityExtension
public import TauCeti.InformationTheory.Hamming.SpherePacking

/-!
# The binary Golay code of length twenty-three

Deleting one coordinate from the extended binary Golay code leaves the binary Golay code with
parameters `[23, 12, 7]`. The dimension is unchanged because the extended code has minimum
distance eight, and the minimum distance drops by exactly one because every coordinate is met
by an octad, whose restriction is then a codeword of weight seven.

All weights of the extended code are even, so restoring the parity coordinate recovers it: the
parity extension of a punctured Golay code is the extended Golay code with its coordinates
relabelled, hence permutation equivalent to it. This is the exact sense in which the length-23
code determines the length-24 one.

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

/-- Every punctured binary Golay code of length twenty-three is perfect of radius three. -/
@[simp]
theorem isPerfect_punctureAt_code :
    IsPerfect (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)) 3 := by
  have hsep : ∀ x ∈ (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)),
      ∀ y ∈ (punctureAt code i : Set (({i}ᶜ : Set (Fin 24)) → ZMod 2)),
        x ≠ y → 2 * 3 < hammingDist x y := by
    intro x hx y hy hxy
    have hd := Set.hammingMinDist_le hx hy hxy
    rw [hammingMinDist_punctureAt_code] at hd
    omega
  rw [← natCard_mul_hammingBallVolume_eq_iff _ 3 hsep, SetLike.coe_sort_coe,
    natCard_punctureAt_code, Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique,
    Nat.card_zmod]
  simp only [Nat.hammingBallVolume_def]
  decide

/-! ### Checks -/

/-- The extended binary Golay code of length `24` is not perfect of radius `3`:
`4096 · V_2(24, 3) = 4096 · 2325 < 2^24`. -/
example : ¬ IsPerfect (code : Set (Fin 24 → ZMod 2)) 3 := by
  intro h
  have heq := h.natCard_mul_hammingBallVolume_eq
  rw [SetLike.coe_sort_coe, natCard_code, Fintype.card_fin, Nat.card_zmod] at heq
  simp only [Nat.hammingBallVolume_def] at heq
  exact absurd heq (by decide)

end TauCeti.BinaryGolay
