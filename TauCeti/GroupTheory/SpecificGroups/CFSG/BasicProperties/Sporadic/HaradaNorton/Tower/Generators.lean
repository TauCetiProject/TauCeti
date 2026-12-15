/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HaradaNorton
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The generators and relators of the presented group of `HN` as words

The Bray--Curtis presentation `TauCeti.Sporadic.hnPresentation` of the Harada--Norton group has
five generators `a`, `b`, `c`, `d`, `t` and nineteen relators. This file names the generators by
an index in `Fin 5` and lists the relators as words, the form in which a ranked coset enumeration
(`TauCeti.RankedCosetEnumeration`) over a subset of the generators takes them.

Unlike the generators of the presentation of `Suz`, those of `HN` are not all involutions, and
the relators contain inverses. A ranked coset enumeration has no inverse letters
of its own, so the words are written in nine letters `TauCeti.Sporadic.hnLetter`: the five
generators and the inverses of `a`, `b`, `c` and `t`. The generator `d` is an involution and needs
no inverse letter. Besides the nineteen relators, the list of words contains the eight products
of a generator and its inverse letter, which let an enumeration relate the two.

## Main definitions

* `TauCeti.Sporadic.hnGen`: the generator of index `i : Fin 5` of the presented group.
* `TauCeti.Sporadic.hnLetter`: the nine letters, generators and inverses of generators.
* `TauCeti.Sporadic.hnRelatorWords`: the relators as words in the nine letters.
* `TauCeti.Sporadic.hnLetterGen`: the generator that a letter denotes or inverts.

## Main results

* `TauCeti.Sporadic.closure_range_hnGen`: the generators generate the presented group.
* `TauCeti.Sporadic.prod_map_hnLetter_eq_one`: each relator word has product one.
* `TauCeti.Sporadic.hnGen_zero_pow_four`, `TauCeti.Sporadic.hnGen_one_pow_seven` and
  `TauCeti.Sporadic.commute_hnGen_zero_sq_hnGen_one`: the relations `a⁴ = 1`, `b⁷ = 1` and
  `a² b = b a²`.
* `TauCeti.Sporadic.closure_hnLetter_image_preimage`: the letters whose generators lie in a set
  generate the same subgroup as these generators.

## References

* J. N. Bray and R. T. Curtis, *Monomial modular representations and symmetric generation of the
  Harada--Norton group*, J. Algebra **268** (2003), no. 2, 723--743, Section 5, for the
  presentation transcribed in `TauCeti.Sporadic.hnPresentation`.
* The layout follows the file on the presented group of `Suz`,
  `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Tower.Generators`.
-/

public section

namespace TauCeti.Sporadic

/-- The generator of index `i` of the presented group of `HN`: the generators `a`, `b`, `c`,
`d`, `t` of the source have the indices `0, …, 4`. -/
def hnGen (i : Fin 5) : hnPresentation.Group :=
  PresentedGroup.of (i.cast hnPresentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem hnGen_def (i : Fin 5) :
    hnGen i = PresentedGroup.of (i.cast hnPresentation_generatorCount.symm) := (rfl)

/-- The five generators generate the presented group of `HN`. -/
theorem closure_range_hnGen : Subgroup.closure (Set.range hnGen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast hnPresentation_generatorCount, rfl⟩

/-- The nine letters in which the relators of the presented group of `HN` are written: the
letters `0, …, 4` are the generators `a`, `b`, `c`, `d`, `t`, and the letters `5, …, 8` are the
inverses of `a`, `b`, `c`, `t`. -/
def hnLetter : Fin 9 → hnPresentation.Group :=
  ![hnGen 0, hnGen 1, hnGen 2, hnGen 3, hnGen 4,
    (hnGen 0)⁻¹, (hnGen 1)⁻¹, (hnGen 2)⁻¹, (hnGen 4)⁻¹]

/-- The letter `0` is the generator `a`. -/
@[simp] theorem hnLetter_zero : hnLetter 0 = hnGen 0 := (rfl)

/-- The letter `1` is the generator `b`. -/
@[simp] theorem hnLetter_one : hnLetter 1 = hnGen 1 := (rfl)

/-- The letter `2` is the generator `c`. -/
@[simp] theorem hnLetter_two : hnLetter 2 = hnGen 2 := (rfl)

/-- The letter `3` is the generator `d`. -/
@[simp] theorem hnLetter_three : hnLetter 3 = hnGen 3 := (rfl)

/-- The letter `4` is the generator `t`. -/
@[simp] theorem hnLetter_four : hnLetter 4 = hnGen 4 := (rfl)

/-- The letter `5` is the inverse of the generator `a`. -/
@[simp] theorem hnLetter_five : hnLetter 5 = (hnGen 0)⁻¹ := (rfl)

/-- The letter `6` is the inverse of the generator `b`. -/
@[simp] theorem hnLetter_six : hnLetter 6 = (hnGen 1)⁻¹ := (rfl)

/-- The letter `7` is the inverse of the generator `c`. -/
@[simp] theorem hnLetter_seven : hnLetter 7 = (hnGen 2)⁻¹ := (rfl)

/-- The letter `8` is the inverse of the generator `t`. -/
@[simp] theorem hnLetter_eight : hnLetter 8 = (hnGen 4)⁻¹ := (rfl)

/-- The relators of `TauCeti.Sporadic.hnPresentation` as words in the nine letters
`TauCeti.Sporadic.hnLetter`. The first eight words are the products of a generator and its
inverse letter, in both orders. The other nineteen are the relators in the order of the
transcription, with the commutators `[r, s] = r⁻¹s⁻¹rs` and the conjugates `r ^ s = s⁻¹rs` of the
source written out. The inverse of `d` in the relator `[b, d]` is written as `d`, which is an
involution. -/
@[expose]
def hnRelatorWords : List (List (Fin 9)) :=
  [[0, 5], [5, 0], [1, 6], [6, 1], [2, 7], [7, 2], [4, 8], [8, 4],
   [0, 0, 0, 0], [5, 5, 6, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [5, 5, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1],
   [0, 1, 0, 1, 0, 1, 0, 6, 6, 6, 0, 1, 0, 1, 0, 1, 0, 6, 6, 6], [2, 2, 0, 0], [5, 7, 0, 2],
   [6, 5, 6, 7, 1, 0, 1, 2], [1, 0, 1, 1, 1, 2, 1, 0, 1, 1, 1, 2, 1, 0, 1, 1, 1, 2], [3, 3],
   [0, 3, 0, 3], [6, 3, 1, 3], [1, 7, 6, 7, 3, 2, 1, 2, 6, 2, 3, 2, 3, 2, 3], [4, 4, 4, 4, 4],
   [5, 4, 0, 4, 4], [7, 4, 2, 8, 8], [8, 6, 4, 1], [3, 4, 3, 4, 3, 4]]

/-- Each relator word has product one in the presented group of `HN`. -/
theorem prod_map_hnLetter_eq_one : ∀ w ∈ hnRelatorWords, (w.map hnLetter).prod = 1 := by
  have key := hnPresentation.eval_of_eq_one
  simp only [hnPresentation_transcribed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Relator.eval_pow, Relator.eval_mul, Relator.eval_inv,
    Relator.eval_gen, Relator.eval_comm, commutatorElement_def, mul_inv_rev, inv_inv, pow_succ,
    pow_zero, one_mul, mul_assoc] at key
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    key
  -- The generator `d` is an involution, so its inverse in the relator `[b, d]` is `d` itself.
  rw [inv_eq_of_mul_eq_one_right h11] at h13
  simp only [hnRelatorWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hnLetter_zero,
    hnLetter_one, hnLetter_two, hnLetter_three, hnLetter_four, hnLetter_five, hnLetter_six,
    hnLetter_seven, hnLetter_eight, hnGen_def]
  exact ⟨mul_inv_cancel _, inv_mul_cancel _, mul_inv_cancel _, inv_mul_cancel _,
    mul_inv_cancel _, inv_mul_cancel _, mul_inv_cancel _, inv_mul_cancel _, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- The fourth power of the generator `a` is trivial. -/
theorem hnGen_zero_pow_four : hnGen 0 ^ 4 = 1 := by
  simpa [pow_succ, mul_assoc] using prod_map_hnLetter_eq_one [0, 0, 0, 0] (by decide)

/-- The seventh power of the generator `b` is trivial. -/
theorem hnGen_one_pow_seven : hnGen 1 ^ 7 = 1 := by
  simpa [pow_succ, mul_assoc] using prod_map_hnLetter_eq_one [1, 1, 1, 1, 1, 1, 1] (by decide)

/-- The square of the generator `a` commutes with the generator `b`. -/
theorem commute_hnGen_zero_sq_hnGen_one : Commute (hnGen 0 ^ 2) (hnGen 1) := by
  have h : hnGen 1 * hnGen 0 ^ 2 = hnGen 0 ^ 2 * hnGen 1 := inv_mul_eq_one.1 (by
    simpa [pow_succ, mul_assoc] using prod_map_hnLetter_eq_one [5, 5, 6, 0, 0, 1] (by decide))
  exact (commute_iff_eq _ _).2 h.symm

/-- The generator that a letter denotes or inverts: the letters `0, …, 4` and `5, …, 8` have
the generators `a`, `b`, `c`, `d`, `t` and `a`, `b`, `c`, `t`. -/
def hnLetterGen : Fin 9 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 4]

/-- The letter `0` denotes the generator `a`. -/
@[simp] theorem hnLetterGen_zero : hnLetterGen 0 = 0 := (rfl)

/-- The letter `1` denotes the generator `b`. -/
@[simp] theorem hnLetterGen_one : hnLetterGen 1 = 1 := (rfl)

/-- The letter `2` denotes the generator `c`. -/
@[simp] theorem hnLetterGen_two : hnLetterGen 2 = 2 := (rfl)

/-- The letter `3` denotes the generator `d`. -/
@[simp] theorem hnLetterGen_three : hnLetterGen 3 = 3 := (rfl)

/-- The letter `4` denotes the generator `t`. -/
@[simp] theorem hnLetterGen_four : hnLetterGen 4 = 4 := (rfl)

/-- The letter `5` inverts the generator `a`. -/
@[simp] theorem hnLetterGen_five : hnLetterGen 5 = 0 := (rfl)

/-- The letter `6` inverts the generator `b`. -/
@[simp] theorem hnLetterGen_six : hnLetterGen 6 = 1 := (rfl)

/-- The letter `7` inverts the generator `c`. -/
@[simp] theorem hnLetterGen_seven : hnLetterGen 7 = 2 := (rfl)

/-- The letter `8` inverts the generator `t`. -/
@[simp] theorem hnLetterGen_eight : hnLetterGen 8 = 4 := (rfl)

/-- Each letter is its generator or the inverse of its generator. -/
theorem hnLetter_eq_or_eq_inv (j : Fin 9) :
    hnLetter j = hnGen (hnLetterGen j) ∨ hnLetter j = (hnGen (hnLetterGen j))⁻¹ := by
  fin_cases j <;> simp

/-- The letters whose generators lie in a set `s` generate the same subgroup of the presented
group of `HN` as the generators in `s`. -/
theorem closure_hnLetter_image_preimage (s : Set (Fin 5)) :
    Subgroup.closure (hnLetter '' (hnLetterGen ⁻¹' s)) = Subgroup.closure (hnGen '' s) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.closure_mono ?_)
  · rintro _ ⟨j, hj, rfl⟩
    have h := Subgroup.subset_closure (Set.mem_image_of_mem hnGen hj)
    obtain e | e := hnLetter_eq_or_eq_inv j <;> rw [e]
    exacts [h, inv_mem h]
  · rintro _ ⟨i, hi, rfl⟩
    -- The generator of index `i` is the letter of the same index.
    have h : hnLetterGen (i.castLE (by omega)) = i ∧ hnLetter (i.castLE (by omega)) = hnGen i := by
      fin_cases i <;> simp
    exact ⟨i.castLE (by omega), by rwa [Set.mem_preimage, h.1], h.2⟩

end TauCeti.Sporadic
