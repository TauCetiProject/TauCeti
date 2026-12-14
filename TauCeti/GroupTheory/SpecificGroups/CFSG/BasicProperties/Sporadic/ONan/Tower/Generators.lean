/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.ONan
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The generators and relators of the presented group of `O'N` as words

The transcribed presentation `TauCeti.Sporadic.onanPresentation` of the sporadic O'Nan group has
seven generators `a, …, g` and twenty-nine relators. This file names the generators by an index
in `Fin 7` and lists the relators as words, the form in which a ranked coset enumeration
(`TauCeti.RankedCosetEnumeration`) takes them.

A ranked coset enumeration has no inverse letters of its own. The squares of `a, …, f` are
relators, so that the inverses of these generators in the relators are written as the generators
themselves. The square of `g` is not a relator, and two relators contain the inverse of `g`. The
words are therefore written in eight letters (`TauCeti.Sporadic.onanLetter`): the seven
generators and the inverse of `g`.

The twenty-two relators that do not involve `g` are the relations of the Coxeter diagram

```text
a --3-- b --3-- c --8-- d --3-- e --3-- f
```

and the relation `af = (cd)⁴`. The latter expresses `f` in `a`, `c` and `d`, so that `a`, `b`,
`c`, `d` and `f` generate the same subgroup as `a`, `b`, `c` and `d`.

## Main definitions

* `TauCeti.Sporadic.onanGen`: the generator of index `i : Fin 7` of the presented group.
* `TauCeti.Sporadic.onanLetter`: the eight letters, the generators and the inverse of `g`.
* `TauCeti.Sporadic.onanRelatorWords`: the relators as words in the letters.

## Main results

* `TauCeti.Sporadic.closure_range_onanGen`: the generators generate the presented group.
* `TauCeti.Sporadic.prod_map_onanLetter_eq_one`: each relator word has product one.
* `TauCeti.Sporadic.prod_map_onanGen_eq_one`: the same for a word in the generators alone.
* `TauCeti.Sporadic.onanGen_two_mul_onanGen_three_pow_eight` and
  `TauCeti.Sporadic.onanGen_zero_mul_onanGen_five`: the relations `(cd)⁸ = 1` and `af = (cd)⁴`.
* `TauCeti.Sporadic.closure_onanGen_abcdf`: the generators `a`, `b`, `c`, `d`, `f` generate the
  same subgroup as `a`, `b`, `c`, `d`.

## References

* R. Lindenbergh, *Group Presentations Library*, version 1.0, record `GPLTable.ON.1`, for the
  presentation transcribed in `TauCeti.Sporadic.onanPresentation`.
* The layout follows the file on the presented group of `Suz`,
  `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Tower.Generators`.
-/

public section

namespace TauCeti.Sporadic

/-- The generator of index `i` of the presented group of `O'N`: the generators `a`, `b`, `c`,
`d`, `e`, `f`, `g` of the source have the indices `0, …, 6`. -/
def onanGen (i : Fin 7) : onanPresentation.Group :=
  PresentedGroup.of (i.cast onanPresentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem onanGen_def (i : Fin 7) :
    onanGen i = PresentedGroup.of (i.cast onanPresentation_generatorCount.symm) := (rfl)

/-- The seven generators generate the presented group of `O'N`. -/
theorem closure_range_onanGen : Subgroup.closure (Set.range onanGen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast onanPresentation_generatorCount, rfl⟩

/-- The eight letters in which the relators of the presented group of `O'N` are written: the
letters `0, …, 6` are the generators `a`, `b`, `c`, `d`, `e`, `f`, `g`, and the letter `7` is
the inverse of `g`. -/
@[expose]
def onanLetter : Fin 8 → onanPresentation.Group :=
  ![onanGen 0, onanGen 1, onanGen 2, onanGen 3, onanGen 4, onanGen 5, onanGen 6, (onanGen 6)⁻¹]

/-- The first seven letters are the generators. -/
@[simp]
theorem onanLetter_castSucc (i : Fin 7) : onanLetter i.castSucc = onanGen i := by
  fin_cases i <;> rfl

/-- The last letter is the inverse of the generator `g`. -/
@[simp]
theorem onanLetter_last : onanLetter (Fin.last 7) = (onanGen 6)⁻¹ := rfl

/-- The relators of `TauCeti.Sporadic.onanPresentation` as words in the eight letters
`TauCeti.Sporadic.onanLetter`. The first two words are the products of `g` and its inverse
letter, in both orders. The other twenty-nine are the relators in the order of the
transcription: the six squares, the five relators of the edges of the Coxeter path, the ten
commutation relators, and the eight additional relators, with the conjugates `r ^ s = s⁻¹rs` of
the source written out. The inverses of `a, …, f`, which are involutions, are written as the
generators themselves. -/
@[expose]
def onanRelatorWords : List (List (Fin 8)) :=
  [[6, 7], [7, 6], [0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [5, 5], [0, 1, 0, 1, 0, 1],
   [1, 2, 1, 2, 1, 2], [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3], [3, 4, 3, 4, 3, 4],
   [4, 5, 4, 5, 4, 5], [0, 2, 0, 2], [0, 3, 0, 3], [0, 4, 0, 4], [0, 5, 0, 5], [1, 3, 1, 3],
   [1, 4, 1, 4], [1, 5, 1, 5], [2, 4, 2, 4], [2, 5, 2, 5], [3, 5, 3, 5], [6, 6, 6, 6],
   [5, 0, 6, 6], [5, 0, 2, 3, 2, 3, 2, 3, 2, 3], [2, 7, 3, 7, 3, 2, 3, 6, 3, 6],
   [3, 7, 2, 7, 2, 3, 2, 6, 2, 6],
   [1, 2, 3, 6, 1, 2, 3, 6, 1, 2, 3, 6, 1, 2, 3, 6, 1, 2, 3, 6],
   [6, 1, 2, 6, 2, 1, 6, 1, 2, 6, 2], [6, 4, 3, 6, 3, 4, 6, 4, 3, 6, 3]]

/-- Each relator word has product one in the presented group of `O'N`. -/
theorem prod_map_onanLetter_eq_one : ∀ w ∈ onanRelatorWords, (w.map onanLetter).prod = 1 := by
  have key := onanPresentation.eval_of_eq_one
  simp only [onanPresentation_transcribed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Relator.eval_pow, Relator.eval_mul, Relator.eval_inv,
    Relator.eval_gen, Relator.eval_conj, mul_inv_rev, pow_succ, pow_zero, one_mul, mul_assoc]
    at key
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := key
  -- The generators `a, …, f` are involutions, so their inverses in the additional relators are
  -- the generators themselves.
  simp only [inv_eq_of_mul_eq_one_right h1, inv_eq_of_mul_eq_one_right h2,
    inv_eq_of_mul_eq_one_right h3, inv_eq_of_mul_eq_one_right h4, inv_eq_of_mul_eq_one_right h5,
    inv_eq_of_mul_eq_one_right h6] at h23 h24 h25 h26 h28 h29
  simp only [onanRelatorWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, onanLetter,
    Matrix.cons_val, onanGen_def]
  exact ⟨mul_inv_cancel _, inv_mul_cancel _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

/-- A word in the generators that is a relator word has product one in the presented group of
`O'N`. -/
theorem prod_map_onanGen_eq_one (w : List (Fin 7)) (hw : w.map Fin.castSucc ∈ onanRelatorWords) :
    (w.map onanGen).prod = 1 := by
  simpa [Function.comp_def] using prod_map_onanLetter_eq_one _ hw

/-- The relation `(cd)⁸ = 1` of the Coxeter diagram of the presented group of `O'N`. -/
theorem onanGen_two_mul_onanGen_three_pow_eight : (onanGen 2 * onanGen 3) ^ 8 = 1 := by
  simpa [pow_succ, mul_assoc] using
    prod_map_onanGen_eq_one [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3] (by decide)

/-- The relation `af = (cd)⁴` of the presented group of `O'N`. -/
theorem onanGen_zero_mul_onanGen_five : onanGen 0 * onanGen 5 = (onanGen 2 * onanGen 3) ^ 4 := by
  have ha : onanGen 0 * onanGen 0 = 1 := by simpa using prod_map_onanGen_eq_one [0, 0] (by decide)
  have hf : onanGen 5 * onanGen 5 = 1 := by simpa using prod_map_onanGen_eq_one [5, 5] (by decide)
  -- The relator `(af)⁻¹(cd)⁴`, in which the inverses of the involutions `a` and `f` are written
  -- as `a` and `f`.
  have h : onanGen 5 * (onanGen 0 * (onanGen 2 * onanGen 3) ^ 4) = 1 := by
    simpa [pow_succ, mul_assoc] using
      prod_map_onanGen_eq_one [5, 0, 2, 3, 2, 3, 2, 3, 2, 3] (by decide)
  rw [← inv_eq_of_mul_eq_one_right hf, ← eq_inv_of_mul_eq_one_right h, ← mul_assoc, ha, one_mul]

/-- The generators `a`, `b`, `c`, `d`, `f` generate the same subgroup of the presented group of
`O'N` as `a`, `b`, `c`, `d`: by the relation `af = (cd)⁴`, the generator `f` is a product of
`a`, `c`, `d` and their inverses. -/
theorem closure_onanGen_abcdf :
    Subgroup.closure (onanGen '' {0, 1, 2, 3, 5}) = Subgroup.closure (onanGen '' {0, 1, 2, 3}) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_)
    (Subgroup.closure_mono (Set.image_mono (by simp [Set.insert_subset_iff])))
  have hmem (i : Fin 7) (hi : i ∈ ({0, 1, 2, 3} : Set (Fin 7))) :
      onanGen i ∈ Subgroup.closure (onanGen '' {0, 1, 2, 3}) :=
    Subgroup.subset_closure (Set.mem_image_of_mem onanGen hi)
  rintro _ ⟨i, hi, rfl⟩
  obtain hi | rfl := (by simpa [or_assoc] using hi : i ∈ ({0, 1, 2, 3} : Set (Fin 7)) ∨ i = 5)
  · exact hmem i hi
  · rw [eq_inv_mul_of_mul_eq onanGen_zero_mul_onanGen_five]
    exact mul_mem (inv_mem (hmem 0 (by simp)))
      (pow_mem (mul_mem (hmem 2 (by simp)) (hmem 3 (by simp))) 4)

end TauCeti.Sporadic
