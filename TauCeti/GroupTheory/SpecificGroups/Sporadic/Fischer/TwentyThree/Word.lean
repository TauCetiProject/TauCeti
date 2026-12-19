/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyThree.Basic

/-!
# Words in the generators of the permutation model of `Fi₂₃`

Write `a = Fi23.a` and `b = Fi23.b` for the two generators of the permutation model
`TauCeti.Sporadic.Fi23` of the Fischer group `Fi₂₃`. A word in the letters `a` and `b` is the
list of its letters, `false` for `a` and `true` for `b`; the inverse of `a` is `a`, and the
inverse of `b` is spelled `b * b`. The element of the model and the function that the kernel
evaluates on the numbers of the points (`Fi23.aImage`, `Fi23.bImage`) are both read from that
list, so that a certificate about an element of the model states its word once.

Giving elements of a permutation model as lists of letters follows the module
`TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Tits.Primitive`.

## Main declarations

* `TauCeti.Sporadic.Fi23.letter`: the generator with a given letter.
* `TauCeti.Sporadic.Fi23.prod_map_letter_mem`: the product of the letters of a word lies in the
  model.
* `TauCeti.Sporadic.Fi23.wordImage`: the image function of a word on the numbers of the points,
  in the form the kernel evaluates, with its equations `TauCeti.Sporadic.Fi23.wordImage_nil` and
  `TauCeti.Sporadic.Fi23.wordImage_cons` on the empty word and on a word with a first letter.
* `TauCeti.Sporadic.Fi23.prod_map_letter_apply_val`: the number of the image of a point under the
  product of the letters of a word is read by `Fi23.wordImage`.
-/

public section

namespace TauCeti.Sporadic.Fi23

/-- The generator with the letter `c`: `a` for `false` and `b` for `true`. -/
def letter (c : Bool) : Equiv.Perm (Fin 31671) := bif c then b else a

/-- The letter `false` is the generator `a`. -/
@[simp]
theorem letter_false : letter false = a :=
  (rfl)

/-- The letter `true` is the generator `b`. -/
@[simp]
theorem letter_true : letter true = b :=
  (rfl)

/-- Both letters lie in the model. -/
@[simp]
theorem letter_mem (c : Bool) : letter c ∈ Fi23 := by
  cases c
  · rw [letter_false]
    exact a_mem
  · rw [letter_true]
    exact b_mem

/-- The product of the letters of a word lies in the model. -/
@[simp]
theorem prod_map_letter_mem (w : List Bool) : (w.map letter).prod ∈ Fi23 :=
  Subgroup.list_prod_mem _ fun _ hg ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact letter_mem c

/-- The function reading the number of the image of a point under the product of the letters of
the word `w`, in the form the kernel evaluates: the composition of `aImage` and `bImage` along
`w`.

The fold is over functions held in the structure `ULift`, and not over the number of a point.
The kernel then unfolds the fold along the word as a computation on closed terms, whose results
it keeps, so that it does this once and not once for each point; reading the function out of the
structure is what separates that computation from the point the function is applied to. Folding
over the number of the point instead raises the peak memory of the module
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyThree.Primitive` from about `6.5` GB to
about `11` GB. -/
@[expose] def wordImage (w : List Bool) : ℕ → ℕ :=
  (w.foldr (β := ULift.{0, 0} (ℕ → ℕ))
    (fun c f ↦ bif c then ⟨fun m ↦ bImage (f.down m)⟩ else ⟨fun m ↦ aImage (f.down m)⟩) ⟨id⟩).down

/-- The image function of the empty word fixes every number. -/
@[simp]
theorem wordImage_nil (m : ℕ) : wordImage [] m = m :=
  (rfl)

/-- The image function of the word `c :: w` applies the image function of `w`, and then `bImage`
if `c` is `true` and `aImage` if `c` is `false`. -/
@[simp]
theorem wordImage_cons (c : Bool) (w : List Bool) (m : ℕ) :
    wordImage (c :: w) m = bif c then bImage (wordImage w m) else aImage (wordImage w m) := by
  cases c <;> rfl

/-- The number of the image of a point under the product of the letters of a word is read by
`wordImage`. -/
theorem prod_map_letter_apply_val (w : List Bool) (x : Fin 31671) :
    ((w.map letter).prod x : ℕ) = wordImage w x := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, Equiv.Perm.one_apply, wordImage_nil]
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, wordImage_cons]
    cases c
    · rw [letter_false, Bool.cond_false, a_apply_val, ih]
    · rw [letter_true, Bool.cond_true, b_apply_val, ih]

end TauCeti.Sporadic.Fi23
