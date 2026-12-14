/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Digits.Defs

/-!
# Letter codes of natural numbers

The letter code of a natural number `n` writes `n` in base `26` with the digits
`a = 0, b = 1, …, z = 25`, most significant digit first: `0 ↦ a`, `25 ↦ z`, `26 ↦ ba`. This is
positional notation with `a` as the digit zero, so a code of two or more letters never begins
with `a`, and `26` is `ba`, not `aa` as in bijective base-`26` numeration. The labels of Galois
orbits of newforms encode the position of an orbit in this way.

## Main definitions

* `Nat.letterCode`: the letter code of `n`.

## Main results

* `Nat.letterCode_of_lt`: below `26` the code of `n` is its single letter.
* `Nat.letterCode_of_le`: from `26` on, the code of `n` is that of `n / 26` followed by the letter
  of `n % 26`.
* `Nat.letterCode_injective`: distinct numbers have distinct letter codes.

## References

* The LMFDB Collaboration, *The L-functions and modular forms database*, knowl `cmf.label`,
  <https://www.lmfdb.org/knowledge/show/cmf.label>.
-/

public section

namespace Nat

/-- The **letter code** of `n`: `n` in base `26` with the digits `a = 0, …, z = 25`, most
significant first, so that `0 ↦ "a"`, `25 ↦ "z"` and `26 ↦ "ba"`. -/
def letterCode (n : ℕ) : String :=
  if n = 0 then "a" else .ofList ((digits 26 n).reverse.map fun d ↦ .ofNat ('a'.toNat + d))

/-- Below `26` the letter code of `n` is its single letter. -/
theorem letterCode_of_lt {n : ℕ} (h : n < 26) :
    letterCode n = .singleton (.ofNat ('a'.toNat + n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · simp [letterCode, hn, digits_of_lt 26 n hn h]

/-- From `26` on, the letter code of `n` is that of `n / 26` followed by the letter of
`n % 26`. -/
theorem letterCode_of_le {n : ℕ} (h : 26 ≤ n) :
    letterCode n = letterCode (n / 26) ++ .singleton (.ofNat ('a'.toNat + n % 26)) := by
  have hn : n ≠ 0 := by omega
  have hq : n / 26 ≠ 0 := by omega
  simp only [letterCode, hn, hq, ↓reduceIte, digits_def' (by norm_num : 1 < 26) (by omega : 0 < n)]
  simp [String.ofList_append]

/-- **Distinct numbers have distinct letter codes**: reading the letters of `letterCode n` back
as base-`26` digits recovers `n`. -/
theorem letterCode_injective : Function.Injective letterCode := by
  refine Function.LeftInverse.injective
    (g := fun s ↦ ofDigits 26 (s.toList.reverse.map fun c ↦ c.toNat - 'a'.toNat)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  have hd : ∀ d ∈ digits 26 n, (Char.ofNat ('a'.toNat + d)).toNat - 'a'.toNat = d := by
    intro d hd
    have := digits_lt_base (by norm_num) hd
    rw [Char.toNat_ofNat, ite_eq_left (Or.inl (by simp; omega))]
    omega
  simp only [letterCode, hn, ↓reduceIte, String.toList_ofList, List.map_reverse,
    List.reverse_reverse, List.map_map, Function.comp_def]
  rw [List.map_congr_left hd, List.map_id', ofDigits_digits]

/-! ### Checks -/

/-- Position `25` is `z`. -/
example : letterCode 25 = "z" := by simp [letterCode]

/-- Position `26` is `ba`, not `aa`. -/
example : letterCode 26 = "ba" ∧ letterCode 26 ≠ "aa" := by simp [letterCode]

end Nat
