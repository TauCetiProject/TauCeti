/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.Interval

/-!
# Avoiding signed powers in a finite subfield

For a unit `x` in a coefficient ring, the values `±x^a` with `-d ≤ a ≤ d` form a set of
size at most `4d + 2`. A finite subfield with more than `4d + 3` elements therefore contains
a nonzero element outside this set. The subfield need not contain `x`.

This supplies a diagonal parameter whose tensor with a binary symmetric power has no
collisions between its two rows of eigenvalues.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for Hilbert modular forms*,
  Ann. of Math. 203 (2026), proof of Lemma 5.8, arXiv:2212.03595v2, p. 44.
-/

public section

open Finset

variable {K : Type*} [CommRing K] [Nontrivial K]

/-- A finite subfield of size greater than `4d + 3` has a unit avoiding all the values
`±x^a` for `-d ≤ a ≤ d`, even when `x` does not belong to the subfield. -/
theorem RingHom.exists_unit_avoiding_signed_powers {F : Type*} [Field F] [Fintype F]
    (f : F →+* K) (d : ℕ) (x : Kˣ) (hF : 4 * d + 3 < Fintype.card F) :
    ∃ y : Fˣ, ∀ a : ℤ, -(d : ℤ) ≤ a → a ≤ d →
      Units.map f.toMonoidHom y ≠ x ^ a ∧ Units.map f.toMonoidHom y ≠ -(x ^ a) := by
  classical
  let S := (Icc (-(d : ℤ)) (d : ℤ)).image (fun a ↦ x ^ a)
  let T := S ∪ S.image Neg.neg
  let U := univ.image (Units.map f.toMonoidHom)
  have hS : S.card ≤ 2 * d + 1 := by
    calc
      S.card ≤ (Icc (-(d : ℤ)) (d : ℤ)).card := card_image_le
      _ = 2 * d + 1 := by rw [Int.card_Icc]; omega
  have hT : T.card ≤ 4 * d + 2 :=
    (card_union_le _ _).trans (by have := card_image_le (s := S) (f := Neg.neg); omega)
  have hU : U.card = Fintype.card F - 1 := by
    rw [card_image_of_injective _ (Units.map_injective f.injective), card_univ,
      Fintype.card_units]
  have hTU : T.card < U.card := by omega
  obtain ⟨z, hzU, hzT⟩ := exists_mem_notMem_of_card_lt_card hTU
  obtain ⟨y, _, rfl⟩ := mem_image.mp hzU
  refine ⟨y, fun a ha ha' ↦ ?_⟩
  have haS : x ^ a ∈ S := mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha, ha'⟩, rfl⟩
  constructor
  · intro he
    exact hzT (mem_union_left _ (he ▸ haS))
  · intro he
    exact hzT (mem_union_right _ (mem_image.mpr ⟨x ^ a, haS, he.symm⟩))
