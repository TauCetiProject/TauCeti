/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Combinatorics.AssociationScheme.Basic
public import TauCeti.Combinatorics.AssociationScheme.PerfectSet
public import TauCeti.InformationTheory.Hamming.Perfect
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Hamming
import TauCeti.InformationTheory.Hamming.Ball

/-!
# The Hamming association scheme

The Hamming class of two words `x y : ι → α` is their Hamming distance, a number between `0` and
`n = |ι|` (`TauCeti.hammingRel`). For an alphabet of `q ≥ 2` letters these classes form a symmetric
association scheme `H(n, q)` with `n` classes (`TauCeti.isAssocScheme_hammingRel`), whose class
`i` has valency `(n choose i) (q - 1)^i` (`TauCeti.valency_hammingRel`). It is the scheme in which
Delsarte's linear-programming bound for codes is stated, the codes of minimum distance `δ` being
the sets avoiding the classes `1, …, δ - 1`.

The intersection counts depend only on the class of the pair because the bijections of the words
preserving Hamming distances act transitively on the pairs of words at each distance
(`TauCeti.exists_equiv_hammingDist_eq`, from the distance-transitivity of the Hamming graph).

## Main results

* `TauCeti.hammingRel`: the Hamming class of a pair of words.
* `TauCeti.card_filter_hammingRel_and_eq_of_hammingRel_eq`: the number of words in class `i` with
  `x` and class `j` with `y` depends only on the class of `(x, y)`.
* `TauCeti.isAssocScheme_hammingRel`, `TauCeti.isAssocScheme_hammingRel_iff`: the Hamming classes
  form a scheme for an alphabet with at least two letters, and only then, unless the words have
  length `0`.
* `TauCeti.valency_hammingRel`: the valency of class `i` is `(n choose i) (q - 1)^i`.

## References

* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §4.4.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, Example 2.2.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The Hamming class of two words is their Hamming distance, which is at most the length
`Fintype.card ι` of the words. -/
def hammingRel (x y : ι → α) : Fin (Fintype.card ι + 1) :=
  ⟨hammingDist x y, Nat.lt_succ_of_le (hammingDist_le_card_fintype)⟩

/-- The natural-number value of a Hamming class is the Hamming distance. -/
@[simp]
theorem hammingRel_val (x y : ι → α) : (hammingRel x y).val = hammingDist x y :=
  (rfl)

/-- A pair of words is in Hamming class `i` exactly when its Hamming distance is `i`. -/
theorem hammingRel_eq_iff (x y : ι → α) (i : Fin (Fintype.card ι + 1)) :
    hammingRel x y = i ↔ hammingDist x y = i := by
  rw [Fin.ext_iff, hammingRel_val]

/-- Hamming classes are symmetric. -/
theorem hammingRel_comm (x y : ι → α) : hammingRel x y = hammingRel y x :=
  Fin.ext (hammingDist_comm x y)

/-- The diagonal is exactly Hamming class zero. -/
@[simp]
theorem hammingRel_eq_zero_iff (x y : ι → α) : hammingRel x y = 0 ↔ x = y := by
  rw [hammingRel_eq_iff, Fin.val_zero, hammingDist_eq_zero]

/-- The Hamming class of a word with itself is zero. -/
@[simp]
theorem hammingRel_self (x : ι → α) : hammingRel x x = 0 :=
  (hammingRel_eq_zero_iff x x).mpr rfl

section Finite

variable [DecidableEq ι] [Fintype α]

/-- The number of words in Hamming class `i` with `x` and class `j` with `y` depends only on the
Hamming class of `(x, y)`. -/
theorem card_filter_hammingRel_and_eq_of_hammingRel_eq (i j : Fin (Fintype.card ι + 1))
    (x y x' y' : ι → α) (h : hammingRel x y = hammingRel x' y') :
    #{z | hammingRel x z = i ∧ hammingRel z y = j} =
      #{z | hammingRel x' z = i ∧ hammingRel z y' = j} := by
  obtain ⟨ψ, hψ, rfl, rfl⟩ := exists_equiv_hammingDist_eq (congrArg Fin.val h)
  refine card_equiv ψ fun z ↦ ?_
  simp only [mem_filter, mem_univ, true_and, hammingRel_eq_iff, hψ]

/-- **The Hamming scheme `H(n, q)`.** For an alphabet with at least two letters, the Hamming
classes of the words `ι → α` form a symmetric association scheme with `Fintype.card ι` classes. -/
theorem isAssocScheme_hammingRel [Nontrivial α] :
    IsAssocScheme (hammingRel (ι := ι) (α := α)) where
  rel_eq_zero_iff := hammingRel_eq_zero_iff
  rel_comm := hammingRel_comm
  exists_rel_eq i := by
    let x : ι → α := fun _ ↦ Classical.arbitrary α
    have hpos : 0 < #{y | hammingRel x y = i} := by
      simp only [hammingRel_eq_iff, card_filter_hammingDist_eq]
      exact Nat.mul_pos (Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt))
        (pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) _)
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    exact ⟨x, y, (mem_filter.mp hy).2⟩
  card_eq := card_filter_hammingRel_and_eq_of_hammingRel_eq

/-- The Hamming classes form a scheme exactly when the alphabet has at least two letters or the
words have length `0`. -/
@[simp]
theorem isAssocScheme_hammingRel_iff :
    IsAssocScheme (hammingRel (ι := ι) (α := α)) ↔ IsEmpty ι ∨ Nontrivial α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (isEmpty_or_nonempty ι).imp_right fun hι ↦ ?_
    -- Some pair of words is in the last class `n ≥ 1`, so the words, and the alphabet, have two
    -- distinct members.
    by_contra hα
    rw [not_nontrivial_iff_subsingleton] at hα
    obtain ⟨x, y, hxy⟩ := h.exists_rel_eq (Fin.last _)
    rw [Subsingleton.elim x y, hammingRel_self, eq_comm, Fin.last_eq_zero_iff] at hxy
    exact Fintype.card_pos_iff.mpr hι |>.ne' hxy
  · rcases h with hι | hα
    · exact {
        rel_eq_zero_iff x y := by simp [Subsingleton.elim x y]
        rel_comm := hammingRel_comm
        exists_rel_eq i := by
          -- There is a single class, as the words have length `0`.
          have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
          have hi := i.isLt
          exact ⟨isEmptyElim, isEmptyElim, Fin.ext (by rw [hammingRel_self, Fin.val_zero]; omega)⟩
        card_eq := card_filter_hammingRel_and_eq_of_hammingRel_eq }
    · exact isAssocScheme_hammingRel

/-- The valency of Hamming class `i` is `(n choose i) (q - 1)^i`, the number of words at distance
`i` from a given word. -/
theorem valency_hammingRel [Nonempty α] (i : Fin (Fintype.card ι + 1)) :
    valency (hammingRel (ι := ι) (α := α)) i =
      ((Fintype.card ι).choose i * (Fintype.card α - 1) ^ (i : ℕ) : ℕ) :=
  valency_eq_of_forall_card_filter_eq _ fun x ↦ by
    simp [hammingRel_eq_iff, card_filter_hammingDist_eq]

end Finite

/-- A set of words is a `{0, …, t}`-perfect set of the Hamming scheme exactly when it is a perfect
code of radius `t`: every word is within Hamming distance `t` of exactly one of its words. -/
theorem isPerfectSet_hammingRel_iff {C : Finset (ι → α)} {t : ℕ} :
    IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C ↔ ∀ y, ∃! c, c ∈ C ∧ hammingDist y c ≤ t := by
  simp only [isPerfectSet_iff, mem_filter_univ, hammingRel_val, hammingDist_comm]

/-- The perfect-set condition in the Hamming scheme is equivalent to the perfect-code
condition on the underlying set of words. -/
theorem isPerfectSet_hammingRel_iff_isPerfectCode {C : Finset (ι → α)} {t : ℕ} :
    IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C ↔ (C : Set (ι → α)).IsPerfectCode t := by
  simp only [isPerfectSet_hammingRel_iff, Set.isPerfectCode_iff, Finset.mem_coe]

/-- In a perfect code of radius `t`, every word is within distance `t` of exactly one codeword. -/
theorem card_filter_hammingDist_le_eq_one_of_isPerfectSet {C : Finset (ι → α)} {t : ℕ}
    (hC : IsPerfectSet hammingRel {i | (i : ℕ) ≤ t} C) (y : ι → α) :
    #{c ∈ C | hammingDist y c ≤ t} = 1 := by
  rw [card_eq_one_iff_existsUnique]
  simpa only [mem_filter] using isPerfectSet_hammingRel_iff.1 hC y

end TauCeti
