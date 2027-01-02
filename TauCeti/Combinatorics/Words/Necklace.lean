/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
public import TauCeti.Combinatorics.Words.Primitive
import TauCeti.Data.List.Commutation
import TauCeti.Data.List.Rotate.Basic
import Mathlib.Data.Fintype.Lattice

/-!
# Primitive necklaces and Lyndon words

A primitive word is a word that is not a concatenation of two or more copies of
another word. Each rotation class of primitive words has exactly one Lyndon word:
its least element in lexicographic order. This identifies Lyndon words with primitive
necklaces, the rotation classes used to enumerate words by their primitive roots.

Primitive words are those with `List.IsPrimitive`; in particular, the empty word is not
primitive. `List.IsLyndon.isPrimitive` states the primitivity of Lyndon words in this form. The
other lemmas use the unfolded form of `List.isPrimitive_iff`, that of the list commutation API.

## References

* Darij Grinberg and Victor Reiner, *Hopf Algebras in Combinatorics*,
  arXiv:1409.8356v7, Theorem 6.1.20 and Exercise 6.1.34(c), (e).
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {w v : List α}

/-- A Lyndon word is primitive: it is not a power with exponent at least two. -/
theorem IsLyndon.not_exists_eq_flatten_replicate (hw : w.IsLyndon) :
    ¬∃ u n, 2 ≤ n ∧ w = (replicate n u).flatten := by
  rintro ⟨u, n, hn, rfl⟩
  have hu : u ≠ [] := by rintro rfl; simp at hw
  have hu₀ := length_pos_iff.mpr hu
  have hlen : u.length < (replicate n u).flatten.length := by
    simpa using (Nat.lt_mul_iff_one_lt_left hu₀).mpr hn
  have h := hw.lt_rotate hu₀ hlen
  simp at h

/-- A Lyndon word is primitive. -/
theorem IsLyndon.isPrimitive (hw : w.IsLyndon) : w.IsPrimitive :=
  isPrimitive_iff.2 hw.not_exists_eq_flatten_replicate

/-- Every rotation of a Lyndon word is primitive: it is not a power with exponent at least two. -/
theorem IsLyndon.not_exists_rotate_eq_flatten_replicate (hw : w.IsLyndon) (i : ℕ) :
    ¬∃ u n, 2 ≤ n ∧ w.rotate i = (replicate n u).flatten :=
  (IsRotated.forall w i).exists_eq_flatten_replicate_iff.not.mpr
    hw.not_exists_eq_flatten_replicate

/-- A Lyndon word is at most every word in its rotation class. -/
theorem IsLyndon.le_of_isRotated (hw : w.IsLyndon) (h : w ~r v) : w ≤ v := by
  obtain ⟨i, rfl⟩ := h
  rw [← rotate_mod]
  rcases Nat.eq_zero_or_pos (i % w.length) with hi | hi
  · simp [hi]
  · exact (hw.lt_rotate hi (Nat.mod_lt _ (length_pos_iff.mpr hw.ne_nil))).le

/-- Two Lyndon words in the same rotation class are equal. -/
theorem IsLyndon.eq_of_isRotated (hw : w.IsLyndon) (hv : v.IsLyndon)
    (h : w ~r v) : w = v :=
  le_antisymm (hw.le_of_isRotated h) (hv.le_of_isRotated h.symm)

/-- Lyndon words are precisely the primitive words that are least among their rotations. -/
theorem isLyndon_iff_not_exists_eq_flatten_replicate_and_le_rotate :
    w.IsLyndon ↔ (¬∃ u n, 2 ≤ n ∧ w = (replicate n u).flatten) ∧
      ∀ i, w ≤ w.rotate i := by
  constructor
  · exact fun hw ↦ ⟨hw.not_exists_eq_flatten_replicate,
      fun i ↦ hw.le_of_isRotated ⟨i, rfl⟩⟩
  · rintro ⟨hp, hmin⟩
    refine isLyndon_iff_lt_rotate.mpr
      ⟨ne_nil_of_not_exists_eq_flatten_replicate hp, fun i hi hiw ↦ ?_⟩
    exact lt_of_le_of_ne (hmin i) fun h ↦
      (Nat.not_dvd_of_pos_of_lt hi hiw) ((rotate_eq_self_iff_length_dvd hp).mp h.symm)

/-- A word has a unique Lyndon word in its rotation class exactly when it is primitive. -/
theorem existsUnique_isLyndon_isRotated_iff :
    (∃! v, v.IsLyndon ∧ v ~r w) ↔ ¬∃ u n, 2 ≤ n ∧ w = (replicate n u).flatten := by
  constructor
  · rintro ⟨v, ⟨hv, hvw⟩, -⟩
    exact hvw.exists_eq_flatten_replicate_iff.not.mp hv.not_exists_eq_flatten_replicate
  · intro hp
    have hw₀ := length_pos_iff.mpr (ne_nil_of_not_exists_eq_flatten_replicate hp)
    let : Nonempty (Fin w.length) := ⟨⟨0, hw₀⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_min (fun j : Fin w.length ↦ w.rotate j)
    have hjw : w.rotate j ~r w := IsRotated.forall w j
    have hprim := hjw.exists_eq_flatten_replicate_iff.not.mpr hp
    have hlyndon : (w.rotate j).IsLyndon := by
      refine isLyndon_iff_not_exists_eq_flatten_replicate_and_le_rotate.mpr ⟨hprim, ?_⟩
      intro i
      rw [rotate_rotate]
      have h := hj ⟨(j + i) % w.length, Nat.mod_lt _ hw₀⟩
      simpa only [rotate_mod] using h
    refine ⟨w.rotate j, ⟨hlyndon, hjw⟩, fun v hv ↦ ?_⟩
    exact hv.1.eq_of_isRotated hlyndon (hv.2.trans hjw.symm)

/-- Every nonempty word is a rotation of a power of a Lyndon word. The root length
is a divisor of the word length, the exponent is their quotient, and the rotation
position is smaller than the root length. -/
theorem exists_isLyndon_rotate_flatten_replicate (hw : w ≠ []) :
    ∃ l i, l.IsLyndon ∧ l.length ∣ w.length ∧ i < l.length ∧
      w = ((replicate (w.length / l.length) l).flatten).rotate i := by
  obtain ⟨r, n, -, hwr, hr⟩ := exists_eq_flatten_replicate_forall_ne_flatten_replicate hw
  have hp : ¬∃ u m, 2 ≤ m ∧ r = (replicate m u).flatten := by
    rintro ⟨u, m, hm, heq⟩
    exact hr u m hm heq
  obtain ⟨l, ⟨hl, hlr⟩, -⟩ := existsUnique_isLyndon_isRotated_iff.mpr hp
  have hlen : w.length = n * l.length := by
    rw [hwr]
    simp [hlr.perm.length_eq]
  have hdiv : w.length / l.length = n := by
    rw [hlen, Nat.mul_div_cancel _ (length_pos_iff.mpr hl.ne_nil)]
  obtain ⟨i, hi⟩ := hlr
  refine ⟨l, i % l.length, hl, ?_, Nat.mod_lt _ (length_pos_iff.mpr hl.ne_nil), ?_⟩
  · rw [hlen]
    exact Nat.dvd_mul_left _ _
  · rw [hdiv, rotate_flatten_replicate, rotate_mod, hi]
    exact hwr

end List
