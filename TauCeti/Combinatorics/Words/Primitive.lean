/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Vector.Basic
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Algebra.FreeMonoid.Basic
public import TauCeti.Algebra.Group.ProperPower
public import TauCeti.Data.List.Commutation

import Mathlib.Data.Int.CardIntervalMod
import TauCeti.Data.List.Rotate.Basic

/-!
# Primitive words and the primitive root

A word is *primitive* (`List.IsPrimitive`) if it is not a power `uⁿ = (replicate n u).flatten`
of a word `u` with `n ≥ 2`; the empty word `[] = []²` is not primitive. Equivalently, the word
is not a proper power in the free monoid (`List.isPrimitive_iff_not_isProperPower`); the list form
is the one used by the lemmas on powers of words. Every nonempty word `w`
is a power of exactly one primitive word, its *primitive root* `List.primitiveRoot w`
(`List.primitiveRoot_eq_iff`). Uniqueness is the statement that `tᵐ = sⁿ` with `t`, `s`
primitive and `m ≠ 0` forces `t = s` (`List.IsPrimitive.eq_of_flatten_replicate_eq`); it comes
from the fact that two words with a common power commute, and commuting words are powers of a
common word.

Rotating a word rotates its primitive root (`List.primitiveRoot_rotate`), and a cyclic conjugate
of a primitive word is primitive (`List.IsRotated.isPrimitive_iff`). So the primitive roots of
cyclically conjugate words have the same length, and this is the *period* `Cycle.period` of a cyclic
word. A nonempty cyclic word is represented by as many words as its period
(`Cycle.ncard_setOf_coe_eq`).

The length of the primitive root is the period of the rotations of a nonempty word: rotating by `i`
and by `j` gives the same word exactly when `i` and `j` agree modulo this length
(`List.rotate_eq_rotate_iff_modEq_length_primitiveRoot`). So a nonempty word `w = tᵐ` with `t`
primitive has `|t|` distinct rotations (`List.ncard_setOf_isRotated`), and each of them is
`w.rotate i` for `m` of the indices `i < |w|`. Counts of indices are therefore `m` times counts of
distinct words (`List.card_filter_rotate`), and the `|w|` rotations of `w` are pairwise distinct
exactly when `w` is empty or primitive (`List.nodup_cyclicPermutations_iff`). A word of natural
numbers whose sum is coprime to its length is primitive (`List.isPrimitive_of_coprime_sum_length`).

Sending a word to its primitive root, and a primitive word `t` to its power `t^(n / |t|)`, is a
bijection between the words of length `n ≠ 0` and the primitive words whose length divides `n`
(`List.lengthEqEquivSigmaIsPrimitive`). Counting both sides gives
`∑_{d ∣ n} P(d) = kⁿ` (`List.sum_divisors_card_isPrimitive`), where `P(d)` is the number of
primitive words of length `d` on an alphabet of `k` letters. This is the first half of the count
of Lyndon words: the primitive words of length `d` are the `d` distinct rotations of the Lyndon
words of length `d`, so that `P(d) = d · L(d)` turns it into `∑_{d ∣ n} d · L(d) = kⁿ`.

The lemmas `List.rotate_eq_self_iff_length_dvd` and `List.rotate_eq_rotate_iff_modEq` about the
rotations of a primitive word take the hypothesis in the unfolded form of
`List.isPrimitive_iff`.

## References

* R. C. Lyndon, M. P. Schützenberger, *The equation `a^M = b^N c^P` in a free group*, Michigan
  Math. J. 9 (1962), 289–298, §2, Corollary 4.2 (every nonempty word is a power of a unique
  primitive word).
* M. Lothaire, *Combinatorics on Words*, Encyclopedia of Mathematics and its Applications 17,
  Addison-Wesley, 1983, Chapter 1 (primitive words and the primitive root).
* D. Grinberg, V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356v7, §6.1,
  Exercise 6.1.34 (words as rotations of powers of Lyndon words).
-/

public section

namespace List

variable {α : Type*}

/-- A word `w` is *primitive* if it is not a power `uⁿ = (replicate n u).flatten` of a word `u`
with `n ≥ 2`. The empty word is not primitive, since `[] = []²`. -/
def IsPrimitive (w : List α) : Prop :=
  ¬∃ u n, 2 ≤ n ∧ w = (replicate n u).flatten

/-- The defining property of a primitive word, in the form taken as hypothesis by
`List.rotate_eq_self_iff_length_dvd` and `List.rotate_eq_rotate_iff_modEq`. -/
theorem isPrimitive_iff {w : List α} :
    w.IsPrimitive ↔ ¬∃ u n, 2 ≤ n ∧ w = (replicate n u).flatten :=
  Iff.rfl

/-- A word is primitive exactly when, as an element of the free monoid, it is not a proper power.
Words are lists here, and powers are written `(replicate n u).flatten`, as in the rest of the
combinatorics of words. -/
theorem isPrimitive_iff_not_isProperPower {w : List α} :
    w.IsPrimitive ↔ ¬TauCeti.IsProperPower (FreeMonoid.ofList w) := by
  rw [isPrimitive_iff, TauCeti.isProperPower_iff]
  refine not_congr ⟨fun ⟨u, n, hn, hu⟩ ↦ ⟨.ofList u, n, hn, ?_⟩, fun ⟨u, n, hn, hu⟩ ↦
    ⟨u.toList, n, hn, ?_⟩⟩
  · ext1
    rw [FreeMonoid.toList_pow, hu, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]
  · rw [← FreeMonoid.toList_pow, ← hu, FreeMonoid.toList_ofList]

/-- A primitive word is nonempty. -/
theorem IsPrimitive.ne_nil {w : List α} (h : w.IsPrimitive) : w ≠ [] :=
  ne_nil_of_not_exists_eq_flatten_replicate (isPrimitive_iff.1 h)

@[simp]
theorem not_isPrimitive_nil : ¬(([] : List α).IsPrimitive) :=
  fun h ↦ h.ne_nil rfl

/-- A word with a single letter is primitive. -/
@[simp]
theorem isPrimitive_singleton (a : α) : [a].IsPrimitive := by
  rintro ⟨u, n, hn, hu⟩
  have := congrArg length hu
  simp only [length_singleton, length_flatten, map_replicate, sum_replicate, smul_eq_mul] at this
  exact absurd (mul_eq_one.1 this.symm).1 (by lia)

/-- A power `uᵐ` is primitive exactly when `m = 1` and `u` is primitive. -/
@[simp]
theorem isPrimitive_flatten_replicate_iff {u : List α} {m : ℕ} :
    ((replicate m u).flatten).IsPrimitive ↔ m = 1 ∧ u.IsPrimitive := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hu⟩ ↦ by simpa [hm] using hu⟩
  rcases m with _ | _ | m
  · exact absurd h (by simp)
  · simpa using h
  · exact absurd ⟨u, m + 2, by lia, rfl⟩ (isPrimitive_iff.1 h)

/-- A cyclic conjugate of a primitive word is primitive. -/
theorem IsRotated.isPrimitive_iff {l l' : List α} (h : l ~r l') :
    l.IsPrimitive ↔ l'.IsPrimitive :=
  not_congr h.exists_eq_flatten_replicate_iff

/-- A rotation of a word is primitive exactly when the word is. -/
@[simp]
theorem isPrimitive_rotate_iff {l : List α} {k : ℕ} : (l.rotate k).IsPrimitive ↔ l.IsPrimitive :=
  (IsRotated.forall l k).isPrimitive_iff

/-- **Uniqueness of the primitive root.** If `t` and `s` are primitive and `tᵐ = sⁿ` with
`m ≠ 0`, then `t = s`. -/
theorem IsPrimitive.eq_of_flatten_replicate_eq {t s : List α} {m n : ℕ} (ht : t.IsPrimitive)
    (hs : s.IsPrimitive) (hm : m ≠ 0)
    (h : (replicate m t).flatten = (replicate n s).flatten) : t = s := by
  obtain ⟨w, i, j, rfl, rfl⟩ :=
    exists_eq_flatten_replicate_of_append_comm (append_comm_of_flatten_replicate_eq hm h)
  rw [isPrimitive_flatten_replicate_iff.1 ht |>.1, isPrimitive_flatten_replicate_iff.1 hs |>.1]

open Classical in
/-- The *primitive root* of a word `w`: for `w ≠ []`, the unique primitive word of which `w` is a
power (`List.primitiveRoot_eq_iff`). The primitive root of the empty word is `[]`. -/
noncomputable def primitiveRoot (w : List α) : List α :=
  if hw : w = [] then [] else (exists_eq_flatten_replicate_forall_ne_flatten_replicate hw).choose

@[simp]
theorem primitiveRoot_nil : ([] : List α).primitiveRoot = [] := by
  simp [primitiveRoot]

/-- A word is a power of its primitive root. -/
theorem exists_eq_flatten_replicate_primitiveRoot (w : List α) :
    ∃ k, w = (replicate k w.primitiveRoot).flatten := by
  by_cases hw : w = []
  · exact ⟨0, by simp [hw]⟩
  obtain ⟨k, -, hk, -⟩ := (exists_eq_flatten_replicate_forall_ne_flatten_replicate hw).choose_spec
  exact ⟨k, by simpa only [primitiveRoot, hw, ↓reduceDIte] using hk⟩

/-- The primitive root of a nonempty word is primitive. -/
theorem isPrimitive_primitiveRoot {w : List α} (hw : w ≠ []) : w.primitiveRoot.IsPrimitive := by
  obtain ⟨_, -, -, h⟩ := (exists_eq_flatten_replicate_forall_ne_flatten_replicate hw).choose_spec
  simp only [primitiveRoot, hw, ↓reduceDIte]
  rintro ⟨u, l, hl, hu⟩
  exact h u l hl hu

/-- **The primitive root of a nonempty word `w`** is the unique primitive word `t` of which `w`
is a power. -/
theorem primitiveRoot_eq_iff {w t : List α} (hw : w ≠ []) :
    w.primitiveRoot = t ↔ t.IsPrimitive ∧ ∃ k, w = (replicate k t).flatten := by
  refine ⟨fun h ↦ h ▸ ⟨isPrimitive_primitiveRoot hw, exists_eq_flatten_replicate_primitiveRoot w⟩,
    fun ⟨ht, k, hk⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_eq_flatten_replicate_primitiveRoot w
  have hm0 : m ≠ 0 := by rintro rfl; exact hw (by simpa using hm)
  exact (isPrimitive_primitiveRoot hw).eq_of_flatten_replicate_eq ht hm0 (hm.symm.trans hk)

/-- The primitive root of a nonzero power of a primitive word `t` is `t`. -/
theorem IsPrimitive.primitiveRoot_flatten_replicate {t : List α} (ht : t.IsPrimitive) {k : ℕ}
    (hk : k ≠ 0) : ((replicate k t).flatten).primitiveRoot = t := by
  refine (primitiveRoot_eq_iff ?_).2 ⟨ht, k, rfl⟩
  simpa [hk] using ht.ne_nil

/-- A primitive word is its own primitive root. -/
theorem IsPrimitive.primitiveRoot_eq {w : List α} (h : w.IsPrimitive) : w.primitiveRoot = w := by
  simpa using h.primitiveRoot_flatten_replicate one_ne_zero

@[simp]
theorem primitiveRoot_eq_nil_iff {w : List α} : w.primitiveRoot = [] ↔ w = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ primitiveRoot_nil⟩
  by_contra hw
  exact (isPrimitive_primitiveRoot hw).ne_nil h

/-- A nonempty word is its own primitive root exactly when it is primitive. -/
@[simp]
theorem primitiveRoot_eq_self_iff {w : List α} (hw : w ≠ []) :
    w.primitiveRoot = w ↔ w.IsPrimitive :=
  ⟨fun h ↦ h ▸ isPrimitive_primitiveRoot hw, IsPrimitive.primitiveRoot_eq⟩

/-- A nonzero power of a word has the same primitive root as the word. -/
@[simp]
theorem primitiveRoot_flatten_replicate {u : List α} {k : ℕ} (hk : k ≠ 0) :
    ((replicate k u).flatten).primitiveRoot = u.primitiveRoot := by
  by_cases hu : u = []
  · simp [hu]
  obtain ⟨m, hm⟩ := exists_eq_flatten_replicate_primitiveRoot u
  refine (primitiveRoot_eq_iff (by simpa [hk] using hu)).2
    ⟨isPrimitive_primitiveRoot hu, k * m, ?_⟩
  conv_lhs => rw [hm]
  exact flatten_replicate_flatten_replicate _ _ _

@[simp]
theorem primitiveRoot_primitiveRoot (w : List α) :
    w.primitiveRoot.primitiveRoot = w.primitiveRoot := by
  by_cases hw : w = []
  · simp [hw]
  · exact (isPrimitive_primitiveRoot hw).primitiveRoot_eq

/-- The length of the primitive root of a word divides the length of the word. -/
theorem length_primitiveRoot_dvd (w : List α) : w.primitiveRoot.length ∣ w.length := by
  obtain ⟨k, hk⟩ := exists_eq_flatten_replicate_primitiveRoot w
  refine ⟨k, ?_⟩
  conv_lhs => rw [hk]
  simp [Nat.mul_comm]

/-- A word is the power of its primitive root with exponent the ratio of the two lengths. -/
@[simp]
theorem flatten_replicate_primitiveRoot (w : List α) :
    (replicate (w.length / w.primitiveRoot.length) w.primitiveRoot).flatten = w := by
  by_cases hw : w = []
  · simp [hw]
  obtain ⟨k, hk⟩ := exists_eq_flatten_replicate_primitiveRoot w
  have hpos := length_pos_iff.2 (isPrimitive_primitiveRoot hw).ne_nil
  have hlen : w.length = k * w.primitiveRoot.length := by
    conv_lhs => rw [hk]
    simp
  rw [hlen, Nat.mul_div_cancel _ hpos, ← hk]

/-- The exponent of a word as a power of its primitive root is `0` only for the empty word. -/
theorem length_div_length_primitiveRoot_eq_zero_iff {w : List α} :
    w.length / w.primitiveRoot.length = 0 ↔ w = [] := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa [h] using w.flatten_replicate_primitiveRoot.symm

/-- The word `uᵏ` is a power of its primitive root with exponent `k` times that of `u`. -/
theorem length_div_length_primitiveRoot_flatten_replicate (k : ℕ) (u : List α) :
    (replicate k u).flatten.length / (replicate k u).flatten.primitiveRoot.length =
      k * (u.length / u.primitiveRoot.length) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [primitiveRoot_flatten_replicate hk, ← Nat.mul_div_assoc _ u.length_primitiveRoot_dvd]
  simp

/-- Rotating a word rotates its primitive root by the same amount. -/
@[simp]
theorem primitiveRoot_rotate (w : List α) (k : ℕ) :
    (w.rotate k).primitiveRoot = w.primitiveRoot.rotate k := by
  by_cases hw : w = []
  · simp [hw]
  obtain ⟨m, hm⟩ := exists_eq_flatten_replicate_primitiveRoot w
  refine (primitiveRoot_eq_iff (by simpa using hw)).2
    ⟨isPrimitive_rotate_iff.2 (isPrimitive_primitiveRoot hw), m, ?_⟩
  conv_lhs => rw [hm]
  exact rotate_flatten_replicate _ _ _

/-- The primitive roots of cyclically conjugate words are cyclically conjugate. -/
theorem IsRotated.primitiveRoot {l l' : List α} (h : l ~r l') :
    l.primitiveRoot ~r l'.primitiveRoot := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, (primitiveRoot_rotate l k).symm⟩

/-- An injective map of alphabets preserves and reflects primitive words. -/
@[simp]
theorem isPrimitive_map_iff {f : α → β} (hf : f.Injective) {w : List α} :
    (w.map f).IsPrimitive ↔ w.IsPrimitive := by
  simp only [isPrimitive_iff]
  refine not_congr ⟨fun ⟨u, n, hn, h⟩ ↦ ?_, fun ⟨u, n, hn, h⟩ ↦ ⟨u.map f, n, hn, by simp [h]⟩⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, v', rfl, rfl, -⟩ : ∃ v v', w = v ++ v' ∧ v.map f = u ∧ _ :=
    map_eq_append_iff.1 (h.trans (by rw [replicate_succ, flatten_cons]))
  exact ⟨v, n + 1, hn, hf.list_map (h.trans (by simp))⟩

/-- The primitive root commutes with injective maps of alphabets. -/
@[simp]
theorem primitiveRoot_map {f : α → β} (hf : f.Injective) (w : List α) :
    (w.map f).primitiveRoot = w.primitiveRoot.map f := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  obtain ⟨k, hk⟩ := exists_eq_flatten_replicate_primitiveRoot w
  refine (primitiveRoot_eq_iff (by simpa using hw)).2
    ⟨(isPrimitive_map_iff hf).2 (isPrimitive_primitiveRoot hw), k, ?_⟩
  conv_lhs => rw [hk]
  simp

/-- The primitive root of a word is as long as the word exactly when the word is empty or
primitive. -/
@[simp]
theorem length_primitiveRoot_eq_length_iff {w : List α} :
    w.primitiveRoot.length = w.length ↔ w = [] ∨ w.IsPrimitive := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  rw [or_iff_right hw, ← primitiveRoot_eq_self_iff hw]
  refine ⟨fun h ↦ ?_, congrArg length⟩
  simpa [h, Nat.div_self (length_pos_iff.2 hw)] using flatten_replicate_primitiveRoot w

/-- A word of natural numbers whose sum is coprime to its length is primitive. The converse fails
for `[0, 2]`. -/
theorem isPrimitive_of_coprime_sum_length {w : List ℕ} (h : w.sum.Coprime w.length) :
    w.IsPrimitive := by
  rintro ⟨u, n, hn, rfl⟩
  have := Nat.eq_one_of_dvd_coprimes h (k := n) (by simp) (by simp)
  lia

/-- A word whose letters sum to one less than its length is primitive. By
`List.nodup_cyclicPermutations_iff` this says that its rotations by the indices below its length are
pairwise distinct words. -/
theorem isPrimitive_of_sum_add_one_eq_length {w : List ℕ} (hw : w.sum + 1 = w.length) :
    w.IsPrimitive :=
  isPrimitive_of_coprime_sum_length (by simp [← hw])

/-! ### Counting the distinct rotations of a word -/

/-- The rotations of a nonempty word by `i` and by `j` are equal exactly when `i` and `j` are
congruent modulo the length of its primitive root. For the empty word this fails, since that length
is `0` and all rotations are equal. -/
theorem rotate_eq_rotate_iff_modEq_length_primitiveRoot {w : List α} (hw : w ≠ []) {i j : ℕ} :
    w.rotate i = w.rotate j ↔ i ≡ j [MOD w.primitiveRoot.length] := by
  rw [← rotate_eq_rotate_iff_modEq (isPrimitive_iff.1 (isPrimitive_primitiveRoot hw)),
    ← primitiveRoot_rotate, ← primitiveRoot_rotate]
  refine ⟨congrArg primitiveRoot, fun h ↦ ?_⟩
  rw [← flatten_replicate_primitiveRoot (w.rotate i), h]
  simpa using flatten_replicate_primitiveRoot (w.rotate j)

/-- Each cyclic conjugate `v` of a word `w` is the rotation of `w` by `|w| / |t|` of the indices
`i < |w|`, where `t` is the primitive root of `w`. For the empty word both sides are `0`. -/
theorem IsRotated.card_filter_rotate_eq [DecidableEq α] {w v : List α} (h : w ~r v) :
    ((Finset.range w.length).filter fun i ↦ w.rotate i = v).card =
      w.length / w.primitiveRoot.length := by
  obtain ⟨k, rfl⟩ := h
  rcases eq_or_ne w [] with rfl | hw
  · simp
  simp only [rotate_eq_rotate_iff_modEq_length_primitiveRoot hw]
  rw [← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card _ (length_pos_iff.2 (isPrimitive_primitiveRoot hw).ne_nil),
    Nat.mod_eq_zero_of_dvd (length_primitiveRoot_dvd w)]
  simp

/-- The number of indices `i < |w|` for which the rotation `w.rotate i` satisfies `P` is
`|w| / |t|` times the number of distinct cyclic conjugates of `w` that satisfy `P`, where `t` is the
primitive root of `w`. -/
theorem card_filter_rotate (w : List α) (P : List α → Prop) [DecidablePred P] :
    ((Finset.range w.length).filter fun i ↦ P (w.rotate i)).card =
      {v | w ~r v ∧ P v}.ncard * (w.length / w.primitiveRoot.length) := by
  classical
  rcases eq_or_ne w [] with rfl | hw
  · simp
  set s := (Finset.range w.length).filter fun i ↦ P (w.rotate i)
  have hset : {v | w ~r v ∧ P v} = s.image w.rotate := by
    ext v
    simp only [s, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_range,
      Set.mem_image]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩
      exact ⟨i % w.length, ⟨Nat.mod_lt _ (length_pos_iff.2 hw), by rwa [rotate_mod]⟩, rotate_mod ..⟩
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_card_image w.rotate s]
  refine Finset.sum_const_nat fun v hv ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
  rw [← (IsRotated.forall w i).symm.card_filter_rotate_eq, Finset.filter_filter]
  -- an index `j` with `w.rotate j = w.rotate i` satisfies the condition of `s`, as `i` does
  exact congrArg _ <| Finset.filter_congr fun j _ ↦
    and_iff_right_of_imp fun h ↦ h ▸ (Finset.mem_filter.1 hi).2

/-- The number of distinct cyclic conjugates of a nonempty word is the length of its primitive
root. The empty word has one, itself. -/
theorem ncard_setOf_isRotated {w : List α} (hw : w ≠ []) :
    {v | w ~r v}.ncard = w.primitiveRoot.length := by
  have h : w.length = {v | w ~r v}.ncard * (w.length / w.primitiveRoot.length) := by
    simpa using card_filter_rotate w fun _ ↦ True
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero (length_div_length_primitiveRoot_eq_zero_iff.not.2 hw)) ?_
  rw [← h, Nat.mul_div_cancel' (length_primitiveRoot_dvd w)]

/-- The rotations of a word of length `n` by `0, …, n - 1` are pairwise distinct exactly when the
word is empty or primitive. -/
@[simp]
theorem nodup_cyclicPermutations_iff {w : List α} :
    w.cyclicPermutations.Nodup ↔ w = [] ∨ w.IsPrimitive := by
  classical
  rcases eq_or_ne w [] with rfl | hw
  · simp
  have hset : {v | w ~r v} = w.cyclicPermutations.toFinset := by
    ext v
    simp [isRotated_comm]
  have hcard : w.cyclicPermutations.dedup.length = w.primitiveRoot.length := by
    rw [← card_toFinset, ← Set.ncard_coe_finset, ← hset, ncard_setOf_isRotated hw]
  rw [nodup_iff_length_dedup_eq, hcard, length_cyclicPermutations_of_ne_nil w hw,
    length_primitiveRoot_eq_length_iff]

/-- **Words of length `n` are powers of primitive words.** For `n ≠ 0`, sending a word of length
`n` to its primitive root `t`, and a primitive word `t` whose length divides `n` to its power
`t^(n / |t|)`, are mutually inverse: the words of length `n` correspond to the pairs of a divisor
`d` of `n` and a primitive word of length `d`. -/
noncomputable def lengthEqEquivSigmaIsPrimitive {n : ℕ} (hn : n ≠ 0) :
    {w : List α // w.length = n} ≃
      Σ d : n.divisors, {t : List α // t.length = d ∧ t.IsPrimitive} where
  toFun w := ⟨⟨w.val.primitiveRoot.length, Nat.mem_divisors.2
      ⟨by simpa only [w.property] using length_primitiveRoot_dvd w.val, hn⟩⟩,
    w.val.primitiveRoot, rfl, isPrimitive_primitiveRoot fun h ↦ hn (by simp [← w.property, h])⟩
  invFun t := ⟨(replicate (n / t.fst) t.snd.val).flatten, by
    simp [t.snd.property.1, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors t.fst.property)]⟩
  left_inv w := Subtype.ext <| by
    simpa only [w.property] using flatten_replicate_primitiveRoot w.val
  right_inv t := by
    have hd : n / t.fst ≠ 0 := (Nat.div_pos (Nat.divisor_le t.fst.property)
      (Nat.pos_of_mem_divisors t.fst.property)).ne'
    have hroot : ((replicate (n / t.fst) t.snd.val).flatten).primitiveRoot = t.snd.val :=
      t.snd.property.2.primitiveRoot_flatten_replicate hd
    exact Sigma.subtype_ext (Subtype.ext (by simp only [hroot, t.snd.property.1])) hroot

@[simp]
theorem coe_lengthEqEquivSigmaIsPrimitive_apply_fst {n : ℕ} (hn : n ≠ 0)
    (w : {w : List α // w.length = n}) :
    ((lengthEqEquivSigmaIsPrimitive hn w).fst : ℕ) = w.val.primitiveRoot.length :=
  (rfl)

@[simp]
theorem coe_lengthEqEquivSigmaIsPrimitive_apply_snd {n : ℕ} (hn : n ≠ 0)
    (w : {w : List α // w.length = n}) :
    ((lengthEqEquivSigmaIsPrimitive hn w).snd : List α) = w.val.primitiveRoot :=
  (rfl)

@[simp]
theorem coe_lengthEqEquivSigmaIsPrimitive_symm_apply {n : ℕ} (hn : n ≠ 0)
    (t : Σ d : n.divisors, {t : List α // t.length = d ∧ t.IsPrimitive}) :
    ((lengthEqEquivSigmaIsPrimitive hn).symm t : List α) =
      (replicate (n / t.fst) t.snd.val).flatten :=
  (rfl)

/-- **Counting primitive words.** For `n ≠ 0`, the numbers of primitive words of length `d` over
a finite alphabet `α`, summed over the divisors `d` of `n`, give the number `|α|ⁿ` of all words of
length `n`. Words of length `d` are written as `List.ofFn f` for `f : Fin d → α`. -/
theorem sum_divisors_card_isPrimitive [Finite α] {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, Nat.card {f : Fin d → α // (ofFn f).IsPrimitive} = Nat.card α ^ n := by
  -- `List.Vector α d` is by definition the subtype of the lists of length `d`
  have hvec (d : ℕ) : {l : List α // l.length = d} ≃ (Fin d → α) := Equiv.vectorEquivFin α d
  -- a function `Fin d → α` whose list has property `p` is a list of length `d` with property `p`
  have hcard (d : ℕ) (p : List α → Prop) :
      Nat.card {f : Fin d → α // p (ofFn f)} = Nat.card {l : List α // l.length = d ∧ p l} := by
    refine Nat.card_congr (((Equiv.vectorEquivFin α d).symm.subtypeEquiv
      (q := fun l : {l : List α // l.length = d} ↦ p l.val) fun f ↦ ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun l : List α ↦ l.length = d) p))
    -- `(Equiv.vectorEquivFin α d).symm f` is `List.Vector.ofFn f` by definition
    exact iff_of_eq (congrArg p (Vector.toList_ofFn f).symm)
  have hfin (d : ℕ) : Finite {l : List α // l.length = d ∧ l.IsPrimitive} := by
    have : Finite {l : List α // l.length = d} := Finite.of_equiv _ (hvec d).symm
    refine Finite.of_injective (fun l ↦ (⟨l.val, l.property.1⟩ : {l : List α // l.length = d}))
      fun l l' h ↦ Subtype.ext ?_
    simpa using h
  rw [Finset.sum_congr rfl fun d _ ↦ hcard d IsPrimitive, ← Finset.sum_coe_sort n.divisors
    (fun d ↦ Nat.card {l : List α // l.length = d ∧ l.IsPrimitive}), ← Nat.card_sigma,
    ← Nat.card_congr (lengthEqEquivSigmaIsPrimitive hn), Nat.card_congr (hvec n)]
  simp [Nat.card_fun]

end List

namespace Cycle
variable {α : Type*}

/-- The *period* of a cyclic word: the length of the primitive root of any of the words which
represent it. The period of the empty word is `0`. -/
noncomputable def period : Cycle α → ℕ :=
  Quotient.lift (fun w ↦ w.primitiveRoot.length) fun _ _ h ↦ h.primitiveRoot.perm.length_eq

/-- The period of the cyclic word of `w` is the length of the primitive root of `w`. -/
@[simp]
theorem period_coe (w : List α) : (w : Cycle α).period = w.primitiveRoot.length := (rfl)

@[simp]
theorem period_nil : (nil : Cycle α).period = 0 := by
  rw [← coe_nil, period_coe, List.primitiveRoot_nil, List.length_nil]

/-- Only the empty cyclic word has period `0`. -/
@[simp]
theorem period_eq_zero_iff {ω : Cycle α} : ω.period = 0 ↔ ω = nil := by
  induction ω using Quotient.inductionOn with
  | h w => simp

/-- The period of a cyclic word divides its length. -/
theorem period_dvd_length (ω : Cycle α) : ω.period ∣ ω.length := by
  induction ω using Quotient.inductionOn with
  | h w => exact w.length_primitiveRoot_dvd

/-- A cyclic word other than the empty one is represented by as many words as its period. The empty
cyclic word has period `0`, but it is represented by one word, the empty one. -/
theorem ncard_setOf_coe_eq {ω : Cycle α} (hω : ω ≠ nil) :
    {w : List α | (w : Cycle α) = ω}.ncard = ω.period := by
  obtain ⟨w, rfl⟩ : ∃ w : List α, (w : Cycle α) = ω := Quotient.exists_rep ω
  rw [period_coe, ← List.ncard_setOf_isRotated (by simpa using hω)]
  simp only [coe_eq_coe, List.isRotated_comm]

/-- The period does not change under injective maps of alphabets. -/
@[simp]
theorem period_map {β : Type*} {f : α → β} (hf : f.Injective) (ω : Cycle α) :
    (ω.map f).period = ω.period := by
  induction ω using Quotient.inductionOn with
  | h w => simp [List.primitiveRoot_map hf]

end Cycle
