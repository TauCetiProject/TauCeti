/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ListStatistics
import Mathlib.Data.List.Permutation
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Data.List.Count

/-!
# Foata's map on words

Foata's map `φ` rearranges the letters of a word over a linearly ordered type so that the major
index of the word becomes the number of inversions of its image: `inv(φ(w)) = maj(w)`. It is a
bijection, and restricts to a bijection of the finite set of rearrangements of a given word. This
is the reason why the major index and the number of inversions are equidistributed there.

Words are lists here, and at the end the map is carried over to words `w : Fin n → α` of fixed
length (`Tuple.foata`). The word `φ(w)` is built by adding the letters of `w` from left to right. To
add the letter `a` to the word `γ` obtained so far, cut `γ` after every letter greater than `a` if
its last letter is greater than `a`, and after every letter at most `a` otherwise; then move the
last letter of each block to the front of its block, and append `a`. Repeated letters are
allowed.

## Main definitions

* `List.foataStep γ a`: the word obtained from `γ` by adding the letter `a`.
* `List.foata l`: the image of the word `l` under Foata's map.
* `Tuple.foata w`: the image of the word `w : Fin n → α` under Foata's map, whose list of letters is
  `List.foata (List.ofFn w)`.

## Main results

* `List.foata_perm`: `foata l` is a rearrangement of `l`.
* `List.card_univ_inversions_get_foataStep`: a step adds `γ.length` inversions if the last letter of
  `γ` is greater than `a`, and none otherwise.
* `List.foataStep_left_injective`: a step by a fixed letter is injective.
* `List.foata_bijective`, `List.bijOn_foata_perm`: the map is a bijection, and restricts to a
  bijection of the rearrangements of each word.
* `List.filter_foata`: on a word with distinct letters, the map keeps the order of any two letters
  with no letter of the word strictly between them.
* `List.card_univ_inversions_get_foata`: `inv(φ(w)) = maj(w)`.
* `Tuple.foata_bijective`, `Tuple.card_univ_inversions_foata`: the same for words of fixed length.

## References

* D. Foata, *On the Netto inversion number of a sequence*, Proc. Amer. Math. Soc. 19 (1968),
  236–240.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, pp. 41–44.
* The definitions and the plan of the proofs follow `foataStep` and `foataList`
  (`EnumerativeCombinatorics/Definitions.lean`) and `foataList_perm`, `numInversions_foataStep`,
  `exists_foataShift_foataPred_eq_cons`, `foataStep_injective`, `foataList_injective`,
  `filter_foataShift_foataPred`, `invDescentSetWord_foataStep`, `invDescentSetWord_foataList` and
  `maj_get_eq_numInversions_foataList` (`EnumerativeCombinatorics/Permutation/MajorIndex.lean`) of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the second kind of cut is after the letters
  smaller than `a`, and the results on inversions and injectivity are for distinct letters. With the
  cut after the letters at most `a` they hold for all words. The order of the letters is recorded
  there by a set of ranks, the inverse descent set of the word; here it is recorded by the sublists
  of the word.
-/

public section

open Finset TauCeti

namespace List

variable {α : Type*} [LinearOrder α]

/-- One step of the **Foata map**, which adds the letter `a` to the word `γ`. If the last letter of
`γ` is greater than `a`, cut `γ` after every letter greater than `a`; otherwise cut it after every
letter at most `a`. Move the last letter of each block to the front of its block, and append
`a`. -/
def foataStep (γ : List α) (a : α) : List α :=
  (if a < γ.getLastD a then rotateBlocks (a < ·) γ else rotateBlocks (· ≤ a) γ) ++ [a]

/-- The **Foata map** on words: starting from the empty word, add the letters of `l` from left to
right by Foata steps. -/
def foata (l : List α) : List α :=
  l.foldl foataStep []

/-- The defining equation of `foataStep`. -/
theorem foataStep_def (γ : List α) (a : α) :
    γ.foataStep a =
      (if a < γ.getLastD a then rotateBlocks (a < ·) γ else rotateBlocks (· ≤ a) γ) ++ [a] :=
  (rfl)

/-- The defining equation of `foata`. -/
theorem foata_def (l : List α) : foata l = l.foldl foataStep [] :=
  (rfl)

/-- The Foata step when the last letter of `γ` is greater than `a`. -/
theorem foataStep_of_lt {γ : List α} {a : α} (h : a < γ.getLastD a) :
    γ.foataStep a = rotateBlocks (a < ·) γ ++ [a] := by
  rw [foataStep, ite_eq_left h]

/-- The Foata step when the last letter of `γ` is at most `a`, or `γ` is empty. -/
theorem foataStep_of_le {γ : List α} {a : α} (h : γ.getLastD a ≤ a) :
    γ.foataStep a = rotateBlocks (· ≤ a) γ ++ [a] := by
  rw [foataStep, ite_eq_right h.not_gt]

@[simp]
theorem foataStep_nil (a : α) : foataStep [] a = [a] := by
  simp [foataStep]

/-- The Foata step by `a` rearranges the word `γ ++ [a]`. -/
theorem foataStep_perm (γ : List α) (a : α) : (γ.foataStep a).Perm (γ ++ [a]) := by
  rw [foataStep]
  split_ifs <;> exact (rotateBlocks_perm _ γ).append_right [a]

@[simp]
theorem length_foataStep (γ : List α) (a : α) : (γ.foataStep a).length = γ.length + 1 := by
  simpa using (foataStep_perm γ a).length_eq

@[simp]
theorem mem_foataStep {γ : List α} {a x : α} : x ∈ γ.foataStep a ↔ x ∈ γ ∨ x = a := by
  simpa using (foataStep_perm γ a).mem_iff

@[simp]
theorem foataStep_ne_nil (γ : List α) (a : α) : γ.foataStep a ≠ [] :=
  ne_nil_of_mem (mem_foataStep.2 (Or.inr rfl))

@[simp]
theorem getLast?_foataStep (γ : List α) (a : α) : (γ.foataStep a).getLast? = some a := by
  rw [foataStep, getLast?_concat]

/-- The Foata step by `a` cuts `γ` after the letters on the same side of `a` as its last letter. -/
private theorem foataStep_eq_rotateBlocks_append (γ : List α) (a : α) :
    γ.foataStep a = rotateBlocks (fun x ↦ decide (a < x ↔ a < γ.getLastD a)) γ ++ [a] := by
  rcases lt_or_ge a (γ.getLastD a) with h | h
  · simp only [foataStep_of_lt h, h, iff_true]
  · simp only [foataStep_of_le h, h.not_gt, iff_false, not_lt]

private theorem forall_mem_getLast?_lt_iff (γ : List α) (a : α) :
    ∀ z ∈ γ.getLast?, decide (a < z ↔ a < γ.getLastD a) = true :=
  fun z hz ↦ by simp [Option.mem_def.1 hz]

/-- For a fixed letter `a`, the Foata step `γ ↦ γ.foataStep a` is injective. -/
theorem foataStep_left_injective (a : α) : Function.Injective fun γ : List α ↦ γ.foataStep a := by
  have hlast (γ : List α) := forall_mem_getLast?_lt_iff γ a
  intro γ γ' h
  simp only [foataStep_eq_rotateBlocks_append, append_left_inj] at h
  -- The first letter of the result is on that side of `a` too, so the side is the same for both.
  have hside : a < γ.getLastD a ↔ a < γ'.getLastD a := by
    have hhead := forall_mem_head?_rotateBlocks (countP_pos_of_forall_mem_getLast? (hlast γ))
    have hhead' := forall_mem_head?_rotateBlocks (countP_pos_of_forall_mem_getLast? (hlast γ'))
    rw [← h] at hhead'
    cases hr : rotateBlocks (fun x ↦ decide (a < x ↔ a < γ.getLastD a)) γ with
    | nil =>
      rw [rotateBlocks_eq_nil_iff.1 hr, rotateBlocks_eq_nil_iff.1 (h.symm.trans hr)]
    | cons z t =>
      rw [hr, head?_cons] at hhead hhead'
      exact (of_decide_eq_true (hhead z rfl)).symm.trans (of_decide_eq_true (hhead' z rfl))
  have hγ := hlast γ
  simp only [hside] at h hγ
  exact injOn_rotateBlocks _ hγ (hlast γ') h

@[simp]
theorem foataStep_left_inj {γ γ' : List α} {a : α} :
    γ.foataStep a = γ'.foataStep a ↔ γ = γ' :=
  (foataStep_left_injective a).eq_iff

/-- **The Foata step keeps the order of the letters on one side of `a`**: if the letters of `γ`
satisfying `q` are all greater than `a`, or all at most `a`, then the letters satisfying `q` come in
the same order in `γ.foataStep a` as in `γ ++ [a]`. -/
theorem filter_foataStep {γ : List α} {a : α} {q : α → Bool}
    (hq : ∀ x ∈ γ, ∀ y ∈ γ, q x = true → q y = true → (a < x ↔ a < y)) :
    (γ.foataStep a).filter q = (γ ++ [a]).filter q := by
  rw [foataStep_eq_rotateBlocks_append, filter_append, filter_append,
    filter_rotateBlocks (forall_mem_getLast?_lt_iff γ a) fun x hx y hy hqx hqy ↦
      decide_eq_decide.2 (iff_congr (hq x hx y hy hqx hqy) Iff.rfl)]

/-- **The Foata step and inversions**: if the last letter of `γ` is greater than `a`, the Foata step
by `a` adds one inversion for each letter of `γ`; otherwise it adds none. -/
theorem card_univ_inversions_get_foataStep (γ : List α) (a : α) :
    #(univ.inversions (γ.foataStep a).get) =
      #(univ.inversions γ.get) + if a < γ.getLastD a then γ.length else 0 := by
  have hlen := γ.length_eq_countP_add_countP (a < ·)
  simp only [decide_eq_true_eq, not_lt] at hlen
  split_ifs with h
  · have hrot := card_univ_inversions_get_rotateBlocks (p := (a < ·)) (c := 1) (l := γ)
      (fun x z hx hz ↦ by grind) (fun z hz ↦ by simpa [Option.mem_def.1 hz] using h)
    rw [foataStep_of_lt h, card_univ_inversions_get_append_singleton,
      (rotateBlocks_perm _ γ).countP_eq]
    simp only [← decide_not, not_lt] at hrot
    omega
  · have h := not_lt.1 h
    have hrot := card_univ_inversions_get_rotateBlocks (p := (· ≤ a)) (c := -1) (l := γ)
      (fun x z hx hz ↦ by grind) (fun z hz ↦ by simpa [Option.mem_def.1 hz] using h)
    rw [foataStep_of_le h, card_univ_inversions_get_append_singleton,
      (rotateBlocks_perm _ γ).countP_eq]
    simp only [← decide_not, not_le] at hrot
    omega

@[simp]
theorem foata_nil : foata ([] : List α) = [] := by
  rw [foata, foldl_nil]

@[simp]
theorem foata_append_singleton (l : List α) (a : α) :
    foata (l ++ [a]) = (foata l).foataStep a := by
  rw [foata, foata, foldl_concat]

@[simp]
theorem foata_singleton (a : α) : foata [a] = [a] := by
  simpa using foata_append_singleton [] a

/-- The Foata map rearranges the letters of a word. -/
theorem foata_perm (l : List α) : (foata l).Perm l := by
  induction l using reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [foata_append_singleton]
    exact (foataStep_perm _ a).trans (ih.append_right [a])

/-- The Foata map does not change the multiset of letters of a word. -/
@[simp]
theorem coe_foata (l : List α) : (foata l : Multiset α) = l :=
  Multiset.coe_eq_coe.2 (foata_perm l)

@[simp]
theorem length_foata (l : List α) : (foata l).length = l.length :=
  (foata_perm l).length_eq

@[simp]
theorem mem_foata {l : List α} {x : α} : x ∈ foata l ↔ x ∈ l :=
  (foata_perm l).mem_iff

@[simp]
theorem foata_eq_nil_iff {l : List α} : foata l = [] ↔ l = [] := by
  rw [← length_eq_zero_iff, length_foata, length_eq_zero_iff]

/-- The Foata map keeps the last letter of a word. -/
@[simp]
theorem getLast?_foata (l : List α) : (foata l).getLast? = l.getLast? := by
  rcases l.eq_nil_or_concat' with rfl | ⟨l, a, rfl⟩ <;> simp

/-- **The Foata map keeps the order of consecutive letters**: if the letters of `l` are distinct,
and no letter of `l` lies strictly between two letters satisfying `q`, then the letters satisfying
`q` come in the same order in `foata l` as in `l`. The word `1 0 1 0`, whose image is `1 1 0 0`,
shows that the letters have to be distinct. -/
theorem filter_foata {l : List α} (hl : l.Nodup) {q : α → Bool}
    (hq : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, q x = true → q y = true → ¬(x < z ∧ z < y)) :
    (foata l).filter q = l.filter q := by
  induction l using reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have ha : a ∉ l := by grind
    rw [foata_append_singleton, filter_foataStep, filter_append, filter_append,
      ih (nodup_append.1 hl).1 (by grind)]
    simp only [mem_foata]
    grind

/-- The Foata map is injective. -/
theorem foata_injective : Function.Injective (foata : List α → List α) := by
  intro l l' h
  induction l using reverseRecOn generalizing l' with
  | nil => exact (foata_eq_nil_iff.1 (h.symm.trans foata_nil)).symm
  | append_singleton l a ih =>
    rcases l'.eq_nil_or_concat' with rfl | ⟨l', a', rfl⟩
    · simp at h
    obtain rfl : a = a' := by simpa using congrArg getLast? h
    rw [foata_append_singleton, foata_append_singleton] at h
    rw [ih (foataStep_left_injective a h)]

@[simp]
theorem foata_inj {l l' : List α} : foata l = foata l' ↔ l = l' :=
  foata_injective.eq_iff

/-- The Foata map restricts to a bijection of the rearrangements of a word `l`. -/
theorem bijOn_foata_perm (l : List α) : Set.BijOn foata {m | Perm m l} {m | Perm m l} := by
  have hfin : {m | Perm m l}.Finite := by
    simpa only [mem_permutations] using finite_toSet l.permutations
  exact (hfin.injOn_iff_bijOn_of_mapsTo fun m hm ↦ (foata_perm m).trans hm).1
    foata_injective.injOn

/-- The Foata map is a bijection. -/
theorem foata_bijective : Function.Bijective (foata : List α → List α) :=
  ⟨foata_injective, fun l ↦
    let ⟨m, _, hm⟩ := (bijOn_foata_perm l).surjOn (Perm.refl l)
    ⟨m, hm⟩⟩

/-- **Foata's theorem**: the number of inversions of the image of a word under the Foata map is the
major index of the word. -/
@[simp]
theorem card_univ_inversions_get_foata (l : List α) :
    #(univ.inversions (foata l).get) = maj (descentSet l.get) := by
  induction l using reverseRecOn with
  | nil => simp [maj_def, descentSet_eq_empty_of_le_one]
  | append_singleton l a ih =>
    rw [maj_descentSet_get_append_singleton, foata_append_singleton,
      card_univ_inversions_get_foataStep, ih]
    simp

end List

/-! ### Foata's map on words of fixed length -/

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The **Foata map** on words `w : Fin n → α`: the word whose list of letters is the image of the
list of letters of `w` under `List.foata`. -/
def foata (w : Fin n → α) : Fin n → α :=
  fun i ↦ (List.ofFn w).foata[i]'(by simp)

/-- The letters of `Tuple.foata w` are those of `List.foata (List.ofFn w)`. -/
theorem foata_apply (w : Fin n → α) (i : Fin n) :
    foata w i = (List.ofFn w).foata[i]'(by simp) :=
  (rfl)

/-- The list of letters of `Tuple.foata w` is the image of the list of letters of `w` under
`List.foata`. -/
@[simp]
theorem ofFn_foata (w : Fin n → α) : List.ofFn (foata w) = (List.ofFn w).foata :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [foata_apply]

/-- The Foata map on words of length `n` is injective. -/
theorem foata_injective : Function.Injective (foata : (Fin n → α) → Fin n → α) := fun w w' h ↦
  List.ofFn_injective <| List.foata_injective <| by rw [← ofFn_foata, h, ofFn_foata]

/-- Two words of length `n` have the same image under the Foata map exactly when they are equal. -/
@[simp]
theorem foata_inj {w w' : Fin n → α} : foata w = foata w' ↔ w = w' :=
  foata_injective.eq_iff

/-- The Foata map is a bijection of the words of length `n`. -/
theorem foata_bijective : Function.Bijective (foata : (Fin n → α) → Fin n → α) := by
  refine ⟨foata_injective, fun w ↦ ?_⟩
  obtain ⟨l, hl⟩ := List.foata_bijective.surjective (List.ofFn w)
  obtain rfl : l.length = n := by simpa using congrArg List.length hl
  exact ⟨l.get, List.ofFn_injective (by rw [ofFn_foata, List.ofFn_get, hl])⟩

/-- **Foata's theorem** for words of length `n`: the number of inversions of the image of a word
under the Foata map is the major index of the word. -/
@[simp]
theorem card_univ_inversions_foata (w : Fin n → α) :
    #(univ.inversions (foata w)) = maj (descentSet w) := by
  -- A word and the list of its letters have the same statistics.
  have h (F : (Σ m, Fin m → α) → ℕ) (u : Fin n → α) :
      F ⟨_, (List.ofFn u).get⟩ = F ⟨n, u⟩ :=
    congrArg F (List.ofFn_inj'.1 (List.ofFn_get _))
  rw [← h (fun u ↦ #(univ.inversions u.2)), ← h (fun u ↦ maj (descentSet u.2)), ofFn_foata,
    List.card_univ_inversions_get_foata]

end Tuple
