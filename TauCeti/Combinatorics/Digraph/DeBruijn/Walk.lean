/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn.Arrows
public import TauCeti.Combinatorics.Network.Walk

/-!
# Walks in the de Bruijn graph as words

A walk in the de Bruijn graph on words of length `n` is determined by its source and the letters
it appends, and every word of input letters is read along a walk (`arrowWalkEquiv`). The arrow
traversed at step `i` is the word of length `n + 1` at positions `i, …, i + n` of the source
followed by the letters of the walk (`arrowEquivWord_getElem_arrows`).
-/

public section

open Function

namespace TauCeti.DeBruijn

variable {α : Type*} {n : ℕ}

/-- The input letters read along a walk in the de Bruijn graph, in order. -/
def letters {s t : Fin n → α} (c : ArrowWalk Hom s t) : List α :=
  c.arrows.map fun e ↦ e.2.2.val

/-- The letters of a walk are the letters of its arrows. -/
theorem letters_def {s t : Fin n → α} (c : ArrowWalk Hom s t) :
    letters c = c.arrows.map fun e ↦ e.2.2.val :=
  (rfl)

/-- The `i`th letter of a walk is the letter of its `i`th arrow. -/
@[simp]
theorem getElem_letters {s t : Fin n → α} (c : ArrowWalk Hom s t) {i : ℕ}
    (hi : i < (letters c).length) :
    (letters c)[i] = (c.arrows[i]'(by simpa [letters_def] using hi)).2.2.val := by
  simp [letters_def]

/-- The walk of length zero reads no letters. -/
@[simp]
theorem letters_nil (s : Fin n → α) : letters (ArrowWalk.nil s : ArrowWalk Hom s s) = [] := by
  simp [letters]

/-- Extending a walk by an arrow appends the letter of that arrow. -/
@[simp]
theorem letters_cons {s t u : Fin n → α} (c : ArrowWalk Hom s t) (e : Hom t u) :
    letters (c.cons e) = letters c ++ [e.val] := by
  simp [letters]

/-- A walk reads one letter per arrow. -/
@[simp]
theorem length_letters {s t : Fin n → α} (c : ArrowWalk Hom s t) :
    (letters c).length = c.length := by
  simp [letters, ArrowWalk.length_arrows]

/-- Reading the letters of a walk takes the register from the source of the walk to its
target. -/
@[simp]
theorem foldl_step_letters {s t : Fin n → α} (c : ArrowWalk Hom s t) :
    (letters c).foldl step s = t := by
  induction c with
  | nil => simp
  | cons p e ih => simpa [ih] using e.property

/-- A walk in the de Bruijn graph is determined by its endpoints and its letters. -/
theorem letters_injective {s t : Fin n → α} :
    Injective (letters : ArrowWalk Hom s t → List α) := by
  intro c c' h
  induction c with
  | nil =>
    cases c' with
    | nil => rfl
    | cons p' e' => simp at h
  | cons p e ih =>
    cases c' with
    | nil => simp at h
    | cons p' e' =>
      simp only [letters_cons] at h
      obtain ⟨hp, he⟩ := List.append_inj' h rfl
      obtain rfl : _ = _ := (foldl_step_letters p).symm.trans (hp ▸ foldl_step_letters p')
      obtain rfl := ih hp
      obtain rfl := Subtype.ext (List.singleton_inj.mp he)
      rfl

/-- Every input word is read along a walk from any register state. -/
private theorem exists_letters_eq (s : Fin n → α) (l : List α) :
    ∃ c : ArrowWalk Hom s (l.foldl step s), letters c = l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨ArrowWalk.nil s, by simp⟩
  | append_singleton l a ih =>
    obtain ⟨c, hc⟩ := ih
    rw [List.foldl_append]
    exact ⟨c.cons ⟨a, rfl⟩, by simp [hc]⟩

/-- Walks in the de Bruijn graph from `s` to `t` are the input words taking the register from
`s` to `t`. -/
noncomputable def arrowWalkEquiv (s t : Fin n → α) :
    ArrowWalk Hom s t ≃ {l : List α // l.foldl step s = t} :=
  Equiv.ofBijective (fun c ↦ ⟨letters c, foldl_step_letters c⟩)
    ⟨fun _ _ h ↦ letters_injective (congrArg Subtype.val h), fun ⟨l, hl⟩ ↦ by
      subst hl
      obtain ⟨c, hc⟩ := exists_letters_eq s l
      exact ⟨c, Subtype.ext hc⟩⟩

@[simp]
theorem arrowWalkEquiv_apply_coe {s t : Fin n → α} (c : ArrowWalk Hom s t) :
    (arrowWalkEquiv s t c : List α) = letters c :=
  (rfl)

@[simp]
theorem letters_arrowWalkEquiv_symm_apply {s t : Fin n → α}
    (l : {l : List α // l.foldl step s = t}) :
    letters ((arrowWalkEquiv s t).symm l) = l := by
  rw [← arrowWalkEquiv_apply_coe, Equiv.apply_symm_apply]

/-- The `i`th arrow of a walk from `s` leaves the register reached after its first `i` letters,
by its `i`th letter. -/
private theorem arrowEquivWord_getElem_arrows_eq_snoc {s t : Fin n → α} (c : ArrowWalk Hom s t)
    {i : ℕ} (hi : i < c.arrows.length) :
    arrowEquivWord c.arrows[i] = Fin.snoc (((letters c).take i).foldl step s)
      ((letters c)[i]'(by simpa [letters] using hi)) := by
  induction c with
  | nil => simp at hi
  | cons p e ih =>
    simp only [ArrowWalk.arrows_cons, List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hi' : i < (letters p).length := by simpa [letters] using hi
      simp only [ArrowWalk.arrows_cons, List.getElem_append_left hi, ih hi, letters_cons,
        List.getElem_append_left hi', List.take_append_of_le_length hi'.le]
    · have hl : (ArrowWalk.arrows p).length = (letters p).length := by simp [letters]
      simp [hl]

/-- The word of length `n + 1` of the `i`th arrow of a walk from `s` consists of the letters at
positions `i, …, i + n` of the initial register `s` followed by the letters of the walk. -/
theorem arrowEquivWord_getElem_arrows {s t : Fin n → α} (c : ArrowWalk Hom s t) {i : ℕ}
    (hi : i < c.arrows.length) (j : Fin (n + 1)) :
    arrowEquivWord c.arrows[i] j =
      (List.ofFn s ++ letters c)[i + j]'(by
        simp only [ArrowWalk.length_arrows] at hi; simp; omega) := by
  rw [arrowEquivWord_getElem_arrows_eq_snoc]
  induction j using Fin.lastCases with
  | last => simp [List.getElem_append_right]
  | cast j =>
    rw [Fin.snoc_castSucc, foldl_step_apply]
    have hi' : i < (letters c).length := by simpa [letters] using hi
    have : List.ofFn s ++ (letters c).take i = (List.ofFn s ++ letters c).take (n + i) := by
      rw [List.take_append, List.take_of_length_le (l := List.ofFn s) (by simp)]
      simp
    simp only [this, List.getElem_take, List.length_take, Fin.val_castSucc]
    congr 1
    omega

end TauCeti.DeBruijn
