/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Basic

/-!
# Consecutive intervals

A list `L` of pairs `(a, b)`, read as the intervals `[a, b]`, is *consecutive from `u` to `v`*
(`List.IsConsecutive L u v`) when the first interval starts at `u`, each interval starts where the
previous one ends, and the last one ends at `v`. This is the single list equation
`L.map Prod.fst ++ [v] = u :: L.map Prod.snd`, which is convenient to transport along `List.map`
and to split along `List.append`.

## Main results

* `List.IsConsecutive.append`, `List.IsConsecutive.map`: gluing and transporting consecutive lists.
* `List.IsConsecutive.getElem_snd_eq`, `List.IsConsecutive.fst_head`,
  `List.IsConsecutive.snd_getLast`: the endpoints of consecutive intervals match up.
* `List.IsConsecutive.le_fst_and_snd_le`, `List.IsConsecutive.pairwise_snd_le_fst`: consecutive
  intervals with `a ≤ b` lie in `[u, v]` and are listed from left to right.
* `List.IsConsecutive.exists_append`: consecutive intervals from `u` to `v`, none of which contains
  a given `w ∈ [u, v]` in its interior, split at `w`.
-/

public section

namespace List

variable {α β : Type*} {L A B : List (α × α)} {u v u' v' w : α}

/-- A list `L` of pairs `(a, b)`, read as the intervals `[a, b]`, is *consecutive from `u` to `v`*
when `[a₀, …, aₖ, v] = [u, b₀, …, bₖ]` for `L = [(a₀, b₀), …, (aₖ, bₖ)]`: the first interval starts
at `u`, each interval starts where the previous one ends, and the last one ends at `v`. The empty
list is consecutive from `u` to `u`. -/
def IsConsecutive (L : List (α × α)) (u v : α) : Prop :=
  L.map Prod.fst ++ [v] = u :: L.map Prod.snd

theorem isConsecutive_iff : L.IsConsecutive u v ↔ L.map Prod.fst ++ [v] = u :: L.map Prod.snd :=
  Iff.rfl

@[simp]
theorem isConsecutive_nil : ([] : List (α × α)).IsConsecutive u v ↔ u = v := by
  simp [isConsecutive_iff, eq_comm]

@[simp]
theorem isConsecutive_cons {I : α × α} :
    (I :: L).IsConsecutive u v ↔ I.1 = u ∧ L.IsConsecutive I.2 v := by
  simp [isConsecutive_iff]

namespace IsConsecutive

/-- Consecutive intervals from `u` to `w` followed by consecutive intervals from `w` to `v` are
consecutive from `u` to `v`. -/
theorem append (hA : A.IsConsecutive u w) (hB : B.IsConsecutive w v) :
    (A ++ B).IsConsecutive u v := by
  induction A generalizing u with
  | nil => rwa [isConsecutive_nil.1 hA]
  | cons I A ih =>
    rw [isConsecutive_cons] at hA
    exact isConsecutive_cons.2 ⟨hA.1, ih hA.2⟩

/-- The image of consecutive intervals under a map applied to both endpoints is consecutive. -/
theorem map (f : α → β) (h : L.IsConsecutive u v) :
    (L.map (Prod.map f f)).IsConsecutive (f u) (f v) := by
  rw [isConsecutive_iff] at *
  simpa [Function.comp_def] using congrArg (List.map f) h

/-- The first of nonempty consecutive intervals from `u` to `v` starts at `u`. -/
theorem fst_head (h : L.IsConsecutive u v) (hL : L ≠ []) : (L.head hL).1 = u := by
  obtain ⟨I, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  exact (isConsecutive_cons.1 h).1

/-- Each interval of a consecutive list ends where the next one starts. -/
theorem getElem_snd_eq (h : L.IsConsecutive u v) {i : ℕ} (hi : i + 1 < L.length) :
    L[i].2 = L[i + 1].1 := by
  induction L generalizing u i with
  | nil => simp at hi
  | cons I L ih =>
    rw [isConsecutive_cons] at h
    cases i with
    | zero =>
      have hL : L ≠ [] := by rintro rfl; simp at hi
      simpa [List.head_eq_getElem] using (h.2.fst_head hL).symm
    | succ i => simpa using ih h.2 (by simpa using hi)

/-- The last of nonempty consecutive intervals from `u` to `v` ends at `v`. -/
theorem snd_getLast (h : L.IsConsecutive u v) (hL : L ≠ []) : (L.getLast hL).2 = v := by
  induction L generalizing u with
  | nil => exact absurd rfl hL
  | cons I L ih =>
    rw [isConsecutive_cons] at h
    cases L with
    | nil => simpa using isConsecutive_nil.1 h.2
    | cons J L => simpa using ih h.2 (List.cons_ne_nil J L)

/-- A nonempty list of consecutive intervals determines the points `u` and `v` that it joins. -/
theorem eq_and_eq (h : L.IsConsecutive u v) (h' : L.IsConsecutive u' v') (hL : L ≠ []) :
    u = u' ∧ v = v' :=
  ⟨(h.fst_head hL).symm.trans (h'.fst_head hL), (h.snd_getLast hL).symm.trans (h'.snd_getLast hL)⟩

/-- Consecutive intervals `[a, b]` with `a ≤ b` from `u` to `v` lie in `[u, v]`. -/
theorem le_fst_and_snd_le [Preorder α] (hle : ∀ I ∈ L, I.1 ≤ I.2) (h : L.IsConsecutive u v) :
    ∀ I ∈ L, u ≤ I.1 ∧ I.2 ≤ v := by
  induction L generalizing u with
  | nil => simp
  | cons I L ih =>
    rw [isConsecutive_cons] at h
    have hL := ih (fun J hJ ↦ hle J (List.mem_cons_of_mem I hJ)) h.2
    have hI := hle I List.mem_cons_self
    have hIv : I.2 ≤ v := by
      cases L with
      | nil => exact (isConsecutive_nil.1 h.2).le
      | cons J L =>
        have hJ := hL J List.mem_cons_self
        exact hJ.1.trans ((hle J (List.mem_cons_of_mem I List.mem_cons_self)).trans hJ.2)
    rintro J (_ | ⟨_, hJ⟩)
    · exact ⟨h.1.ge, hIv⟩
    · exact ⟨h.1.symm.le.trans (hI.trans (hL J hJ).1), (hL J hJ).2⟩

/-- Consecutive intervals `[a, b]` with `a ≤ b` are listed from left to right: each one ends
before every later one starts. -/
theorem pairwise_snd_le_fst [Preorder α] (hle : ∀ I ∈ L, I.1 ≤ I.2) (h : L.IsConsecutive u v) :
    L.Pairwise fun I J ↦ I.2 ≤ J.1 := by
  induction L generalizing u with
  | nil => exact List.Pairwise.nil
  | cons I L ih =>
    rw [isConsecutive_cons] at h
    have hle' : ∀ J ∈ L, J.1 ≤ J.2 := fun J hJ ↦ hle J (List.mem_cons_of_mem I hJ)
    exact List.Pairwise.cons (fun J hJ ↦ (h.2.le_fst_and_snd_le hle' J hJ).1) (ih hle' h.2)

/-- Consecutive intervals `[a, b]` with `a < b` start at strictly increasing points. -/
theorem pairwise_fst_lt [Preorder α] (hlt : ∀ I ∈ L, I.1 < I.2) (h : L.IsConsecutive u v) :
    (L.map Prod.fst).Pairwise (· < ·) :=
  List.pairwise_map.2 <| (h.pairwise_snd_le_fst fun I hI ↦ (hlt I hI).le).imp_of_mem
    fun hI _ hIJ ↦ (hlt _ hI).trans_le hIJ

/-- Consecutive intervals from `u` to `v`, none of which contains `w ∈ [u, v]` in its interior,
split into consecutive intervals from `u` to `w` followed by consecutive intervals from `w`
to `v`. -/
theorem exists_append [LinearOrder α] (huw : u ≤ w) (hwv : w ≤ v)
    (hw : ∀ I ∈ L, ¬(I.1 < w ∧ w < I.2)) (h : L.IsConsecutive u v) :
    ∃ A B, L = A ++ B ∧ A.IsConsecutive u w ∧ B.IsConsecutive w v := by
  induction L generalizing u with
  | nil =>
    obtain rfl : u = v := isConsecutive_nil.1 h
    obtain rfl := le_antisymm huw hwv
    exact ⟨[], [], rfl, isConsecutive_nil.2 rfl, isConsecutive_nil.2 rfl⟩
  | cons I L ih =>
    rcases huw.eq_or_lt with rfl | huw
    · exact ⟨[], I :: L, rfl, isConsecutive_nil.2 rfl, h⟩
    · rw [isConsecutive_cons] at h
      have hIw : I.2 ≤ w := not_lt.1 fun hwI ↦ hw I List.mem_cons_self ⟨h.1 ▸ huw, hwI⟩
      obtain ⟨A, B, rfl, hA, hB⟩ :=
        ih hIw (fun J hJ ↦ hw J (List.mem_cons_of_mem I hJ)) h.2
      exact ⟨I :: A, B, rfl, isConsecutive_cons.2 ⟨h.1, hA⟩, hB⟩

end IsConsecutive

end List
