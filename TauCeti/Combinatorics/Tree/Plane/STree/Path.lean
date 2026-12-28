/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# Plane trees as step sequences and as paths below the diagonal

The depth-first word of a plane tree ends with the letter `0`, and its other letters form a word
whose Łukasiewicz path starts and ends at `0` and never goes below `0`. Reading these letters as
steps gives two further encodings of the plane `S`-trees with `n` vertices and `m` leaves.

* A letter `k` becomes the integer `k - 1`. The result is a sequence of `n - 1` integers, each equal
  to `-1` or to `k - 1` with `k ∈ S`, with `m - 1` entries `-1`, nonnegative partial sums and total
  sum `0`. With the steps `(1, k - 1)` it is a lattice path from `(0, 0)` to `(n - 1, 0)` that never
  goes below the horizontal axis.
* A letter `0` becomes the step `(0, 1)`, and a letter `k ≥ 1` the step `(k - 1, 0)`. The result is
  a lattice path of `n - 1` steps from `(0, 0)` to `(m - 1, m - 1)` that never goes above the
  diagonal. After `j` steps the first coordinate exceeds the second by the height of the Łukasiewicz
  path at time `j`.

If `1 ∈ S`, the step `(0, 0)` occurs in the second encoding, so a path has to be read as a sequence
of steps, not as the set of its points.

## Main definitions

* `List.treeCodeToSteps` and `List.stepsToTreeCode`: from words to sequences of integers and back.
* `List.treeCodeToDiagPath` and `List.diagPathToTreeCode`: from words to paths below the diagonal
  and back.
* `TauCeti.PlaneTree.stepSeqs S n m` and `TauCeti.PlaneTree.diagPaths S n m`: the two sets of
  sequences of steps described above.

## Main results

* `TauCeti.PlaneTree.bijOn_treeCodeToSteps` and `TauCeti.PlaneTree.bijOn_treeCodeToDiagPath`: the
  two encodings are bijections from the words of the plane `S`-trees with `n` vertices and `m`
  leaves onto `stepSeqs S n m` and `diagPaths S n m`. The inverse maps are given by
  `TauCeti.PlaneTree.invOn_stepsToTreeCode` and `TauCeti.PlaneTree.invOn_diagPathToTreeCode`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press (2023),
  Proposition 6.2.1 (ii), (iv), (v), p. 184.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  §I.5.3, pp. 74–76, for Łukasiewicz paths.
-/

public section

namespace List

/-! ### The two encodings and their inverses -/

/-- The step sequence of a word: drop the last letter and subtract `1` from every other letter. -/
def treeCodeToSteps (w : List ℕ) : List ℤ :=
  w.dropLast.map fun k : ℕ ↦ (k : ℤ) - 1

theorem treeCodeToSteps_def (w : List ℕ) :
    w.treeCodeToSteps = w.dropLast.map fun k : ℕ ↦ (k : ℤ) - 1 := by
  rw [treeCodeToSteps]

@[simp] theorem treeCodeToSteps_append_singleton (u : List ℕ) (a : ℕ) :
    (u ++ [a]).treeCodeToSteps = u.map fun k : ℕ ↦ (k : ℤ) - 1 := by
  simp [treeCodeToSteps_def]

/-- The word of a step sequence: add `1` to every entry and append the letter `0`. -/
def stepsToTreeCode (l : List ℤ) : List ℕ :=
  l.map (fun e ↦ (e + 1).toNat) ++ [0]

theorem stepsToTreeCode_def (l : List ℤ) :
    l.stepsToTreeCode = l.map (fun e ↦ (e + 1).toNat) ++ [0] := by
  rw [stepsToTreeCode]

/-- The path of a word below the diagonal: drop the last letter, and replace a letter `0` by the
step `(0, 1)` and a letter `k ≥ 1` by the step `(k - 1, 0)`. -/
def treeCodeToDiagPath (w : List ℕ) : List (ℕ × ℕ) :=
  w.dropLast.map fun k : ℕ ↦ if k = 0 then (0, 1) else (k - 1, 0)

theorem treeCodeToDiagPath_def (w : List ℕ) :
    w.treeCodeToDiagPath = w.dropLast.map fun k : ℕ ↦ if k = 0 then (0, 1) else (k - 1, 0) := by
  rw [treeCodeToDiagPath]

@[simp] theorem treeCodeToDiagPath_append_singleton (u : List ℕ) (a : ℕ) :
    (u ++ [a]).treeCodeToDiagPath = u.map fun k : ℕ ↦ if k = 0 then (0, 1) else (k - 1, 0) := by
  simp [treeCodeToDiagPath_def]

/-- The word of a path with steps `(0, 1)` and `(i, 0)`: replace `(i, 0)` by the letter `i + 1` and
`(0, 1)` by the letter `0`, and append the letter `0`. -/
def diagPathToTreeCode (p : List (ℕ × ℕ)) : List ℕ :=
  p.map (fun s ↦ if s.2 = 0 then s.1 + 1 else 0) ++ [0]

theorem diagPathToTreeCode_def (p : List (ℕ × ℕ)) :
    p.diagPathToTreeCode = p.map (fun s ↦ if s.2 = 0 then s.1 + 1 else 0) ++ [0] := by
  rw [diagPathToTreeCode]

/-! ### Partial sums -/

private theorem sum_map_diagStep (u : List ℕ) :
    ((u.map fun k : ℕ ↦ if k = 0 then ((0, 1) : ℕ × ℕ) else (k - 1, 0)).sum.1 : ℤ) =
      (u.map fun k : ℕ ↦ (k : ℤ) - 1).sum + u.count 0 ∧
    (u.map fun k : ℕ ↦ if k = 0 then ((0, 1) : ℕ × ℕ) else (k - 1, 0)).sum.2 = u.count 0 := by
  induction u with
  | nil => simp
  | cons k u ih =>
    obtain ⟨h₁, h₂⟩ := ih
    obtain rfl | hk := eq_or_ne k 0
    · simp [h₁, h₂]
      omega
    · simp [hk, h₁, h₂]
      omega

/-- The partial sums of the step sequence of a word are the values of its Łukasiewicz path before
the last letter. -/
theorem sum_take_treeCodeToSteps {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    (w.treeCodeToSteps.take j).sum = w.lukasiewiczPath j := by
  rw [treeCodeToSteps_def, ← map_take, dropLast_eq_take, take_take, min_eq_left (by omega),
    lukasiewiczPath_def]

/-- After `j` steps, the first coordinate of the path of a word exceeds the second one by the value
of the Łukasiewicz path at time `j`. -/
theorem sum_take_treeCodeToDiagPath {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    ((w.treeCodeToDiagPath.take j).sum.1 : ℤ) - (w.treeCodeToDiagPath.take j).sum.2 =
      w.lukasiewiczPath j := by
  have h := sum_map_diagStep (w.take j)
  rw [treeCodeToDiagPath_def, ← map_take, dropLast_eq_take, take_take, min_eq_left (by omega),
    lukasiewiczPath_def]
  omega

end List

namespace TauCeti.PlaneTree

variable {S : Set ℕ} {n m : ℕ}

private theorem append_zero_mem_sCodes_iff {u : List ℕ} :
    u ++ [0] ∈ sCodes S n m ↔
      ((∀ j ≤ u.length, 0 ≤ u.lukasiewiczPath j) ∧ u.lukasiewiczPath u.length = 0) ∧
        u.length + 1 = n ∧ u.count 0 + 1 = m ∧ ∀ k ∈ u, k = 0 ∨ k ∈ S := by
  have h := List.isForestCode_append_zero_iff (u := u) (r := 0)
  rw [zero_add, Int.natCast_zero, neg_zero] at h
  simp only [mem_sCodes_iff, h, List.length_append, List.length_singleton, List.count_append,
    List.count_singleton_self, List.forall_mem_append, List.forall_mem_singleton, true_or, and_true]

private theorem exists_eq_append_zero_of_mem_sCodes {w : List ℕ} (hw : w ∈ sCodes S n m) :
    ∃ u, w = u ++ [0] :=
  ⟨_, (List.IsForestCode.dropLast_append_zero (r := 0) (mem_sCodes_iff.1 hw).1).symm⟩

/-! ### Step sequences -/

/-- The set of sequences of `n - 1` integers, each equal to `-1` or to `k - 1` with `k ∈ S`, with
exactly `m - 1` entries `-1`, all partial sums nonnegative and total sum `0`. -/
def stepSeqs (S : Set ℕ) (n m : ℕ) : Set (List ℤ) :=
  {l | l.length + 1 = n ∧ (∀ e ∈ l, e = -1 ∨ ∃ k ∈ S, e = (k : ℤ) - 1) ∧
    l.count (-1) + 1 = m ∧ (∀ j ≤ l.length, 0 ≤ (l.take j).sum) ∧ l.sum = 0}

@[simp] theorem mem_stepSeqs_iff {l : List ℤ} :
    l ∈ stepSeqs S n m ↔
      l.length + 1 = n ∧ (∀ e ∈ l, e = -1 ∨ ∃ k ∈ S, e = (k : ℤ) - 1) ∧
        l.count (-1) + 1 = m ∧ (∀ j ≤ l.length, 0 ≤ (l.take j).sum) ∧ l.sum = 0 := by
  rw [stepSeqs, Set.mem_ofPred_eq]

private theorem treeCodeToSteps_append_zero_mem_iff {u : List ℕ} :
    (u ++ [0]).treeCodeToSteps ∈ stepSeqs S n m ↔ u ++ [0] ∈ sCodes S n m := by
  have hcount : (u.map fun k : ℕ ↦ (k : ℤ) - 1).count (-1) = u.count 0 := by
    simpa using List.count_map_of_injective u (fun k : ℕ ↦ (k : ℤ) - 1)
      (fun a b h ↦ by dsimp only at h; omega) 0
  have hletter (k : ℕ) : ((k : ℤ) - 1 = -1 ∨ ∃ i ∈ S, (k : ℤ) - 1 = (i : ℤ) - 1) ↔
      k = 0 ∨ k ∈ S := by
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact .inl (by omega)
      · obtain rfl : k = i := by omega
        exact .inr hi
    · rintro (rfl | h)
      · exact .inl (by simp)
      · exact .inr ⟨k, h, rfl⟩
  simp only [append_zero_mem_sCodes_iff, mem_stepSeqs_iff, List.treeCodeToSteps_append_singleton,
    List.length_map, List.forall_mem_map, hcount, hletter, ← List.map_take,
    ← List.lukasiewiczPath_def]
  rw [List.lukasiewiczPath_def u u.length, List.take_length]
  tauto

/-- The map `List.stepsToTreeCode` inverts `List.treeCodeToSteps` on both sides, between the words
of plane `S`-trees and the step sequences. -/
theorem invOn_stepsToTreeCode (S : Set ℕ) (n m : ℕ) :
    Set.InvOn List.stepsToTreeCode List.treeCodeToSteps (sCodes S n m) (stepSeqs S n m) := by
  refine ⟨fun w hw ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := exists_eq_append_zero_of_mem_sCodes hw
    rw [List.treeCodeToSteps_append_singleton, List.stepsToTreeCode_def, List.map_map]
    congr 1
    refine (List.map_congr_left fun k _ ↦ ?_).trans u.map_id
    simp
  · rw [List.stepsToTreeCode_def, List.treeCodeToSteps_append_singleton, List.map_map]
    refine (List.map_congr_left fun e he ↦ ?_).trans l.map_id
    obtain rfl | ⟨k, -, rfl⟩ := (mem_stepSeqs_iff.1 hl).2.1 e he <;> simp

/-- **Step sequences of plane `S`-trees.** Dropping the last letter of a word and subtracting `1`
from every other letter is a bijection from the words of the plane `S`-trees with `n` vertices and
`m` leaves onto `stepSeqs S n m`. -/
theorem bijOn_treeCodeToSteps (S : Set ℕ) (n m : ℕ) :
    Set.BijOn List.treeCodeToSteps (sCodes S n m) (stepSeqs S n m) := by
  refine (invOn_stepsToTreeCode S n m).bijOn (fun w hw ↦ ?_) fun l hl ↦ ?_
  · obtain ⟨u, rfl⟩ := exists_eq_append_zero_of_mem_sCodes hw
    exact treeCodeToSteps_append_zero_mem_iff.2 hw
  · have h := (invOn_stepsToTreeCode S n m).2 hl
    rw [List.stepsToTreeCode_def] at h ⊢
    exact treeCodeToSteps_append_zero_mem_iff.1 (h.symm ▸ hl)

/-! ### Paths below the diagonal -/

/-- The set of sequences of `n - 1` steps, each `(0, 1)` or `(k - 1, 0)` with `k ∈ S` and `k ≥ 1`,
that lead from `(0, 0)` to `(m - 1, m - 1)` through points `(a, b)` with `b ≤ a`. -/
def diagPaths (S : Set ℕ) (n m : ℕ) : Set (List (ℕ × ℕ)) :=
  {p | p.length + 1 = n ∧ (∀ s ∈ p, s = (0, 1) ∨ ∃ k ∈ S, 1 ≤ k ∧ s = (k - 1, 0)) ∧
    p.sum.1 + 1 = m ∧ p.sum.2 + 1 = m ∧ ∀ j ≤ p.length, (p.take j).sum.2 ≤ (p.take j).sum.1}

@[simp] theorem mem_diagPaths_iff {p : List (ℕ × ℕ)} :
    p ∈ diagPaths S n m ↔
      p.length + 1 = n ∧ (∀ s ∈ p, s = (0, 1) ∨ ∃ k ∈ S, 1 ≤ k ∧ s = (k - 1, 0)) ∧
        p.sum.1 + 1 = m ∧ p.sum.2 + 1 = m ∧
          ∀ j ≤ p.length, (p.take j).sum.2 ≤ (p.take j).sum.1 := by
  rw [diagPaths, Set.mem_ofPred_eq]

private theorem treeCodeToDiagPath_append_zero_mem_iff {u : List ℕ} :
    (u ++ [0]).treeCodeToDiagPath ∈ diagPaths S n m ↔ u ++ [0] ∈ sCodes S n m := by
  have hletter (k : ℕ) : ((if k = 0 then ((0, 1) : ℕ × ℕ) else (k - 1, 0)) = (0, 1) ∨
      ∃ i ∈ S, 1 ≤ i ∧ (if k = 0 then ((0, 1) : ℕ × ℕ) else (k - 1, 0)) = (i - 1, 0)) ↔
      k = 0 ∨ k ∈ S := by
    grind
  have htake (j : ℕ) := List.sum_map_diagStep (u.take j)
  have hu := List.sum_map_diagStep u
  simp only [append_zero_mem_sCodes_iff, mem_diagPaths_iff, List.length_map, List.forall_mem_map,
    List.treeCodeToDiagPath_append_singleton, hletter, ← List.map_take, List.lukasiewiczPath_def,
    List.take_length]
  constructor
  · rintro ⟨hn, hS, h₁, h₂, h⟩
    exact ⟨⟨fun j hj ↦ by have := h j hj; have := htake j; omega, by omega⟩, hn, by omega, hS⟩
  · rintro ⟨⟨h, h₀⟩, hn, hm, hS⟩
    exact ⟨hn, hS, by omega, by omega, fun j hj ↦ by have := h j hj; have := htake j; omega⟩

/-- The map `List.diagPathToTreeCode` inverts `List.treeCodeToDiagPath` on both sides, between the
words of plane `S`-trees and the paths below the diagonal. -/
theorem invOn_diagPathToTreeCode (S : Set ℕ) (n m : ℕ) :
    Set.InvOn List.diagPathToTreeCode List.treeCodeToDiagPath (sCodes S n m) (diagPaths S n m) := by
  refine ⟨fun w hw ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := exists_eq_append_zero_of_mem_sCodes hw
    rw [List.treeCodeToDiagPath_append_singleton, List.diagPathToTreeCode_def, List.map_map]
    congr 1
    refine (List.map_congr_left fun k _ ↦ ?_).trans u.map_id
    grind
  · rw [List.diagPathToTreeCode_def, List.treeCodeToDiagPath_append_singleton, List.map_map]
    refine (List.map_congr_left fun s hs ↦ ?_).trans p.map_id
    obtain rfl | ⟨k, -, -, rfl⟩ := (mem_diagPaths_iff.1 hp).2.1 s hs <;> simp

/-- **Plane `S`-trees as paths below the diagonal.** Dropping the last letter of a word and
replacing a letter `0` by the step `(0, 1)` and a letter `k ≥ 1` by the step `(k - 1, 0)` is a
bijection from the words of the plane `S`-trees with `n` vertices and `m` leaves onto
`diagPaths S n m`. -/
theorem bijOn_treeCodeToDiagPath (S : Set ℕ) (n m : ℕ) :
    Set.BijOn List.treeCodeToDiagPath (sCodes S n m) (diagPaths S n m) := by
  refine (invOn_diagPathToTreeCode S n m).bijOn (fun w hw ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨u, rfl⟩ := exists_eq_append_zero_of_mem_sCodes hw
    exact treeCodeToDiagPath_append_zero_mem_iff.2 hw
  · have h := (invOn_diagPathToTreeCode S n m).2 hp
    rw [List.diagPathToTreeCode_def] at h ⊢
    exact treeCodeToDiagPath_append_zero_mem_iff.1 (h.symm ▸ hp)

end TauCeti.PlaneTree
