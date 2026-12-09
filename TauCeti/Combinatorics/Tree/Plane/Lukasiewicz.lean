/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Address
public import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max

/-!
# The Łukasiewicz coding of plane forests

A plane forest is coded by the word of the numbers of children of its vertices, listed in
depth-first order, tree after tree. This file defines

* `TauCeti.PlaneTree.degrees` and `TauCeti.PlaneForest.degrees`, these words of numbers of
  children;
* `List.lukasiewiczPath`, the Łukasiewicz path `W_j = (k_1 - 1) + ⋯ + (k_j - 1)` of a word
  `(k_1, …, k_n)` of natural numbers, an integer with `W_0 = 0`;
* `List.IsForestCode w r`, the property that the path of `w` stays above `-r` before time
  `w.length` and equals `-r` at time `w.length`;
* `TauCeti.PlaneForest.ofDegrees`, the decoder from words to unlabelled plane forests.

The main result is `List.isForestCode_iff_existsUnique`: a word is a forest code for `r` exactly
when it is the word of numbers of children of a unique unlabelled plane forest of `r` trees. The
decoder inverts the coding on both sides (`TauCeti.PlaneForest.ofDegrees_degrees` and
`List.IsForestCode.degrees_ofDegrees`), so `TauCeti.PlaneTree.degrees` is injective on unlabelled
trees, with image the forest codes for `1` (`TauCeti.PlaneTree.range_degrees`). Moreover, the
path of a forest first reaches `-i` at the end of its `i`-th tree, and the forest codes for
`r + s` are the concatenations of a forest code for `r` and one for `s`
(`List.isForestCode_add_iff`).

The second main result is the cycle lemma, `List.card_filter_isForestCode_rotate`: if a word of
length `n` has sum `n - r`, exactly `r` of its `n` rotations, counted by their index, are forest
codes for `r`. It rests on the description of the path of a rotation through the path
of the word (`List.isForestCode_rotate_iff`) and on the first passage of the path at each level
below `0`, which the path cannot jump over since it decreases by at most `1` in one step.

These codings turn statements about plane trees into statements about integer paths: through
the cycle lemma, the enumeration of plane trees and forests, and, for the Bienaymé–Galton–Watson
tree, the description of its Łukasiewicz path as a random walk stopped at its first passage below
zero.

## Implementation notes

The coding is computed from the trees themselves, by a mutual recursion over trees and forests,
and agrees with the degrees listed along `TauCeti.PlaneTree.vertices`
(`TauCeti.PlaneTree.degrees_eq_map_degreeAt`). The decoder reads a word from the left: the forest
of `k :: w` is the tree whose root has the first `k` trees of the forest of `w` as children,
followed by the remaining trees. A forest code for `r + 1` starting with `k` is exactly `k`
followed by a forest code for `r + k` (`List.isForestCode_cons_succ_iff`), which is the induction
behind both inverse identities.

The cycle lemma follows the proof of Janson through the minimum of the path: the indices whose
rotations are codes are the first passage times at the `r` lowest levels that the path visits
before time `n`, the lowest of which is the minimum of the path over `[0, n)`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1,
  Proposition 1.1, p. 249.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.1, Lemma 6.1, p. 123, and §6.2, Lemma 6.3, p. 128.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), Lemma 14.3, p. 62.
-/

public section

namespace TauCeti

variable {α : Type*}

mutual
/-- The numbers of children of the vertices of a plane tree, in depth-first order: the number of
children of the root, followed by the words of the subtrees of its children in turn. -/
def PlaneTree.degrees : PlaneTree α → List ℕ
  | .node _ ts => ts.length :: PlaneForest.degrees ts
/-- The numbers of children of the vertices of a plane forest, in depth-first order, tree after
tree. -/
def PlaneForest.degrees : PlaneForest α → List ℕ
  | [] => []
  | t :: ts => t.degrees ++ PlaneForest.degrees ts
end

namespace PlaneForest

@[simp] theorem degrees_nil : degrees ([] : PlaneForest α) = [] := by
  rw [degrees]

@[simp] theorem degrees_cons (t : PlaneTree α) (f : PlaneForest α) :
    degrees (t :: f) = t.degrees ++ degrees f := by
  rw [degrees]

@[simp] theorem degrees_append (f g : PlaneForest α) :
    degrees (f ++ g) = degrees f ++ degrees g := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

theorem degrees_singleton (t : PlaneTree α) : degrees [t] = t.degrees := by
  simp

/-- The word of a forest is the concatenation of the words of its trees. -/
theorem degrees_eq_flatMap (f : PlaneForest α) : degrees f = f.flatMap PlaneTree.degrees := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

end PlaneForest

namespace PlaneTree

@[simp] theorem degrees_node (a : α) (ts : PlaneForest α) :
    (node a ts).degrees = ts.length :: PlaneForest.degrees ts := by
  rw [degrees]

@[simp] theorem degrees_leaf (a : α) : (leaf a).degrees = [0] := by
  simp [leaf_def]

/-- The word of a tree lists the degrees of its vertices along `PlaneTree.vertices`. -/
theorem degrees_eq_map_degreeAt (t : PlaneTree α) : t.degrees = t.vertices.map t.degreeAt := by
  induction t with
  | step a ts ih =>
    rw [map_degreeAt_vertices_node, degrees_node, PlaneForest.degrees_eq_flatMap,
      List.flatMap_congr fun t ht ↦ ih t ht]

/-- A tree has one letter in its word for each of its vertices. -/
@[simp] theorem length_degrees (t : PlaneTree α) : t.degrees.length = t.size := by
  rw [degrees_eq_map_degreeAt, List.length_map, length_vertices]

/-- The letters of the word of a tree add up to its number of vertices minus one. -/
theorem sum_degrees_add_one (t : PlaneTree α) : t.degrees.sum + 1 = t.size := by
  rw [degrees_eq_map_degreeAt]
  exact sum_map_degreeAt_vertices_add_one t

/-- The word of a tree starts with the number of children of its root. -/
@[simp] theorem head?_degrees (t : PlaneTree α) : t.degrees.head? = some t.children.length := by
  cases t
  simp

theorem degrees_ne_nil (t : PlaneTree α) : t.degrees ≠ [] := by
  cases t
  simp

end PlaneTree

namespace PlaneForest

/-- A forest has one letter in its word for each of its vertices. -/
@[simp] theorem length_degrees (f : PlaneForest α) : (degrees f).length = f.size := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

/-- In a forest of `r` trees with `n` vertices, the letters of the word add up to `n - r`. -/
theorem sum_degrees_add_length (f : PlaneForest α) : (degrees f).sum + f.length = f.size := by
  rw [degrees_eq_flatMap, List.flatMap_congr fun t _ ↦ t.degrees_eq_map_degreeAt]
  exact sum_flatMap_degreeAt_add_length f

@[simp] theorem degrees_eq_nil_iff {f : PlaneForest α} : degrees f = [] ↔ f = [] := by
  cases f <;> simp [PlaneTree.degrees_ne_nil]

/-- The word of a forest whose first tree has the children `ts` is the number of children of
its root followed by the word of the forest `ts ++ f`. -/
theorem degrees_node_cons (a : α) (ts f : PlaneForest α) :
    degrees (.node a ts :: f) = ts.length :: degrees (ts ++ f) := by
  simp

end PlaneForest

end TauCeti

namespace List

/-! ### The Łukasiewicz path -/

/-- The Łukasiewicz path of a word `w = (k_1, …, k_n)` of natural numbers at time `j`: the integer
`W_j = (k_1 - 1) + ⋯ + (k_j - 1)`, with `W_0 = 0`; for `j ≥ n` it is the final value `W_n`. -/
def lukasiewiczPath (w : List ℕ) (j : ℕ) : ℤ :=
  ((w.take j).map fun k : ℕ ↦ (k : ℤ) - 1).sum

theorem lukasiewiczPath_def (w : List ℕ) (j : ℕ) :
    w.lukasiewiczPath j = ((w.take j).map fun k : ℕ ↦ (k : ℤ) - 1).sum := by
  rw [lukasiewiczPath]

@[simp] theorem lukasiewiczPath_zero (w : List ℕ) : w.lukasiewiczPath 0 = 0 := by
  simp [lukasiewiczPath_def]

@[simp] theorem lukasiewiczPath_nil (j : ℕ) : ([] : List ℕ).lukasiewiczPath j = 0 := by
  simp [lukasiewiczPath_def]

@[simp] theorem lukasiewiczPath_cons_succ (k : ℕ) (w : List ℕ) (j : ℕ) :
    (k :: w).lukasiewiczPath (j + 1) = (k : ℤ) - 1 + w.lukasiewiczPath j := by
  simp [lukasiewiczPath_def]

/-- The path moves by `k_{j+1} - 1` from time `j` to time `j + 1`. -/
theorem lukasiewiczPath_succ {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    w.lukasiewiczPath (j + 1) = w.lukasiewiczPath j + ((w[j] : ℤ) - 1) := by
  induction w generalizing j with
  | nil => simp at hj
  | cons k w ih =>
    cases j with
    | zero => simp [lukasiewiczPath_def]
    | succ j =>
      rw [lukasiewiczPath_cons_succ, lukasiewiczPath_cons_succ, ih (by simpa using hj),
        getElem_cons_succ]
      omega

/-- The final value of the path is the sum of the letters minus the length of the word. -/
theorem lukasiewiczPath_length (w : List ℕ) :
    w.lukasiewiczPath w.length = (w.sum : ℤ) - w.length := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [length_cons, lukasiewiczPath_cons_succ, ih]
    push_cast [sum_cons]
    omega

/-- After time `w.length` the path stays at its final value. -/
theorem lukasiewiczPath_of_length_le {w : List ℕ} {j : ℕ} (hj : w.length ≤ j) :
    w.lukasiewiczPath j = w.lukasiewiczPath w.length := by
  simp [lukasiewiczPath_def, List.take_of_length_le hj]

/-- Up to time `u.length`, the path of `u ++ v` is that of `u`. -/
theorem lukasiewiczPath_append_of_le_length {u v : List ℕ} {j : ℕ} (hj : j ≤ u.length) :
    (u ++ v).lukasiewiczPath j = u.lukasiewiczPath j := by
  simp [lukasiewiczPath_def, List.take_append_of_le_length hj]

/-- After time `u.length`, the path of `u ++ v` is the final value of the path of `u` plus the
path of `v`. -/
theorem lukasiewiczPath_length_add_append (u v : List ℕ) (j : ℕ) :
    (u ++ v).lukasiewiczPath (u.length + j) = u.lukasiewiczPath u.length + v.lukasiewiczPath j := by
  simp [lukasiewiczPath_def, List.take_length_add_append]

/-! ### Forest codes -/

/-- A word `w` is a forest code for `r` when its Łukasiewicz path stays above `-r` before time
`w.length` and equals `-r` at time `w.length`, the first passage of the path at `-r`. -/
def IsForestCode (w : List ℕ) (r : ℕ) : Prop :=
  (∀ j < w.length, -(r : ℤ) < w.lukasiewiczPath j) ∧ w.lukasiewiczPath w.length = -r

theorem isForestCode_iff {w : List ℕ} {r : ℕ} :
    w.IsForestCode r ↔
      (∀ j < w.length, -(r : ℤ) < w.lukasiewiczPath j) ∧ w.lukasiewiczPath w.length = -r := by
  rw [IsForestCode]

instance (w : List ℕ) (r : ℕ) : Decidable (w.IsForestCode r) :=
  decidable_of_iff' _ isForestCode_iff

/-- The empty word is a forest code only for the empty forest. -/
@[simp] theorem isForestCode_nil_iff {r : ℕ} : ([] : List ℕ).IsForestCode r ↔ r = 0 := by
  simp [isForestCode_iff, eq_comm]

/-- A nonempty word is no forest code for `0`: its path starts at `0 = -0`. -/
@[simp] theorem not_isForestCode_cons_zero (k : ℕ) (w : List ℕ) : ¬(k :: w).IsForestCode 0 := by
  rw [isForestCode_iff]
  rintro ⟨h, -⟩
  simpa using h 0 (by simp)

/-- A word starting with `k` is a forest code for `r + 1` exactly when the rest of the word is a
forest code for `r + k`: the first root contributes `k` trees to the remaining forest. -/
theorem isForestCode_cons_succ_iff {k r : ℕ} {w : List ℕ} :
    (k :: w).IsForestCode (r + 1) ↔ w.IsForestCode (r + k) := by
  simp only [isForestCode_iff, length_cons, lukasiewiczPath_cons_succ]
  constructor
  · rintro ⟨hlt, heq⟩
    refine ⟨fun j hj ↦ ?_, by omega⟩
    have := hlt (j + 1) (by omega)
    rw [lukasiewiczPath_cons_succ] at this
    omega
  · rintro ⟨hlt, heq⟩
    refine ⟨fun j hj ↦ ?_, by omega⟩
    cases j with
    | zero => simp only [lukasiewiczPath_zero]; omega
    | succ j =>
      have := hlt j (by omega)
      rw [lukasiewiczPath_cons_succ]
      omega

/-- In a forest code for `r`, the letters add up to the length of the word minus `r`. -/
theorem IsForestCode.sum_add_eq_length {w : List ℕ} {r : ℕ} (h : w.IsForestCode r) :
    w.sum + r = w.length := by
  have := (isForestCode_iff.1 h).2
  rw [lukasiewiczPath_length] at this
  omega

/-! ### The cycle lemma -/

/-- The path of `w.drop i` is the increment of the path of `w` after time `i`. -/
theorem lukasiewiczPath_drop (w : List ℕ) (i j : ℕ) :
    (w.drop i).lukasiewiczPath j = w.lukasiewiczPath (i + j) - w.lukasiewiczPath i := by
  induction w generalizing i with
  | nil => simp
  | cons k w ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [drop_succ_cons, ih, Nat.add_right_comm, lukasiewiczPath_cons_succ,
        lukasiewiczPath_cons_succ]
      omega

/-- Up to time `i`, the path of `w.take i` is that of `w`. -/
theorem lukasiewiczPath_take_of_le {w : List ℕ} {i j : ℕ} (hj : j ≤ i) :
    (w.take i).lukasiewiczPath j = w.lukasiewiczPath j := by
  rw [lukasiewiczPath_def, lukasiewiczPath_def, take_take, Nat.min_eq_left hj]

/-- The path decreases by at most `1` in one step. -/
theorem lukasiewiczPath_le_lukasiewiczPath_succ_add_one (w : List ℕ) (j : ℕ) :
    w.lukasiewiczPath j ≤ w.lukasiewiczPath (j + 1) + 1 := by
  rcases lt_or_ge j w.length with hj | hj
  · rw [lukasiewiczPath_succ hj]
    omega
  · rw [lukasiewiczPath_of_length_le hj, lukasiewiczPath_of_length_le (j := j + 1) (by omega)]
    omega

/-- Since the path starts at `0` and decreases by at most `1` in one step, it reaches every
level `ℓ ≤ 0` that it goes down to by some time `j`: there is a first time `T ≤ j` at which the
path equals `ℓ`, and the path stays above `ℓ` before `T`. -/
theorem exists_lukasiewiczPath_eq_and_forall_lt {w : List ℕ} {ℓ : ℤ} {j : ℕ} (hℓ : ℓ ≤ 0)
    (hj : w.lukasiewiczPath j ≤ ℓ) :
    ∃ T ≤ j, w.lukasiewiczPath T = ℓ ∧ ∀ m < T, ℓ < w.lukasiewiczPath m := by
  classical
  have hex : ∃ j, w.lukasiewiczPath j ≤ ℓ := ⟨j, hj⟩
  have hT := Nat.find_spec hex
  have hTmin : ∀ m < Nat.find hex, ℓ < w.lukasiewiczPath m :=
    fun m hm ↦ not_le.1 (Nat.find_min hex hm)
  refine ⟨Nat.find hex, Nat.find_min' hex hj, ?_, hTmin⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, lukasiewiczPath_zero] at hT ⊢
    omega
  · have h1 := hTmin (Nat.find hex - 1) (by omega)
    have h2 := lukasiewiczPath_le_lukasiewiczPath_succ_add_one w (Nat.find hex - 1)
    rw [Nat.sub_add_cancel hpos] at h2
    omega

/-- Up to time `w.length - i`, the path of `w.rotate i` is the increment of the path of `w` after
time `i`. -/
theorem lukasiewiczPath_rotate_of_le {w : List ℕ} {i j : ℕ} (hj : j ≤ w.length - i) :
    (w.rotate i).lukasiewiczPath j = w.lukasiewiczPath (i + j) - w.lukasiewiczPath i := by
  rcases le_or_gt i w.length with hi | hi
  · rw [rotate_eq_drop_append_take hi, lukasiewiczPath_append_of_le_length (by simpa using hj),
      lukasiewiczPath_drop]
  · obtain rfl : j = 0 := by omega
    simp

/-- From time `w.length - i` on, the path of `w.rotate i` runs through the path of `w` from time
`0`, shifted by the increment of the path of `w` after time `i`. -/
theorem lukasiewiczPath_rotate_sub_add {w : List ℕ} {i m : ℕ} (hi : i ≤ w.length) (hm : m ≤ i) :
    (w.rotate i).lukasiewiczPath (w.length - i + m) =
      w.lukasiewiczPath w.length - w.lukasiewiczPath i + w.lukasiewiczPath m := by
  have h := lukasiewiczPath_length_add_append (w.drop i) (w.take i) m
  rw [length_drop, ← rotate_eq_drop_append_take hi, lukasiewiczPath_take_of_le hm] at h
  rw [h, lukasiewiczPath_drop, Nat.add_sub_cancel' hi]

/-- For `i ≤ w.length` and a word of sum `w.length - r`, the rotation `w.rotate i` is a forest
code for `r` exactly when the path of `w` at time `i` is strictly below all its earlier values
and less than `r` above all its values at the times from `i` to `w.length - 1`. -/
theorem isForestCode_rotate_iff {w : List ℕ} {r i : ℕ} (hw : w.sum + r = w.length)
    (hi : i ≤ w.length) :
    (w.rotate i).IsForestCode r ↔
      (∀ m < i, w.lukasiewiczPath i < w.lukasiewiczPath m) ∧
        ∀ m, i ≤ m → m < w.length → w.lukasiewiczPath i - r < w.lukasiewiczPath m := by
  have hend : w.lukasiewiczPath w.length = -r := by
    rw [lukasiewiczPath_length]
    omega
  have hrend : (w.rotate i).lukasiewiczPath w.length = -r := by
    have := lukasiewiczPath_length (w.rotate i)
    rw [length_rotate, (rotate_perm w i).sum_eq] at this
    omega
  rw [isForestCode_iff, length_rotate, hrend]
  simp only [and_true]
  constructor
  · intro h
    refine ⟨fun m hm ↦ ?_, fun m him hmn ↦ ?_⟩
    · have := h (w.length - i + m) (by omega)
      rw [lukasiewiczPath_rotate_sub_add hi hm.le, hend] at this
      omega
    · have := h (m - i) (by omega)
      rw [lukasiewiczPath_rotate_of_le (by omega), Nat.add_sub_cancel' him] at this
      omega
  · rintro ⟨ha, hb⟩ j hj
    rcases lt_or_ge j (w.length - i) with hji | hji
    · rw [lukasiewiczPath_rotate_of_le hji.le]
      have := hb (i + j) (by omega) (by omega)
      omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [lukasiewiczPath_rotate_sub_add hi (by omega), hend]
      have := ha m (by omega)
      omega

/-- The cycle lemma for `r ≥ 1`. -/
private theorem card_filter_isForestCode_rotate_of_pos {w : List ℕ} {r : ℕ} (hr : 0 < r)
    (hw : w.sum + r = w.length) :
    ((Finset.range w.length).filter fun i ↦ (w.rotate i).IsForestCode r).card = r := by
  have hn : 0 < w.length := by omega
  have hend : w.lukasiewiczPath w.length = -r := by
    rw [lukasiewiczPath_length]
    omega
  -- A time `m₀ < n` at which the path attains its minimum over `[0, n)`.
  obtain ⟨m₀, hm₀, hmin⟩ :=
    (Finset.range w.length).exists_min_image w.lukasiewiczPath ⟨0, by simpa using hn⟩
  simp only [Finset.mem_range] at hm₀ hmin
  -- The minimum is at most `1 - r`: the path ends at `-r` and steps down by at most `1`.
  have hμ : w.lukasiewiczPath m₀ ≤ 1 - r := by
    have h1 := hmin (w.length - 1) (by omega)
    have h2 := lukasiewiczPath_le_lukasiewiczPath_succ_add_one w (w.length - 1)
    rw [Nat.sub_add_cancel hn] at h2
    omega
  -- `i ↦ W_i - W_{m₀}` sends the code indices bijectively onto `[0, r)`.
  refine (Finset.card_nbij (t := Finset.range r)
    (fun i ↦ (w.lukasiewiczPath i - w.lukasiewiczPath m₀).toNat)
    (fun i hi ↦ ?_) (fun i hi i' hi' hii' ↦ ?_) (fun l hl ↦ ?_)).trans (Finset.card_range r)
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    obtain ⟨ha, hb⟩ := (isForestCode_rotate_iff hw hi.1.le).1 hi.2
    have hle := hmin i hi.1
    have hm₀i : i ≤ m₀ := by
      by_contra! h
      exact absurd (ha m₀ h) (not_lt.2 hle)
    have := hb m₀ hm₀i hm₀
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
    have ha := ((isForestCode_rotate_iff hw hi.1.le).1 hi.2).1
    have ha' := ((isForestCode_rotate_iff hw hi'.1.le).1 hi'.2).1
    have hle := hmin i hi.1
    have hle' := hmin i' hi'.1
    simp only at hii'
    rcases lt_trichotomy i i' with h | h | h
    · have := ha' i h
      omega
    · exact h
    · have := ha i' h
      omega
  · -- The first time the path reaches the level `W_{m₀} + l`, which is at most `0`.
    simp only [Finset.coe_range, Set.mem_Iio] at hl
    obtain ⟨T, hTm₀, hTeq, hTmin⟩ := exists_lukasiewiczPath_eq_and_forall_lt
      (ℓ := w.lukasiewiczPath m₀ + l) (by omega) (le_add_of_nonneg_right (by omega))
    refine ⟨T, ?_, by simp only [hTeq]; omega⟩
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, (isForestCode_rotate_iff hw (by omega)).2 ⟨fun m hm ↦ ?_, fun m _ hmn ↦ ?_⟩⟩
    · rw [hTeq]
      exact hTmin m hm
    · have := hmin m hmn
      omega

/-- **The cycle lemma.** If a word of length `n` has sum `n - r`, exactly `r` of the indices
`i < n` make the rotation `w.rotate i` a forest code for `r`. The count is of indices, not of
distinct rotated words. For `r = 0` both sides vanish: a nonempty word is no forest code for
`0`. -/
theorem card_filter_isForestCode_rotate {w : List ℕ} {r : ℕ} (hw : w.sum + r = w.length) :
    ((Finset.range w.length).filter fun i ↦ (w.rotate i).IsForestCode r).card = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i hi ↦ ?_)
    have hpos : 0 < (w.rotate i).length := by
      rw [length_rotate]
      exact (Nat.zero_le i).trans_lt (Finset.mem_range.1 hi)
    obtain ⟨k, v, hkv⟩ := exists_cons_of_ne_nil (ne_nil_of_length_pos hpos)
    rw [hkv]
    exact not_isForestCode_cons_zero k v
  · exact card_filter_isForestCode_rotate_of_pos hr hw

end List

namespace TauCeti

variable {α : Type*}

/-! ### Words of forests are forest codes -/

namespace PlaneForest

/-- The word of a forest of `r` trees followed by a forest code for `s` is a forest code for
`s + r`. -/
theorem isForestCode_degrees_append (f : PlaneForest α) {w : List ℕ} {s : ℕ}
    (hw : w.IsForestCode s) : (degrees f ++ w).IsForestCode (s + f.length) := by
  induction hn : f.size using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain _ | ⟨⟨a, ts⟩, f⟩ := f
    · simpa using hw
    · have hlt : size (ts ++ f) < n := by
        rw [← hn]
        simp [size_def]
      have := ih _ hlt (ts ++ f) rfl
      rw [degrees_node_cons, List.cons_append, List.length_cons, ← add_assoc,
        List.isForestCode_cons_succ_iff]
      simpa [add_assoc, add_comm, add_left_comm] using this

/-- The word of a forest of `r` trees is a forest code for `r`. -/
theorem isForestCode_degrees (f : PlaneForest α) : (degrees f).IsForestCode f.length := by
  simpa using f.isForestCode_degrees_append (List.isForestCode_nil_iff.2 rfl)

/-- The word of a forest is the word of its first `i` trees followed by the word of the others. -/
theorem degrees_eq_take_append_drop (f : PlaneForest α) (i : ℕ) :
    degrees f = degrees (f.take i) ++ degrees (f.drop i) := by
  rw [← degrees_append, List.take_append_drop]

/-- In the Łukasiewicz path of the word of a forest, the first `i` trees end at the time
`(f.take i).size`, where the path equals `-i`. -/
theorem lukasiewiczPath_degrees_size_take (f : PlaneForest α) {i : ℕ} (hi : i ≤ f.length) :
    (degrees f).lukasiewiczPath (size (f.take i)) = -i := by
  have h := (List.isForestCode_iff.1 (isForestCode_degrees (f.take i))).2
  rw [degrees_eq_take_append_drop f i, List.lukasiewiczPath_append_of_le_length (by simp),
    ← length_degrees, h, List.length_take_of_le hi]

/-- Before the end of its first `i` trees, the Łukasiewicz path of the word of a forest stays
above `-i`. Together with `PlaneForest.lukasiewiczPath_degrees_size_take`, the path first reaches
`-i` at the end of the `i`-th tree. -/
theorem neg_lt_lukasiewiczPath_degrees (f : PlaneForest α) {i j : ℕ}
    (hj : j < size (f.take i)) : -(i : ℤ) < (degrees f).lukasiewiczPath j := by
  have h := (List.isForestCode_iff.1 (isForestCode_degrees (f.take i))).1 j (by simpa using hj)
  rw [degrees_eq_take_append_drop f i, List.lukasiewiczPath_append_of_le_length (by simp; omega)]
  have : (f.take i).length ≤ i := List.length_take_le i f
  omega

end PlaneForest

/-- The word of a tree is a forest code for `1`: its Łukasiewicz path stays nonnegative before
time `t.size` and equals `-1` at time `t.size`. -/
theorem PlaneTree.isForestCode_degrees (t : PlaneTree α) : t.degrees.IsForestCode 1 := by
  simpa using PlaneForest.isForestCode_degrees [t]

/-! ### Decoding -/

namespace PlaneForest

/-- The unlabelled plane forest decoded from a word of numbers of children: the empty word decodes
to the empty forest, and `k :: w` to the tree whose root has the first `k` trees of the forest
decoded from `w` as children, followed by the remaining trees of that forest. On forest codes
this inverts `PlaneForest.degrees`. -/
def ofDegrees : List ℕ → PlaneForest Unit
  | [] => []
  | k :: w => .node () ((ofDegrees w).take k) :: (ofDegrees w).drop k

@[simp] theorem ofDegrees_nil : ofDegrees [] = [] := by
  rw [ofDegrees]

@[simp] theorem ofDegrees_cons (k : ℕ) (w : List ℕ) :
    ofDegrees (k :: w) = .node () ((ofDegrees w).take k) :: (ofDegrees w).drop k := by
  rw [ofDegrees]

/-- Decoding the word of an unlabelled forest gives the forest back. -/
@[simp] theorem ofDegrees_degrees (f : PlaneForest Unit) : ofDegrees (degrees f) = f := by
  induction hn : f.size using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain _ | ⟨⟨⟨⟩, ts⟩, f⟩ := f
    · simp
    · have hlt : size (ts ++ f) < n := by
        rw [← hn]
        simp [size_def]
      rw [degrees_node_cons, ofDegrees_cons, ih _ hlt (ts ++ f) rfl, List.take_left,
        List.drop_left]

/-- The word of a forest determines the unlabelled forest. -/
theorem degrees_injective : Function.Injective (degrees : PlaneForest Unit → List ℕ) :=
  Function.LeftInverse.injective ofDegrees_degrees

end PlaneForest

/-- The decoder applied to a forest code for `r` gives a forest of `r` trees with that word. -/
private theorem PlaneForest.degrees_ofDegrees_and_length_ofDegrees {w : List ℕ} {r : ℕ}
    (h : w.IsForestCode r) :
    PlaneForest.degrees (PlaneForest.ofDegrees w) = w ∧ (PlaneForest.ofDegrees w).length = r := by
  induction w generalizing r with
  | nil => simpa [eq_comm] using h
  | cons k w ih =>
    obtain _ | r := r
    · exact absurd h (List.not_isForestCode_cons_zero k w)
    obtain ⟨hdeg, hlen⟩ := ih (List.isForestCode_cons_succ_iff.1 h)
    have hk : ((PlaneForest.ofDegrees w).take k).length = k := List.length_take_of_le (by omega)
    refine ⟨?_, by simp; omega⟩
    rw [PlaneForest.ofDegrees_cons, PlaneForest.degrees_node_cons, hk, List.take_append_drop,
      hdeg]

/-- The decoder applied to a forest code gives a forest with that word. -/
theorem _root_.List.IsForestCode.degrees_ofDegrees {w : List ℕ} {r : ℕ} (h : w.IsForestCode r) :
    PlaneForest.degrees (PlaneForest.ofDegrees w) = w :=
  (PlaneForest.degrees_ofDegrees_and_length_ofDegrees h).1

/-- The decoder applied to a forest code for `r` gives a forest of `r` trees. -/
theorem _root_.List.IsForestCode.length_ofDegrees {w : List ℕ} {r : ℕ} (h : w.IsForestCode r) :
    (PlaneForest.ofDegrees w).length = r :=
  (PlaneForest.degrees_ofDegrees_and_length_ofDegrees h).2

/-! ### The coding theorem -/

/-- **The Łukasiewicz coding of plane forests.** A word is a forest code for `r` exactly when it is
the word of numbers of children, in depth-first order, of a unique unlabelled plane forest of `r`
trees. -/
theorem _root_.List.isForestCode_iff_existsUnique {w : List ℕ} {r : ℕ} :
    w.IsForestCode r ↔ ∃! f : PlaneForest Unit, f.length = r ∧ PlaneForest.degrees f = w := by
  constructor
  · intro h
    refine ⟨PlaneForest.ofDegrees w, ⟨h.length_ofDegrees, h.degrees_ofDegrees⟩, ?_⟩
    rintro f ⟨-, rfl⟩
    exact (PlaneForest.ofDegrees_degrees f).symm
  · rintro ⟨f, ⟨rfl, rfl⟩, -⟩
    exact f.isForestCode_degrees

/-- A word is a forest code for `r + s` exactly when it is a forest code for `r` followed by a
forest code for `s`. -/
theorem _root_.List.isForestCode_add_iff {w : List ℕ} {r s : ℕ} :
    w.IsForestCode (r + s) ↔ ∃ u v, w = u ++ v ∧ u.IsForestCode r ∧ v.IsForestCode s := by
  constructor
  · intro h
    have hlen := h.length_ofDegrees
    refine ⟨PlaneForest.degrees ((PlaneForest.ofDegrees w).take r),
      PlaneForest.degrees ((PlaneForest.ofDegrees w).drop r), ?_, ?_, ?_⟩
    · rw [← PlaneForest.degrees_append, List.take_append_drop, h.degrees_ofDegrees]
    · simpa [hlen] using PlaneForest.isForestCode_degrees ((PlaneForest.ofDegrees w).take r)
    · simpa [hlen] using PlaneForest.isForestCode_degrees ((PlaneForest.ofDegrees w).drop r)
  · rintro ⟨u, v, rfl, hu, hv⟩
    have := PlaneForest.isForestCode_degrees_append (PlaneForest.ofDegrees u) hv
    rwa [hu.degrees_ofDegrees, hu.length_ofDegrees, add_comm] at this

namespace PlaneTree

/-- The word of a tree determines the unlabelled tree. -/
theorem degrees_injective : Function.Injective (degrees : PlaneTree Unit → List ℕ) := by
  intro s t h
  simpa using PlaneForest.degrees_injective (a₁ := [s]) (a₂ := [t]) (by simpa using h)

/-- The words of unlabelled plane trees are exactly the forest codes for `1`. -/
theorem range_degrees : Set.range (degrees : PlaneTree Unit → List ℕ) = {w | w.IsForestCode 1} := by
  ext w
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    exact t.isForestCode_degrees
  · obtain ⟨f, ⟨hf, rfl⟩, -⟩ := List.isForestCode_iff_existsUnique.1 h
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hf
    exact ⟨t, (PlaneForest.degrees_singleton t).symm⟩

end PlaneTree

/-! ### Checks -/

section Checks

open PlaneTree

/-- `[2, 0, 0]` has the path `0, 1, 0, -1` and codes the tree whose root has two leaves. -/
example : (List.range 4).map [2, 0, 0].lukasiewiczPath = [0, 1, 0, -1] := by
  decide

example : [2, 0, 0].IsForestCode 1 ∧
    PlaneForest.ofDegrees [2, 0, 0] = [node () [node () [], node () []]] :=
  ⟨by decide, rfl⟩

/-- `[0, 2, 0]` has the same sum, but its path reaches `-1` at time `1`: it codes no tree. -/
example : [0, 2, 0].lukasiewiczPath 1 = -1 ∧ ¬[0, 2, 0].IsForestCode 1 := by
  decide

/-- `[1, 0, 1, 0]` has the path `0, 0, -1, -1, -2`: it codes a forest of two trees and no tree. -/
example : (List.range 5).map [1, 0, 1, 0].lukasiewiczPath = [0, 0, -1, -1, -2] ∧
    [1, 0, 1, 0].IsForestCode 2 ∧ ¬[1, 0, 1, 0].IsForestCode 1 := by
  decide

example : PlaneForest.ofDegrees [1, 0, 1, 0] = [node () [node () []], node () [node () []]] :=
  rfl

/-- The empty word codes the empty forest and no tree. -/
example : ([] : List ℕ).IsForestCode 0 ∧ ¬([] : List ℕ).IsForestCode 1 := by
  decide

/-- The forest whose first tree has two leaves, followed by a leaf, has the word `[2, 0, 0, 0]`
and the path `0, 1, 0, -1, -2`. -/
example : PlaneForest.degrees [node () [leaf (), leaf ()], leaf ()] = [2, 0, 0, 0] ∧
    (List.range 5).map [2, 0, 0, 0].lukasiewiczPath = [0, 1, 0, -1, -2] :=
  ⟨by simp, by decide⟩

/-- Cycle lemma for `[1, 0, 1, 0]` and `r = 2`: the rotations by `0` and `2` are both the code
`[1, 0, 1, 0]`, while the rotations by `1` and `3` are `[0, 1, 0, 1]`, whose path reaches `-2` at
time `3`. Two indices, one word. -/
example : (Finset.range 4).filter (fun i ↦ ([1, 0, 1, 0].rotate i).IsForestCode 2) = {0, 2} ∧
    [1, 0, 1, 0].rotate 1 = [0, 1, 0, 1] ∧ [0, 1, 0, 1].lukasiewiczPath 3 = -2 := by
  decide

/-- Cycle lemma for `[0, 0, 2]` and `r = 1`: only the rotation by `2`, `[2, 0, 0]`, codes a
tree. -/
example : (Finset.range 3).filter (fun i ↦ ([0, 0, 2].rotate i).IsForestCode 1) = {2} ∧
    [0, 0, 2].rotate 2 = [2, 0, 0] := by
  decide

/-- The depth-first word differs from the breadth-first word `[2, 1, 1, 0, 0]`. -/
example : (node () [node () [leaf ()], node () [leaf ()]]).degrees = [2, 1, 0, 1, 0] := by
  simp

end Checks

end TauCeti
