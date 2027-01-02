/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Address
public import TauCeti.Combinatorics.Words.Primitive
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import TauCeti.Combinatorics.Enumerative.CycleLemma
import TauCeti.Combinatorics.Enumerative.FirstHit
import TauCeti.Data.List.Rotate.Basic

/-!
# The Łukasiewicz coding of plane forests

A plane forest is coded by the word of the numbers of children of its vertices, listed in
depth-first order, tree after tree. This file defines

* `TauCeti.PlaneTree.degrees` and `TauCeti.PlaneForest.degrees`, these words of numbers of
  children;
* `List.lukasiewiczPath`, the Łukasiewicz path `W_j = (k_1 - 1) + ⋯ + (k_j - 1)` of a word
  `(k_1, …, k_n)` of natural numbers, an integer with `W_0 = 0`;
* `TauCeti.forestWalk`, the Łukasiewicz path of successive prefixes of an offspring sequence;
* `TauCeti.forestHeight`, the number of backward weak records of this walk before a vertex;
* `TauCeti.ancestorsBefore`, for `i ≤ k`, the backward weak records through `k` before `i`;
  indices `k < j < i` qualify vacuously;
* `List.IsForestCode w r`, the property that the path of `w` stays above `-r` before time
  `w.length` and equals `-r` at time `w.length`;
* `List.toPlaneForest`, the decoder from words to unlabelled plane forests.
* `List.wordHeight`, the height `∑ (a - 1)` of a word, the final value of its Łukasiewicz path.

The main result is `List.isForestCode_iff_existsUnique`: a word is a forest code for `r` exactly
when it is the word of numbers of children of a unique unlabelled plane forest of `r` trees. The
decoder inverts the coding on both sides (`TauCeti.PlaneForest.toPlaneForest_degrees` and
`List.IsForestCode.degrees_toPlaneForest`), so `TauCeti.PlaneTree.degrees` is injective on
unlabelled trees, with image the forest codes for `1` (`TauCeti.PlaneTree.range_degrees`).
For fixed numbers of trees and vertices, the coding is a bijection onto the forest codes of the
corresponding length (`TauCeti.PlaneForest.bijOn_degrees`).
Moreover, for `i ≤ f.length`, the path of a forest `f` first reaches `-i` at the time
`(f.take i).size`, the number of vertices of its first `i` trees, and the forest codes for `r + s`
are the concatenations of a forest code for `r` and one for `s` (`List.IsForestCode.append` and
`List.isForestCode_add_iff`).

The second main result is the cycle lemma, `List.card_filter_isForestCode_rotate`: if a word `w`
satisfies `w.sum + r = w.length`, exactly `r` of the indices `i < w.length` make the rotation
`w.rotate i` a forest code for `r`. It is the cycle lemma `TauCeti.card_filter_forall_pos_rotate_eq`
for the steps `k_i - 1` of the path, since the path of a rotation sums these steps cyclically
(`List.lukasiewiczPath_rotate_eq_sum`). The lemma counts indices. If `w = tᵐ` is nonempty with `t`
primitive, the number of distinct words among these rotations is `r / m`
(`List.ncard_setOf_isRotated_and_isForestCode_mul`). For `r = 1` the word is primitive
(`List.isPrimitive_of_sum_add_one_eq_length`), so its rotations are distinct words. In particular
the word of a tree is primitive (`TauCeti.PlaneTree.isPrimitive_degrees`).

For explicit times before and after the wrap, `List.lukasiewiczPath_rotate_of_le` expresses the path
of a rotation directly in terms of the original path. The separate suffix identity
`List.lukasiewiczPath_add_eq_drop` relates the path at `m + j` to the path of `w.drop m` at `j`, and
`List.lukasiewiczPath_reverse` expresses the path of `w.reverse` by the increments of the path of
`w` from its end.

These codings turn statements about plane trees into statements about integer paths: through
the cycle lemma, the enumeration of plane trees and forests, and, for the Bienaymé–Galton–Watson
tree, the description of its Łukasiewicz path as a random walk stopped at its first passage below
zero.

The height `List.wordHeight` lets the path and the forest codes be read off prefix by prefix:
`List.lukasiewiczPath_eq_wordHeight_take` says that the path at time `j` is the height of the
prefix of length `j`, and `List.isForestCode_iff_wordHeight` says that a forest code for `k` is a
word of height `-k` all of whose proper prefixes have greater height. The height depends only on
the letters, so it is invariant under permutation (`List.Perm.wordHeight_eq`). By the cycle lemma,
a word of height `-k`, `k ≥ 1`, has a rotation that is a forest code for `k`
(`List.exists_isForestCode_rotate`).

## Implementation notes

The coding is computed from the trees themselves, by a mutual recursion over trees and forests,
and agrees with the degrees listed along `TauCeti.PlaneTree.vertices`
(`TauCeti.PlaneTree.degrees_eq_map_degreeAt`). The decoder reads a word from the left: the forest
of `k :: w` is the tree whose root has the first `k` trees of the forest of `w` as children,
followed by the remaining trees. A forest code for `r + 1` starting with `k` is exactly `k`
followed by a forest code for `r + k` (`List.isForestCode_cons_succ_iff`). This recursion drives
`TauCeti.PlaneForest.isForestCode_degrees` and `List.IsForestCode.degrees_toPlaneForest`, while
`TauCeti.PlaneForest.toPlaneForest_degrees` is proved by strong induction on the size of the
forest.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), (2.4).
* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1,
  Proposition 1.1, p. 249.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.1, Lemma 6.1, p. 123, and §6.2, Lemma 6.3, p. 128.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemma 14.3, p. 62.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, v1.0.1,
  module `BGW.Tree.ForestCycle`: an earlier Lean formalization, in a different encoding of plane
  trees, of the coding theorem (`BGW.PlaneForest.isForestCode_iff_existsUnique`) and of the cycle
  lemma for forest codes (`BGW.ncard_rotate_isForestCode`).
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.CycleLemma`, theorem
  `BGW.sum_take_rotate`: the source of the explicit rotation formula
  `List.lukasiewiczPath_rotate_of_le`, adapted to degree words; its proof here uses
  `List.sum_take_add_sum_take_rotate` from `TauCeti.Data.List.Rotate.Basic`.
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

/-- The word of a forest is the concatenation of the words of its trees. -/
theorem degrees_eq_flatMap (f : PlaneForest α) : degrees f = f.flatMap PlaneTree.degrees := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

/-- Flattening the list of the words of the trees of a forest gives the word of the forest. -/
theorem flatten_map_degrees (f : PlaneForest α) :
    (f.map PlaneTree.degrees).flatten = degrees f := by
  rw [← List.flatMap_def, degrees_eq_flatMap]

@[simp] theorem degrees_append (f g : PlaneForest α) :
    degrees (f ++ g) = degrees f ++ degrees g := by
  simp only [degrees_eq_flatMap, List.flatMap_append]

theorem degrees_singleton (t : PlaneTree α) : degrees [t] = t.degrees := by
  simp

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

/-- Cast to an additive group with one, for instance a ring, the Łukasiewicz path at time `j` is the
sum of the first `j` terms of the list of increments `k_i - 1`. -/
theorem intCast_lukasiewiczPath {R : Type*} [AddGroupWithOne R] (w : List ℕ) (j : ℕ) :
    (w.lukasiewiczPath j : R) = ((w.map fun k : ℕ ↦ (k : R) - 1).take j).sum := by
  simp [lukasiewiczPath_def, Int.cast_list_sum, map_take, Function.comp_def]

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
  simp only [lukasiewiczPath_def, take_add_one]
  simp [hj]

/-- The final value of the path is the sum of the letters minus the length of the word. -/
theorem lukasiewiczPath_length (w : List ℕ) :
    w.lukasiewiczPath w.length = (w.sum : ℤ) - w.length := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [length_cons, lukasiewiczPath_cons_succ, ih]
    push_cast [sum_cons]
    omega

/-- The path of a word ends at `-r` exactly when its letters add up to its length minus `r`. -/
theorem lukasiewiczPath_length_eq_neg_iff {w : List ℕ} {r : ℕ} :
    w.lukasiewiczPath w.length = -r ↔ w.sum + r = w.length := by
  rw [lukasiewiczPath_length]
  omega

/-- If the letters of a word add up to its length minus one, its path ends at `-1`. -/
theorem lukasiewiczPath_length_eq_neg_one {w : List ℕ} (hsum : w.sum + 1 = w.length) :
    w.lukasiewiczPath w.length = -1 := by
  simpa using lukasiewiczPath_length_eq_neg_iff.2 hsum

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

/-- For all `m` and `j`, the path at time `m + j` is the path at time `m` plus the path of the
suffix starting at `m`, evaluated at time `j`. If `m ≥ w.length`, both sides stabilize because
the suffix is empty. -/
theorem lukasiewiczPath_add_eq_drop (w : List ℕ) (m j : ℕ) :
    w.lukasiewiczPath (m + j) = w.lukasiewiczPath m + (w.drop m).lukasiewiczPath j := by
  simp only [lukasiewiczPath_def, List.take_add, List.map_append, List.sum_append]

/-- The path of the reversed word at time `j` is the increment of the path of the word over its last
`j` letters. For `j ≥ w.length` both sides are the final value of the path. -/
theorem lukasiewiczPath_reverse (w : List ℕ) (j : ℕ) :
    w.reverse.lukasiewiczPath j =
      w.lukasiewiczPath w.length - w.lukasiewiczPath (w.length - j) := by
  have hdrop : w.reverse.lukasiewiczPath j = (w.drop (w.length - j)).lukasiewiczPath j := by
    rw [lukasiewiczPath_def, lukasiewiczPath_def, take_reverse, map_reverse, sum_reverse,
      take_of_length_le (by simp; omega)]
  rw [hdrop, eq_sub_iff_add_eq', ← lukasiewiczPath_add_eq_drop]
  exact lukasiewiczPath_of_length_le (by omega)

/-- Lower bounds for the paths of `u` and `v` at all times add up to a lower bound for the path of
`u ++ v`. -/
theorem add_le_lukasiewiczPath_append {u v : List ℕ} {a b : ℤ}
    (hu : ∀ j, a ≤ u.lukasiewiczPath j) (hv : ∀ j, b ≤ v.lukasiewiczPath j) (j : ℕ) :
    a + b ≤ (u ++ v).lukasiewiczPath j := by
  obtain hj | hj := le_total j u.length
  · have hb := hv 0
    rw [lukasiewiczPath_zero] at hb
    rw [lukasiewiczPath_append_of_le_length hj]
    exact (add_le_of_nonpos_right hb).trans (hu j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [lukasiewiczPath_length_add_append]
    exact add_le_add (hu _) (hv i)

/-! ### The height of a word -/

/-- The height `∑ (a - 1)` of a word of natural numbers, summed over its letters `a`. -/
def wordHeight (w : List ℕ) : ℤ :=
  (w.map fun a : ℕ ↦ (a : ℤ) - 1).sum

theorem wordHeight_def (w : List ℕ) :
    w.wordHeight = (w.map fun a : ℕ ↦ (a : ℤ) - 1).sum := by
  rw [wordHeight]

@[simp] theorem wordHeight_nil : ([] : List ℕ).wordHeight = 0 := by
  simp [wordHeight_def]

@[simp] theorem wordHeight_cons (a : ℕ) (w : List ℕ) :
    (a :: w).wordHeight = (a : ℤ) - 1 + w.wordHeight := by
  simp [wordHeight_def]

@[simp] theorem wordHeight_append (u v : List ℕ) :
    (u ++ v).wordHeight = u.wordHeight + v.wordHeight := by
  simp [wordHeight_def]

/-- The Łukasiewicz path at time `j` is the height of the prefix of length `j`. -/
theorem lukasiewiczPath_eq_wordHeight_take (w : List ℕ) (j : ℕ) :
    w.lukasiewiczPath j = (w.take j).wordHeight := by
  rw [lukasiewiczPath_def, wordHeight_def]

/-- The Łukasiewicz path ends at the height of the word. -/
theorem lukasiewiczPath_length_eq_wordHeight (w : List ℕ) :
    w.lukasiewiczPath w.length = w.wordHeight := by
  rw [lukasiewiczPath_eq_wordHeight_take, take_length]

/-- The height of a word is the sum of its letters minus its length. -/
theorem wordHeight_eq_sum_sub_length (w : List ℕ) : w.wordHeight = (w.sum : ℤ) - w.length := by
  rw [← lukasiewiczPath_length_eq_wordHeight, lukasiewiczPath_length]

/-- Permuted words have the same height. -/
theorem Perm.wordHeight_eq {u v : List ℕ} (h : u ~ v) : u.wordHeight = v.wordHeight := by
  rw [wordHeight_def, wordHeight_def, (h.map _).sum_eq]

/-- Rotated words have the same height. -/
theorem IsRotated.wordHeight_eq {u v : List ℕ} (h : u ~r v) : u.wordHeight = v.wordHeight :=
  h.perm.wordHeight_eq

@[simp] theorem wordHeight_rotate (w : List ℕ) (i : ℕ) :
    (w.rotate i).wordHeight = w.wordHeight :=
  IsRotated.wordHeight_eq (IsRotated.symm ⟨i, rfl⟩)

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

/-- A forest code for `k` is a word of height `-k` all of whose proper prefixes have greater
height. -/
theorem isForestCode_iff_wordHeight {w : List ℕ} {k : ℕ} :
    w.IsForestCode k ↔
      (∀ j < w.length, -(k : ℤ) < (w.take j).wordHeight) ∧ w.wordHeight = -k := by
  rw [isForestCode_iff, lukasiewiczPath_length_eq_wordHeight]
  simp only [lukasiewiczPath_eq_wordHeight_take]

/-- A forest code for `k` has height `-k`. -/
theorem IsForestCode.wordHeight_eq {w : List ℕ} {k : ℕ} (h : w.IsForestCode k) :
    w.wordHeight = -k :=
  (isForestCode_iff_wordHeight.1 h).2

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
@[simp] theorem isForestCode_cons_succ_iff {k r : ℕ} {w : List ℕ} :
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

/-- The path of a forest code for `r` never goes below `-r`. -/
theorem IsForestCode.neg_le_lukasiewiczPath {w : List ℕ} {r : ℕ} (h : w.IsForestCode r) (j : ℕ) :
    -(r : ℤ) ≤ w.lukasiewiczPath j := by
  obtain ⟨hlt, heq⟩ := isForestCode_iff.1 h
  obtain hj | hj := lt_or_ge j w.length
  · exact (hlt j hj).le
  · rw [lukasiewiczPath_of_length_le hj, heq]

/-- In a forest code for `r`, the letters add up to the length of the word minus `r`. -/
theorem IsForestCode.sum_add_eq_length {w : List ℕ} {r : ℕ} (h : w.IsForestCode r) :
    w.sum + r = w.length :=
  lukasiewiczPath_length_eq_neg_iff.1 (isForestCode_iff.1 h).2

/-- The last letter of a forest code for `r + 1` is `0`: the path makes a step down when it first
reaches `-(r + 1)`. -/
theorem IsForestCode.dropLast_append_zero {w : List ℕ} {r : ℕ} (h : w.IsForestCode (r + 1)) :
    w.dropLast ++ [0] = w := by
  obtain rfl | ⟨u, a, rfl⟩ := w.eq_nil_or_concat'
  · simp at h
  obtain ⟨hlt, hend⟩ := isForestCode_iff.1 h
  have hu := hlt u.length (by simp)
  rw [lukasiewiczPath_append_of_le_length le_rfl] at hu
  rw [length_append, lukasiewiczPath_length_add_append, length_singleton,
    lukasiewiczPath_cons_succ, lukasiewiczPath_zero] at hend
  obtain rfl : a = 0 := by omega
  simp

/-- A word followed by the letter `0` is a forest code for `r + 1` exactly when its path stays at
or above `-r` and ends at `-r`. -/
theorem isForestCode_append_zero_iff {u : List ℕ} {r : ℕ} :
    (u ++ [0]).IsForestCode (r + 1) ↔
      (∀ j ≤ u.length, -(r : ℤ) ≤ u.lukasiewiczPath j) ∧ u.lukasiewiczPath u.length = -r := by
  rw [isForestCode_iff, length_append, length_singleton]
  refine and_congr (forall_congr' fun j ↦ ?_) ?_
  · rw [Nat.lt_succ_iff]
    refine imp_congr_right fun hj ↦ ?_
    rw [lukasiewiczPath_append_of_le_length hj]
    omega
  · rw [lukasiewiczPath_length_add_append, lukasiewiczPath_cons_succ, lukasiewiczPath_zero]
    omega

/-- No forest code for `r` is a proper prefix of another one: the path reaches `-r` at the end of
the shorter word, and only there. -/
theorem IsForestCode.eq_of_prefix {u v : List ℕ} {r : ℕ} (hu : u.IsForestCode r)
    (hv : v.IsForestCode r) (h : u <+: v) : u = v := by
  refine h.eq_of_length_le (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨w, rfl⟩ := h
  have := (isForestCode_iff.1 hv).1 u.length hlt
  rw [lukasiewiczPath_append_of_le_length le_rfl, (isForestCode_iff.1 hu).2] at this
  exact lt_irrefl _ this

/-- Up to time `w.length`, the path at time `j` is the sum of the steps `w.getD i 0 - 1` over the
indices `i < j`. -/
theorem lukasiewiczPath_eq_sum_range {w : List ℕ} {j : ℕ} (hj : j ≤ w.length) :
    w.lukasiewiczPath j = ∑ i ∈ Finset.range j, ((w.getD i 0 : ℤ) - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [lukasiewiczPath_succ hj, ih (by omega), Finset.sum_range_succ, getD_eq_getElem _ _ hj]

/-- The Łukasiewicz path of the word `x 0, …, x (n - 1)` at time `j` is the sum of `x i - 1` over
the letters `i < j`. For `j ≥ n` this is the sum over all letters. -/
theorem lukasiewiczPath_ofFn {n : ℕ} (x : Fin n → ℕ) (j : ℕ) :
    (ofFn x).lukasiewiczPath j = ∑ i : Fin n with i.val < j, ((x i : ℤ) - 1) := by
  rw [lukasiewiczPath_def, map_take, map_ofFn, sum_take_ofFn]
  rfl

/-- A word is a forest code for `r` exactly when the walk started at `r`, with the steps
`w.getD i 0 - 1`, first hits `0` at time `w.length`. -/
private theorem isForestCode_iff_sum_range {w : List ℕ} {r : ℕ} :
    w.IsForestCode r ↔
      (∀ j < w.length, 0 < (r : ℤ) + ∑ i ∈ Finset.range j, ((w.getD i 0 : ℤ) - 1)) ∧
        (r : ℤ) + ∑ i ∈ Finset.range w.length, ((w.getD i 0 : ℤ) - 1) = 0 := by
  rw [isForestCode_iff, lukasiewiczPath_eq_sum_range le_rfl]
  refine and_congr (forall₂_congr fun j hj ↦ ?_) (by omega)
  rw [lukasiewiczPath_eq_sum_range hj.le]
  omega

/-- A word is a forest code for `r + s` exactly when it is a forest code for `r` followed by a
forest code for `s`. -/
theorem isForestCode_add_iff {w : List ℕ} {r s : ℕ} :
    w.IsForestCode (r + s) ↔ ∃ u v, w = u ++ v ∧ u.IsForestCode r ∧ v.IsForestCode s := by
  -- The word is cut at the first visit of its path to `-r`.
  have hcut (u v : List ℕ) :
      (u.IsForestCode r ∧ v.IsForestCode s) ↔
        ((∀ j < u.length, 0 < (r : ℤ) + ∑ i ∈ Finset.range j, (((u ++ v).getD i 0 : ℤ) - 1)) ∧
          (r : ℤ) + ∑ i ∈ Finset.range u.length, (((u ++ v).getD i 0 : ℤ) - 1) = 0) ∧
        (∀ j < v.length,
          0 < (s : ℤ) + ∑ i ∈ Finset.range j, (((u ++ v).getD (u.length + i) 0 : ℤ) - 1)) ∧
          (s : ℤ) + ∑ i ∈ Finset.range v.length,
            (((u ++ v).getD (u.length + i) 0 : ℤ) - 1) = 0 := by
    have hu {j : ℕ} (hj : j ≤ u.length) :
        ∑ i ∈ Finset.range j, (((u ++ v).getD i 0 : ℤ) - 1) =
          ∑ i ∈ Finset.range j, ((u.getD i 0 : ℤ) - 1) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [getD_append _ _ _ _ ((Finset.mem_range.1 hi).trans_le hj)]
    simp only [getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      isForestCode_iff_sum_range, hu le_rfl]
    refine and_congr_left' (and_congr_left' (forall₂_congr fun j hj ↦ ?_))
    rw [hu hj.le]
  rw [isForestCode_iff_sum_range, TauCeti.firstHit_add_iff fun i _ ↦ by omega]
  constructor
  · rintro ⟨⟨l, m⟩, hlm, h⟩
    have hlm : l + m = w.length := Finset.mem_antidiagonal.1 hlm
    refine ⟨w.take l, w.drop l, (take_append_drop l w).symm, (hcut _ _).2 ?_⟩
    rwa [take_append_drop, length_take_of_le (by omega), length_drop, ← hlm,
      Nat.add_sub_cancel_left]
  · rintro ⟨u, v, rfl, h⟩
    exact ⟨(u.length, v.length), by simp, (hcut u v).1 h⟩

/-- A forest code for `r` followed by a forest code for `s` is a forest code for `r + s`. -/
theorem IsForestCode.append {u v : List ℕ} {r s : ℕ} (hu : u.IsForestCode r)
    (hv : v.IsForestCode s) : (u ++ v).IsForestCode (r + s) :=
  isForestCode_add_iff.2 ⟨u, v, rfl, hu, hv⟩

/-! ### The cycle lemma -/

/-- Up to time `w.length`, the path of the rotation `w.rotate i` at time `s` is the sum of the
steps `w.getD m 0 - 1` of `w` over the indices `m = (i + j) % w.length` for `j < s`, read
cyclically from `i`. -/
theorem lukasiewiczPath_rotate_eq_sum {w : List ℕ} {i s : ℕ} (hs : s ≤ w.length) :
    (w.rotate i).lukasiewiczPath s =
      ∑ j ∈ Finset.range s, ((w.getD ((i + j) % w.length) 0 : ℤ) - 1) := by
  rw [lukasiewiczPath_eq_sum_range (by rwa [length_rotate])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j < w.length := (Finset.mem_range.1 hj).trans_le hs
  rw [getD_eq_getElem _ _ (by rwa [length_rotate]), getElem_rotate, Nat.add_comm j,
    getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]

/-- Suppose `m ≤ w.length` and `k ≤ w.length`. For `k ≤ w.length - m`, the path of
`w.rotate m` at time `k` equals `w.lukasiewiczPath (m + k) - w.lukasiewiczPath m`.
For `w.length - m < k`, it equals the final value of the original path minus its value
at `m`, plus its value at `k - (w.length - m)`. -/
theorem lukasiewiczPath_rotate_of_le {w : List ℕ} {m k : ℕ}
    (hm : m ≤ w.length) (hk : k ≤ w.length) :
    (w.rotate m).lukasiewiczPath k = if k ≤ w.length - m then
      w.lukasiewiczPath (m + k) - w.lukasiewiczPath m
    else w.lukasiewiczPath w.length - w.lukasiewiczPath m +
      w.lukasiewiczPath (k - (w.length - m)) := by
  have hrot := List.sum_take_add_sum_take_rotate
    (l := w.map fun k : ℕ ↦ (k : ℤ) - 1) (r := m) (j := k) (by simpa) (by simpa)
  simp only [← List.map_take, ← List.map_rotate, ← lukasiewiczPath_def, List.length_map] at hrot
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le (by omega), lukasiewiczPath_zero] at hrot
    omega
  · have hmk : w.length ≤ m + k := by
      rw [← Nat.add_sub_of_le hm]
      omega
    rw [lukasiewiczPath_of_length_le hmk] at hrot
    have heq : m + k - w.length = k - (w.length - m) := by omega
    rw [heq] at hrot
    omega

/-- **The cycle lemma.** If a word `w` satisfies `w.sum + r = w.length`, exactly `r` of the
indices `i < w.length` make the rotation `w.rotate i` a forest code for `r`. The count is of
indices, not of distinct rotated words. For `r = 0` both sides vanish: a nonempty word is no
forest code for `0`. -/
theorem card_filter_isForestCode_rotate {w : List ℕ} {r : ℕ} (hw : w.sum + r = w.length) :
    ((Finset.range w.length).filter fun i ↦ (w.rotate i).IsForestCode r).card = r := by
  -- Every rotation has the sum of `w`, so its path ends at `-r`.
  have hend : ∀ i, (w.rotate i).lukasiewiczPath w.length = -r := fun i ↦ by
    simpa using (lukasiewiczPath_length_eq_neg_iff (w := w.rotate i)).2 (by simpa)
  have hcode : ∀ i, (w.rotate i).IsForestCode r ↔ ∀ s < w.length,
      0 < (r : ℤ) + ∑ j ∈ Finset.range s, ((w.getD ((i + j) % w.length) 0 : ℤ) - 1) := fun i ↦ by
    rw [isForestCode_iff, length_rotate, hend, and_iff_left rfl]
    refine forall₂_congr fun s hs ↦ ?_
    rw [lukasiewiczPath_rotate_eq_sum hs.le]
    omega
  have hsum := lukasiewiczPath_eq_sum_range (w := w) le_rfl
  rw [lukasiewiczPath_length_eq_neg_iff.2 hw] at hsum
  rw [Finset.filter_congr fun i _ ↦ hcode i]
  exact TauCeti.card_filter_forall_pos_rotate_eq (y := fun i ↦ (w.getD i 0 : ℤ) - 1)
    (fun i _ ↦ by omega) (by omega)

/-- **The cycle lemma for distinct words.** Let `w` satisfy `w.sum + r = w.length`, and let `m` be
its exponent, that is, `w = tᵐ` with `t` its primitive root. Then `m` times the number of distinct
rotations of `w` that are forest codes for `r` is `r`. For the empty word `r = 0`, and `m = 0`. -/
theorem ncard_setOf_isRotated_and_isForestCode_mul {w : List ℕ} {r : ℕ}
    (hw : w.sum + r = w.length) :
    {v | w ~r v ∧ v.IsForestCode r}.ncard * (w.length / w.primitiveRoot.length) = r := by
  rw [← card_filter_rotate, card_filter_isForestCode_rotate hw]

/-- A word of height `-k`, `k ≥ 1`, has a rotation that is the word of a forest of `k` trees. -/
theorem exists_isForestCode_rotate {w : List ℕ} {k : ℕ} (hk : k ≠ 0)
    (hw : w.wordHeight = -k) :
    ∃ i < w.length, (w.rotate i).IsForestCode k := by
  have hcard := card_filter_isForestCode_rotate (w := w) (r := k) (by
    rwa [← lukasiewiczPath_length_eq_neg_iff, lukasiewiczPath_length_eq_wordHeight])
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (hcard ▸ Nat.pos_of_ne_zero hk)
  exact ⟨i, by simpa using hi⟩

end List

namespace TauCeti

variable {α : Type*}

/-! ### Words of forests are forest codes -/

namespace PlaneForest

/-- The word of a forest of `r` trees is a forest code for `r`. -/
theorem isForestCode_degrees (f : PlaneForest α) : (degrees f).IsForestCode f.length := by
  induction hn : f.size using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain _ | ⟨⟨a, ts⟩, f⟩ := f
    · simp
    · have := ih _ (hn ▸ size_append_lt_size_node_cons a ts f) (ts ++ f) rfl
      rw [degrees_node_cons, List.length_cons, List.isForestCode_cons_succ_iff]
      rwa [List.length_append, add_comm] at this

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
above `-i`. Together with `PlaneForest.lukasiewiczPath_degrees_size_take`, for `i ≤ f.length` the
path first reaches `-i` at the time `(f.take i).size`. -/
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

/-- The word of a tree is primitive: it is not a power `uⁿ` of a word `u` with `n ≥ 2`. The word
of a forest can be such a power: two leaves have the word `[0, 0]`. -/
theorem PlaneTree.isPrimitive_degrees (t : PlaneTree α) : t.degrees.IsPrimitive :=
  List.isPrimitive_of_sum_add_one_eq_length (by simp [sum_degrees_add_one])

/-! ### The walk of an offspring sequence -/

section

open Finset

/-- The Łukasiewicz walk after reading the first `k` offspring counts of `x`. -/
def forestWalk (x : ℕ → ℕ) (k : ℕ) : ℤ :=
  ((List.range k).map x).lukasiewiczPath k

theorem forestWalk_def (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x k = ((List.range k).map x).lukasiewiczPath k := (rfl)

/-- The increments of the forest walk are offspring counts minus one. -/
theorem forestWalk_eq_sum (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x k = ∑ i ∈ range k, ((x i : ℤ) - 1) := by
  rw [forestWalk_def, List.lukasiewiczPath_eq_sum_range (by simp)]
  apply sum_congr rfl
  intro i hi
  simp [List.getD_eq_getElem?_getD, mem_range.mp hi]

@[simp] theorem forestWalk_zero (x : ℕ → ℕ) : forestWalk x 0 = 0 := by
  simp [forestWalk_eq_sum]

theorem forestWalk_succ (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x (k + 1) = forestWalk x k + ((x k : ℤ) - 1) := by
  simp only [forestWalk_eq_sum, sum_range_succ]

/-- Restarting the Łukasiewicz walk at a cut in the offspring sequence. -/
theorem forestWalk_add (x : ℕ → ℕ) (i k : ℕ) :
    forestWalk x (i + k) = forestWalk x i + forestWalk (fun j ↦ x (i + j)) k := by
  simp only [forestWalk_eq_sum, sum_range_add]

/-- Only the first `n` offspring numbers enter the walk up to and including time `n`. -/
theorem dependsOn_forestWalk {k n : ℕ} (hk : k ≤ n) :
    DependsOn (fun x ↦ forestWalk x k) (Set.Iio n) := by
  intro x y h
  dsimp only
  rw [forestWalk_eq_sum, forestWalk_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j ((Finset.mem_range.mp hj).trans_le hk)]

/-- Reading a word starting at index `i` adds its Łukasiewicz path to the walk at `i`. -/
theorem forestWalk_add_eq_lukasiewiczPath {x : ℕ → ℕ} {i k : ℕ} {w : List ℕ}
    (hx : ∀ j < k, x (i + j) = w.getD j 0) (hk : k ≤ w.length) :
    forestWalk x (i + k) = forestWalk x i + w.lukasiewiczPath k := by
  rw [forestWalk_eq_sum, sum_range_add, forestWalk_eq_sum, List.lukasiewiczPath_eq_sum_range hk]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [hx j (mem_range.mp hj)]

/-- A tree word starting at `i` ends at the first strict descent below the walk at `i`. -/
theorem forestWalk_of_tree_degrees {x : ℕ → ℕ} {i : ℕ} {t : PlaneTree α}
    (hx : ∀ j < t.size, x (i + j) = t.degrees.getD j 0) :
    (∀ k, i ≤ k → k < i + t.size → forestWalk x i ≤ forestWalk x k) ∧
      forestWalk x (i + t.size) = forestWalk x i - 1 := by
  obtain ⟨hpos, hend⟩ := List.isForestCode_iff.mp t.isForestCode_degrees
  rw [PlaneTree.length_degrees] at hpos hend
  constructor
  · intro k hik hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
    have hj : j < t.size := by omega
    rw [forestWalk_add_eq_lukasiewiczPath (w := t.degrees)
      (fun l hl ↦ hx l (hl.trans hj)) (by simp; omega)]
    have := hpos j hj
    omega
  · rw [forestWalk_add_eq_lukasiewiczPath hx (by simp), hend]
    omega

/-- The height of vertex `k` in depth-first order. An earlier vertex `j` is an ancestor
exactly when the walk stays at or above its value at `j` through time `k`. -/
def forestHeight (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((range k).filter fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l).card

theorem forestHeight_def (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x k =
      ((range k).filter fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l).card := (rfl)

/-- For `i ≤ k`, the backward weak records through time `k` strictly before `i`,
the ancestors of vertex `k` before the cut. If `i > k`, the index `k` itself qualifies,
and each `k < j < i` qualifies vacuously because `Icc j k` is empty. -/
def ancestorsBefore (x : ℕ → ℕ) (i k : ℕ) : Finset ℕ :=
  (range i).filter fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l

theorem ancestorsBefore_def (x : ℕ → ℕ) (i k : ℕ) :
    ancestorsBefore x i k =
      (range i).filter fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l := (rfl)

@[simp] theorem mem_ancestorsBefore {x : ℕ → ℕ} {i j k : ℕ} :
    j ∈ ancestorsBefore x i k ↔
      j < i ∧ ∀ l, j ≤ l → l ≤ k → forestWalk x j ≤ forestWalk x l := by
  simp [ancestorsBefore]

/-- Shortening the interval preserves ancestors. Extending it does too if the walk
stays above its value at the old endpoint. -/
theorem ancestorsBefore_subset_of_le {x : ℕ → ℕ} {i i' k k' : ℕ}
    (hi : i ≤ i') (hik : i ≤ k)
    (h : ∀ l, k < l → l ≤ k' → forestWalk x k ≤ forestWalk x l) :
    ancestorsBefore x i k ⊆ ancestorsBefore x i' k' := by
  intro j hj
  obtain ⟨hj, hw⟩ := mem_ancestorsBefore.mp hj
  refine mem_ancestorsBefore.mpr ⟨hj.trans_le hi, fun l hjl hl ↦ ?_⟩
  rcases le_or_gt l k with hlk | hkl
  · exact hw l hjl hlk
  · exact (hw k (hj.le.trans hik) le_rfl).trans (h l hkl hl)

theorem forestHeight_eq_card_ancestorsBefore (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x k = (ancestorsBefore x k k).card := by
  rw [forestHeight_def, ancestorsBefore]

private theorem forestHeight_eq_card_of_eqOn {x : ℕ → ℕ} {w : ℕ → ℤ} {n : ℕ}
    (hw : ∀ l ≤ n, forestWalk x l = w l) :
    forestHeight x n = ((range n).filter fun j ↦ ∀ l ∈ Icc j n, w j ≤ w l).card := by
  rw [forestHeight_def]
  apply congrArg Finset.card
  refine filter_congr fun j hj ↦ ?_
  rw [hw j (mem_range.mp hj).le]
  exact forall_congr' fun l ↦ forall_congr' fun hl ↦ by rw [hw l (mem_Icc.mp hl).2]

/-- The height at time `n` uses only the offspring numbers strictly before `n`. -/
theorem dependsOn_forestHeight (n : ℕ) :
    DependsOn (fun x ↦ forestHeight x n) (Set.Iio n) := by
  intro x y h
  dsimp only
  rw [forestHeight_def y]
  exact forestHeight_eq_card_of_eqOn fun _ hl ↦ dependsOn_forestWalk hl h

/-- On any word agreeing with the first `k` letters, the forest height is the backward
weak-record count of the finite Łukasiewicz path through time `k`. -/
theorem forestHeight_eq_card_filter_lukasiewiczPath {x : ℕ → ℕ} {k : ℕ} {w : List ℕ}
    (hx : ∀ j < k, x j = w.getD j 0) (hk : k ≤ w.length) :
    forestHeight x k =
      ((range k).filter fun j ↦ ∀ l ∈ Icc j k, w.lukasiewiczPath j ≤ w.lukasiewiczPath l).card := by
  have hw (i : ℕ) (hi : i ≤ k) : forestWalk x i = w.lukasiewiczPath i := by
    have h := forestWalk_add_eq_lukasiewiczPath (x := x) (i := 0)
      (fun j hj ↦ by simpa using hx j (hj.trans_le hi)) (hi.trans hk)
    simpa using h
  exact forestHeight_eq_card_of_eqOn hw

@[simp] theorem forestHeight_zero (x : ℕ → ℕ) : forestHeight x 0 = 0 := by
  simp [forestHeight_def]

theorem forestHeight_le (x : ℕ → ℕ) (k : ℕ) : forestHeight x k ≤ k := by
  rw [forestHeight_def]
  exact (card_filter_le _ _).trans (card_range k).le

/-- The vertex `k` has height `k`, the largest possible value, exactly when each of the previous
vertices has a child. -/
theorem forestHeight_eq_self_iff {x : ℕ → ℕ} {k : ℕ} :
    forestHeight x k = k ↔ ∀ i < k, x i ≠ 0 := by
  have hcard := card_filter_eq_iff (s := range k)
    (p := fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l)
  rw [card_range, ← forestHeight_def] at hcard
  simp only [hcard, mem_range, mem_Icc, and_imp]
  refine ⟨fun h i hi ↦ ?_, fun h j _ l hjl ↦ ?_⟩
  · have := h i hi (i + 1) i.le_succ hi
    rw [forestWalk_succ] at this
    omega
  · induction l, hjl using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ l _ ih =>
      intro hl
      have := h l hl
      have := ih (Nat.le_of_succ_le hl)
      rw [forestWalk_succ]
      omega

/-- The height can rise by at most one generation in one step. -/
theorem forestHeight_succ_le (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x (k + 1) ≤ forestHeight x k + 1 := by
  simp only [forestHeight_def]
  refine (card_le_card ?_).trans (card_insert_le k _)
  intro j hj
  obtain ⟨hj, h⟩ := mem_filter.mp hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hj) with hj | rfl
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hj,
      fun l hl ↦ h l (Icc_subset_Icc_right (Nat.le_succ k) hl)⟩)
  · exact mem_insert_self _ _

/-- Immediately after the last vertex of a forest prefix the height is zero. -/
theorem forestHeight_size (f : PlaneForest α) (x : ℕ → ℕ)
    (hx : ∀ i < f.size, x i = f.degrees.getD i 0) :
    forestHeight x f.size = 0 := by
  obtain ⟨hpos, hend⟩ := List.isForestCode_iff.mp f.isForestCode_degrees
  rw [PlaneForest.length_degrees] at hpos hend
  rw [forestHeight_eq_card_filter_lukasiewiczPath hx (by simp), card_filter_eq_zero_iff]
  intro j hj h
  have hle := h f.size (mem_Icc.mpr ⟨(mem_range.mp hj).le, le_rfl⟩)
  rw [hend] at hle
  exact (hpos j (mem_range.mp hj)).not_ge hle

end

/-! ### Decoding -/

/-- The unlabelled plane forest decoded from a word of numbers of children: the empty word decodes
to the empty forest, and `k :: w` to the tree whose root has the first `k` trees of the forest
decoded from `w` as children, followed by the remaining trees of that forest. On forest codes
this inverts `PlaneForest.degrees`. -/
def _root_.List.toPlaneForest : List ℕ → PlaneForest Unit
  | [] => []
  | k :: w => .node () (w.toPlaneForest.take k) :: w.toPlaneForest.drop k

@[simp] theorem _root_.List.toPlaneForest_nil : ([] : List ℕ).toPlaneForest = [] := by
  rw [List.toPlaneForest]

@[simp] theorem _root_.List.toPlaneForest_cons (k : ℕ) (w : List ℕ) :
    (k :: w).toPlaneForest = .node () (w.toPlaneForest.take k) :: w.toPlaneForest.drop k := by
  rw [List.toPlaneForest]

namespace PlaneForest

/-- Decoding the word of an unlabelled forest gives the forest back. -/
@[simp] theorem toPlaneForest_degrees (f : PlaneForest Unit) : (degrees f).toPlaneForest = f := by
  induction hn : f.size using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain _ | ⟨⟨⟨⟩, ts⟩, f⟩ := f
    · simp
    · rw [degrees_node_cons, List.toPlaneForest_cons,
        ih _ (hn ▸ size_append_lt_size_node_cons () ts f) (ts ++ f) rfl, List.take_left,
        List.drop_left]

/-- The word of a forest determines the unlabelled forest. -/
theorem degrees_injective : Function.Injective (degrees : PlaneForest Unit → List ℕ) :=
  Function.LeftInverse.injective toPlaneForest_degrees

end PlaneForest

/-- The decoder applied to a forest code for `r` gives a forest of `r` trees with that word. -/
private theorem degrees_toPlaneForest_and_length_toPlaneForest {w : List ℕ} {r : ℕ}
    (h : w.IsForestCode r) :
    PlaneForest.degrees w.toPlaneForest = w ∧ w.toPlaneForest.length = r := by
  induction w generalizing r with
  | nil => simpa [eq_comm] using h
  | cons k w ih =>
    obtain _ | r := r
    · exact absurd h (List.not_isForestCode_cons_zero k w)
    obtain ⟨hdeg, hlen⟩ := ih (List.isForestCode_cons_succ_iff.1 h)
    have hk : (w.toPlaneForest.take k).length = k := List.length_take_of_le (by omega)
    refine ⟨?_, by simp; omega⟩
    rw [List.toPlaneForest_cons, PlaneForest.degrees_node_cons, hk, List.take_append_drop, hdeg]

/-- The decoder applied to a forest code gives a forest with that word. -/
theorem _root_.List.IsForestCode.degrees_toPlaneForest {w : List ℕ} {r : ℕ}
    (h : w.IsForestCode r) : PlaneForest.degrees w.toPlaneForest = w :=
  (degrees_toPlaneForest_and_length_toPlaneForest h).1

/-- The decoder applied to a forest code for `r` gives a forest of `r` trees. -/
theorem _root_.List.IsForestCode.length_toPlaneForest {w : List ℕ} {r : ℕ}
    (h : w.IsForestCode r) : w.toPlaneForest.length = r :=
  (degrees_toPlaneForest_and_length_toPlaneForest h).2

/-! ### The coding theorem -/

/-- **The Łukasiewicz coding of plane forests.** A word is a forest code for `r` exactly when it is
the word of numbers of children, in depth-first order, of a unique unlabelled plane forest of `r`
trees. -/
theorem _root_.List.isForestCode_iff_existsUnique {w : List ℕ} {r : ℕ} :
    w.IsForestCode r ↔ ∃! f : PlaneForest Unit, f.length = r ∧ PlaneForest.degrees f = w := by
  constructor
  · intro h
    refine ⟨w.toPlaneForest, ⟨h.length_toPlaneForest, h.degrees_toPlaneForest⟩, ?_⟩
    rintro f ⟨-, rfl⟩
    exact (PlaneForest.toPlaneForest_degrees f).symm
  · rintro ⟨f, ⟨rfl, rfl⟩, -⟩
    exact f.isForestCode_degrees

/-- The degree word is a bijection from the unlabelled plane forests of `r` trees with `n` vertices
onto the words of length `n` that are forest codes for `r`. -/
theorem PlaneForest.bijOn_degrees (r n : ℕ) :
    Set.BijOn (PlaneForest.degrees : PlaneForest Unit → List ℕ) {f | f.length = r ∧ f.size = n}
      {w | w.length = n ∧ w.IsForestCode r} := by
  refine ⟨?_, PlaneForest.degrees_injective.injOn, ?_⟩
  · rintro f ⟨rfl, rfl⟩
    exact ⟨f.length_degrees, f.isForestCode_degrees⟩
  · rintro w ⟨rfl, hw⟩
    refine ⟨w.toPlaneForest, ⟨hw.length_toPlaneForest, ?_⟩, hw.degrees_toPlaneForest⟩
    rw [← PlaneForest.length_degrees, hw.degrees_toPlaneForest]

namespace PlaneTree

/-- The word of a tree determines the unlabelled tree. -/
theorem degrees_injective : Function.Injective (degrees : PlaneTree Unit → List ℕ) := by
  intro s t h
  simpa using PlaneForest.degrees_injective
    (by simpa using h : PlaneForest.degrees [s] = PlaneForest.degrees [t])

/-- Unlabelled plane trees form a countable type via their injective Łukasiewicz coding. -/
instance : Countable (PlaneTree Unit) :=
  Function.Injective.countable PlaneTree.degrees_injective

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
    [2, 0, 0].toPlaneForest = [node () [node () [], node () []]] :=
  ⟨by decide, rfl⟩

/-- `[0, 2, 0]` has the same sum, but its path reaches `-1` at time `1`: it codes no tree. -/
example : [0, 2, 0].lukasiewiczPath 1 = -1 ∧ ¬[0, 2, 0].IsForestCode 1 := by
  decide

/-- `[1, 0, 1, 0]` has the path `0, 0, -1, -1, -2`: it codes a forest of two trees and no tree. -/
example : (List.range 5).map [1, 0, 1, 0].lukasiewiczPath = [0, 0, -1, -1, -2] ∧
    [1, 0, 1, 0].IsForestCode 2 ∧ ¬[1, 0, 1, 0].IsForestCode 1 := by
  decide

example : [1, 0, 1, 0].toPlaneForest = [node () [node () []], node () [node () []]] :=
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
