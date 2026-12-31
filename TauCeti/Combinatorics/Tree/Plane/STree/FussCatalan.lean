/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.FussCatalan
public import TauCeti.Combinatorics.Tree.Plane.STree.Basic

/-!
# Plane trees with one outdegree

For a natural number `k`, the plane `{k}`-trees are the plane trees in which every vertex has `0`
or `k` children. A plane `{k}`-tree with `j` internal vertices has `k j + 1` vertices and
`(k - 1) j + 1` leaves, so the sets `sTrees {k} n m` are empty for all other pairs `(n, m)`. For
`k ≠ 0` the plane `{k}`-trees with `j` internal vertices are counted by the Fuss–Catalan number
`fussCatalan k j = C(k j + 1, j) / (k j + 1)`.

These are the statements of `TauCeti.PlaneTree.size_eq_mul_count_degrees_add_one`,
`TauCeti.PlaneTree.count_zero_degrees_eq` and
`TauCeti.PlaneTree.card_planeTree_count_degrees_eq_fussCatalan`, which describe the trees through
their depth-first words, read for the sets `sTrees {k} n m` of plane `{k}`-trees with `n` vertices
and `m` leaves. For `k = 2` the count is the Catalan count `TauCeti.PlaneTree.ncard_sTrees_two`,
which is proved through binary trees.

## Main results

* `TauCeti.PlaneTree.sTrees_singleton_nonempty_iff`: there is a plane `{k}`-tree with `n` vertices
  and `m` leaves exactly when `n = k j + 1` and `m = (k - 1) j + 1` for some `j`.
* `TauCeti.PlaneTree.sTrees_singleton_eq`: for `k ≠ 0`, the plane `{k}`-trees with `k j + 1`
  vertices and `(k - 1) j + 1` leaves are those with `j` vertices with `k` children.
* `TauCeti.PlaneTree.ncard_sTrees_singleton`: for `k ≠ 0` there are `fussCatalan k j` plane
  `{k}`-trees with `k j + 1` vertices and `(k - 1) j + 1` leaves.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.2.2, p. 172.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example I.14, (70), p. 68.
-/

public section

namespace TauCeti.PlaneTree

variable {k n m : ℕ}

/-- The plane `{k}`-trees are the plane trees in which every vertex has `0` or `k` children. -/
theorem isSTree_singleton_iff {α : Type*} {t : PlaneTree α} :
    t.IsSTree {k} ↔ ∀ d ∈ t.degrees, d = 0 ∨ d = k := by
  simp [isSTree_iff]

/-- For `k ≠ 0`, the plane `{k}`-trees with `k j + 1` vertices and `(k - 1) j + 1` leaves are the
plane `{k}`-trees with `j` vertices with `k` children. -/
theorem sTrees_singleton_eq (hk : k ≠ 0) (j : ℕ) :
    sTrees {k} (k * j + 1) ((k - 1) * j + 1) = {t | t.IsSTree {k} ∧ t.degrees.count k = j} := by
  ext t
  rw [mem_sTrees_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ht, hn, _⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hj⟩ ↦ ⟨ht, ?_, ?_⟩⟩
  · rw [size_eq_mul_count_degrees_add_one (isSTree_singleton_iff.1 ht)] at hn
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) (Nat.add_right_cancel hn)
  · rw [size_eq_mul_count_degrees_add_one (isSTree_singleton_iff.1 ht), hj]
  · rw [leafCount_def, count_zero_degrees_eq (isSTree_singleton_iff.1 ht), hj]

/-- **Fuss–Catalan numbers count plane `{k}`-trees** (Stanley, *Enumerative Combinatorics 2*,
Proposition 6.2.2). For `k ≠ 0`, the number of plane `{k}`-trees with `k j + 1` vertices and
`(k - 1) j + 1` leaves, that is, with `j` internal vertices, is the Fuss–Catalan number
`fussCatalan k j = C(k j + 1, j) / (k j + 1)`. For `k = 0` this fails at `j = 2`: the one-vertex
tree is the only plane `{0}`-tree, while `fussCatalan 0 2 = 0`. -/
theorem ncard_sTrees_singleton (hk : k ≠ 0) (j : ℕ) :
    (sTrees {k} (k * j + 1) ((k - 1) * j + 1)).ncard = Nat.fussCatalan k j := by
  rw [sTrees_singleton_eq hk, ← card_planeTree_count_degrees_eq_fussCatalan hk j,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ and_congr_left' isSTree_singleton_iff)

/-- **The sizes of plane `{k}`-trees.** There is a plane `{k}`-tree with `n` vertices and `m`
leaves exactly when `n = k j + 1` and `m = (k - 1) j + 1` for some `j`; for all other pairs
`(n, m)` the set `sTrees {k} n m` is empty. For `k ≠ 0` such a `j` is unique and is the number of
internal vertices, see `sTrees_singleton_eq`. For `k = 0` the only such pair is `n = m = 1`, and
every `j` is a witness. -/
theorem sTrees_singleton_nonempty_iff :
    (sTrees {k} n m).Nonempty ↔ ∃ j, n = k * j + 1 ∧ m = (k - 1) * j + 1 := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨j, hn, hm⟩ ↦ ?_⟩
  · -- `j` is the number of vertices with `k` children.
    obtain ⟨hS, rfl, rfl⟩ := mem_sTrees_iff.1 ht
    rw [isSTree_singleton_iff] at hS
    refine ⟨_, size_eq_mul_count_degrees_add_one hS, ?_⟩
    rw [leafCount_def, count_zero_degrees_eq hS]
  subst hn hm
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨leaf (), by simp⟩
  -- For `k ≠ 0` the set has `fussCatalan k j` elements, and `(k j + 1) fussCatalan k j` is the
  -- positive binomial coefficient `C(k j + 1, j)`.
  refine Set.nonempty_of_ncard_ne_zero ?_
  rw [ncard_sTrees_singleton hk, ← Nat.pos_iff_ne_zero]
  refine Nat.pos_of_mul_pos_left (a := k * j + 1) ?_
  rw [Nat.mul_fussCatalan]
  exact Nat.choose_pos (Nat.le_succ_of_le (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hk)))

end TauCeti.PlaneTree
