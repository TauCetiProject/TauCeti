/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.BridgeLabelling

/-!
# Examples of bridge labellings

The tree with one edge has one bridge labelling, in which the child has the label `0` of the root,
whereas it has three labellings in the sense of `TauCeti.PlaneTree.IsLabelling`. The trees whose
root has two or three children, all of them leaves, have `3` and `10` bridge labellings. The tree
whose root has one child, which has two children that are leaves, has `3`.

There are three bridge-labelled trees with exactly three vertices, two of them leaves and one with
two children: the three bridge labellings of the only plane tree with these numbers of children.
-/

public section

namespace TauCeti.Examples.BridgeLabelling

open PlaneTree

example : Nat.card {ℓ // (leaf ()).IsBridgeLabelling ℓ} = 1 := by
  simp [natCard_bridgeLabelling]

example : Nat.card {ℓ // (node () [leaf ()]).IsBridgeLabelling ℓ} = 1 := by
  simp [natCard_bridgeLabelling]

/-- In a bridge labelling of the tree with one edge the child has label `0`. -/
example {ℓ : List ℕ → ℤ} (h : (node () [leaf ()]).IsBridgeLabelling ℓ) : ℓ [1] = 0 := by
  simpa [h.apply_nil] using h.apply_append_degreeAt (u := []) (by simp)

example : Nat.card {ℓ // (node () [leaf (), leaf ()]).IsBridgeLabelling ℓ} = 3 := by
  simp [natCard_bridgeLabelling]

example : Nat.card {ℓ // (node () [leaf (), leaf (), leaf ()]).IsBridgeLabelling ℓ} = 10 := by
  norm_num [natCard_bridgeLabelling, Nat.choose]

example : Nat.card {ℓ // (node () [node () [leaf (), leaf ()]]).IsBridgeLabelling ℓ} = 3 := by
  simp [natCard_bridgeLabelling]

/-- The type `m` with two leaves and one vertex with two children: here `m.multinomial = 3`, the
number of vertices is `3`, and there are three bridge-labelled trees. -/
example : Nat.card {x : BridgeLabelledTree 2 //
    ∀ k, x.val.1.degrees.count k = (Finsupp.single 0 2 + Finsupp.single 2 1 : ℕ →₀ ℕ) k} = 3 := by
  have hm : (Finsupp.single 0 2 + Finsupp.single 2 1 : ℕ →₀ ℕ).multinomial = 3 := by
    rw [Finsupp.multinomial_eq_of_support_subset (s := {0, 2}) (by
      intro k; simp [Finsupp.single_apply]; omega), Nat.binomial_eq_choose (by decide)]
    simp
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 2)
    ((Finsupp.mul_natCard_bridgeLabelledTree_count_degrees _ ?_ ?_).trans ?_)
  · rw [Finsupp.sum_add_index'] <;> simp
  · rw [Finsupp.sum_add_index'] <;> simp [mul_add]
  · rw [hm, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
    simp

end TauCeti.Examples.BridgeLabelling
