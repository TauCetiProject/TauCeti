/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Tree.Plane.Vervaat

/-!
# Product weights of plane trees

The product weight of a plane tree multiplies a weight indexed by the number of children over
all vertices. The partition function sums these weights over the unlabelled trees of a fixed
size. The marked-tree form of the discrete Vervaat transform identifies the partition function
multiplied by the tree size with a sum over degree words.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), equations (2.3)–(2.5), p. 6, and the proof of
  Theorem 14.5, pp. 63–64.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.Weight`, theorem
  `BGW.PlaneTree.weight_node`: an earlier Lean formalization, in a W-type encoding of plane
  trees, of product weights and their node recursion.
-/

public section

open scoped ENNReal

namespace TauCeti.PlaneTree

/-- The product weight `∏ v, w (degree v)` of a plane tree, written as the product of the mapped
depth-first degree word. The labels do not affect the weight. -/
noncomputable def weight {α : Type*} (w : ℕ → ℝ≥0∞) (t : PlaneTree α) : ℝ≥0∞ :=
  (t.degrees.map w).prod

/-- The product weight is the product of the mapped depth-first degree word. -/
theorem weight_def {α : Type*} (w : ℕ → ℝ≥0∞) (t : PlaneTree α) :
    t.weight w = (t.degrees.map w).prod := (rfl)

private theorem prod_map_forest_degrees {α : Type*} (w : ℕ → ℝ≥0∞)
    (ts : PlaneForest α) :
    ((PlaneForest.degrees ts).map w).prod = (ts.map (weight w)).prod := by
  rw [PlaneForest.degrees_eq_flatMap, List.map_flatMap, List.flatMap_def, List.prod_flatten,
    List.map_map]
  simp only [Function.comp_def, ← weight_def]

/-- At a node, the product weight is the root's weight times the product of its children's
weights. -/
@[simp] theorem weight_node {α : Type*} (w : ℕ → ℝ≥0∞) (a : α) (ts : List (PlaneTree α)) :
    (node a ts).weight w = w ts.length * (ts.map (weight w)).prod := by
  rw [weight_def, degrees_node, List.map_cons, List.prod_cons, prod_map_forest_degrees]

/-- The partition function `Z_n(w) = ∑_{|t| = n} w(t)` on plane trees with `n` vertices. -/
noncomputable def partitionFunction (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' t : {t : PlaneTree Unit // t.size = n}, t.val.weight w

/-- The partition function is the sum of product weights over unlabelled trees of size `n`. -/
theorem partitionFunction_def (w : ℕ → ℝ≥0∞) (n : ℕ) :
    partitionFunction w n = ∑' t : {t : PlaneTree Unit // t.size = n}, t.val.weight w := (rfl)

/-- There are no plane trees with zero vertices, so the size-zero partition function vanishes. -/
@[simp] theorem partitionFunction_zero (w : ℕ → ℝ≥0∞) : partitionFunction w 0 = 0 := by
  let : IsEmpty {t : PlaneTree Unit // t.size = 0} :=
    ⟨fun t => Nat.ne_of_gt t.val.size_pos t.property⟩
  simp [partitionFunction_def]

/-- The constrained degree tuples are equivalent to the constrained degree lists produced by the
marked-tree Vervaat equivalence. -/
private noncomputable def finDegreeWordsEquivRotatedDegrees (n : ℕ) :
    {x : Fin n → ℕ // (∑ i, x i) + 1 = n} ≃
      {x : List ℕ // x.length = n ∧ x.sum + 1 = n} :=
  ((Equiv.vectorEquivFin ℕ n).symm.subtypeEquiv
    (p := fun x => (∑ i, x i) + 1 = n)
    (q := fun x : List.Vector ℕ n => x.val.sum + 1 = n) (fun x => by
      -- The inverse vector equivalence is `List.Vector.ofFn` by definition.
      change ((∑ i, x i) + 1 = n) ↔ (List.Vector.ofFn x).toList.sum + 1 = n
      rw [List.Vector.toList_ofFn, List.sum_ofFn])).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : List ℕ => x.length = n)
      (fun x => x.sum + 1 = n))

private theorem finDegreeWordsEquivRotatedDegrees_apply {n : ℕ}
    (x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}) :
    (finDegreeWordsEquivRotatedDegrees n x : List ℕ) = List.ofFn x.val := by
  -- The composite equivalence sends `x` to its vector and then to the vector's underlying list.
  change (List.Vector.ofFn x.val).toList = List.ofFn x.val
  exact List.Vector.toList_ofFn x.val

/-- `(n : ℝ≥0∞) * partitionFunction w n` equals
`∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i)`.
When `n = 0`, the admissible degree-word subtype is empty. The conclusion applies to arbitrary
`ℝ≥0∞` weights, without finiteness or cancellation hypotheses. -/
theorem mul_partitionFunction_eq_tsum_prod (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (n : ℝ≥0∞) * partitionFunction w n =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i) := by
  calc
    (n : ℝ≥0∞) * partitionFunction w n =
        ∑' p : {t : PlaneTree Unit // t.size = n} × Fin n, p.1.val.weight w := by
      rw [partitionFunction_def, tsum_prod', ← ENNReal.tsum_mul_left]
      congr 1
      funext t
      rw [tsum_fintype]
      simp [nsmul_eq_mul]
    _ = ∑' x : {x : List ℕ // x.length = n ∧ x.sum + 1 = n}, (x.val.map w).prod := by
      simpa only [weight_def, markedTreeEquivRotatedDegrees_apply, List.map_rotate,
        List.prod_rotate] using
        (Equiv.tsum_eq (markedTreeEquivRotatedDegrees n)
          (fun x : {x : List ℕ // x.length = n ∧ x.sum + 1 = n} => (x.val.map w).prod))
    _ = ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i) := by
      symm
      simpa only [finDegreeWordsEquivRotatedDegrees_apply, List.map_ofFn,
        List.prod_ofFn, Function.comp_apply] using
        (Equiv.tsum_eq (finDegreeWordsEquivRotatedDegrees n)
          (fun x : {x : List ℕ // x.length = n ∧ x.sum + 1 = n} => (x.val.map w).prod))

end TauCeti.PlaneTree
