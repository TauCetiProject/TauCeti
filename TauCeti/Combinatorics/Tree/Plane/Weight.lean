/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Combinatorics.Tree.Plane.Mirror
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Combinatorics.Tree.Plane.ForgetOrder
import TauCeti.Combinatorics.Tree.Plane.Vervaat

/-!
# Product weights of plane trees

The product weight of a plane tree multiplies a weight indexed by the number of children over
all vertices. The partition function sums these weights over the unlabelled trees of a fixed
size. The marked-tree form of the discrete Vervaat transform turns sums over trees with a marked
index into sums over degree words (`TauCeti.PlaneTree.tsum_degrees_rotate_eq_tsum`), and so
identifies the partition function multiplied by the tree size with a sum over degree words.

Tilting the weights by `a * b ^ k` multiplies `Z_n` by `a ^ n * b ^ (n - 1)`. The partition
function vanishes when `w 0 = 0`, and at every size other than one when `w` charges no positive
integer. Every tree has weight one for the constant weight sequence one, whose partition function
at positive size `n` is `catalan (n - 1)`. Mirroring a tree permutes its degrees and so preserves
every product weight.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), equations (2.3)–(2.5), p. 6, (4.1)–(4.3), p. 9,
  and the proof of Theorem 14.5, pp. 63–64.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.Weight`, theorems
  `BGW.PlaneTree.weight_node` and `BGW.PlaneTree.weight_mirror`: an earlier Lean formalization, in
  a W-type encoding of plane trees, of product weights, their node recursion and their invariance
  under mirroring (proved there by induction on the tree, here from the permutation of the
  degrees); and module `BGW.Tree.Tilting`, theorem
  `BGW.PlaneTree.weight_tilt`, whose statement and proof `weight_tilt` follows.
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
  induction ts with
  | nil => simp
  | cons t ts ih => simp [weight_def, List.map_append, List.prod_append, ih]

/-- At a node, the product weight is the root's weight times the product of its children's
weights. -/
@[simp] theorem weight_node {α : Type*} (w : ℕ → ℝ≥0∞) (a : α) (ts : List (PlaneTree α)) :
    (node a ts).weight w = w ts.length * (ts.map (weight w)).prod := by
  rw [weight_def, degrees_node, List.map_cons, List.prod_cons, prod_map_forest_degrees]

/-- A leaf has weight given by the weight of degree zero, independently of its label. -/
@[simp] theorem weight_leaf {α : Type*} (w : ℕ → ℝ≥0∞) (a : α) :
    (leaf a).weight w = w 0 := by
  simp [leaf_def]

/-- Every tree has weight one for the constant weight sequence one. -/
@[simp] theorem weight_one {α : Type*} (t : PlaneTree α) : t.weight (fun _ ↦ 1) = 1 := by
  rw [weight_def, List.prod_map_one]

/-- Mirroring a tree preserves its product weight. -/
@[simp, simp↓] theorem weight_mirror {α : Type*} (w : ℕ → ℝ≥0∞) (t : PlaneTree α) :
    t.mirror.weight w = t.weight w := by
  rw [weight_def, weight_def]
  exact ((degrees_mirror_perm t).map w).prod_eq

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

/-- When `w 0 = 0`, every partition function vanishes, since a finite tree has a leaf. -/
theorem partitionFunction_eq_zero_of_apply_zero_eq_zero {w : ℕ → ℝ≥0∞} (h : w 0 = 0) (n : ℕ) :
    partitionFunction w n = 0 := by
  rw [partitionFunction_def, tsum_eq_zero_iff]
  rintro ⟨t, -⟩
  have hleaf : 0 ∈ t.degrees := by
    rw [← List.count_pos_iff, ← leafCount_forgetPlane]
    exact t.forgetPlane.one_le_leafCount
  rw [weight_def]
  exact List.prod_eq_zero (List.mem_map.2 ⟨0, hleaf, h⟩)

/-- When `w` charges no positive integer, the partition function at every size `n ≠ 1` vanishes,
since a tree with at least two vertices has a vertex with a child. At `n = 1` it is `w 0`. -/
theorem partitionFunction_eq_zero_of_forall_ne_zero_apply_eq_zero {w : ℕ → ℝ≥0∞}
    (h : ∀ k ≠ 0, w k = 0) {n : ℕ} (hn : n ≠ 1) : partitionFunction w n = 0 := by
  rw [partitionFunction_def, tsum_eq_zero_iff]
  rintro ⟨t, ht⟩
  have hsum := t.sum_degrees_add_one
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ t.degrees, k ≠ 0 := by
    by_contra! h0
    have := List.sum_eq_zero h0
    lia
  rw [weight_def]
  exact List.prod_eq_zero (List.mem_map.2 ⟨k, hk, h k hk0⟩)

/-- Tilting the weights by `a * b ^ k` multiplies the weight of a tree with `n` vertices by
`a ^ n * b ^ (n - 1)`: one factor `a` for each vertex and one factor `b` for each edge. -/
theorem weight_tilt {α : Type*} (w : ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (t : PlaneTree α) :
    t.weight (fun k ↦ a * b ^ k * w k) = a ^ t.size * b ^ (t.size - 1) * t.weight w := by
  have hpow (ds : List ℕ) : (ds.map fun k ↦ b ^ k).prod = b ^ ds.sum := by
    rw [← Fin.prod_univ_fun_getElem, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_getElem]
  have hs : t.degrees.sum = t.size - 1 := Nat.eq_sub_of_add_eq (sum_degrees_add_one t)
  rw [weight_def, weight_def, List.prod_map_mul, List.prod_map_mul]
  simp [hpow, hs]

/-- Tilting the weights by `a * b ^ k` multiplies the partition function at size `n` by
`a ^ n * b ^ (n - 1)` (Janson, (4.1)–(4.3), p. 9). No hypothesis on `a`, `b` or `n` is needed: at
`n = 0` both sides vanish. -/
theorem partitionFunction_tilt (w : ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (n : ℕ) :
    partitionFunction (fun k ↦ a * b ^ k * w k) n =
      a ^ n * b ^ (n - 1) * partitionFunction w n := by
  rw [partitionFunction_def, partitionFunction_def]
  calc
    (∑' t : {t : PlaneTree Unit // t.size = n}, t.val.weight (fun k ↦ a * b ^ k * w k)) =
        ∑' t : {t : PlaneTree Unit // t.size = n},
          a ^ n * b ^ (n - 1) * t.val.weight w := by
      apply tsum_congr
      intro t
      rw [weight_tilt, t.property]
    _ = _ := ENNReal.tsum_mul_left

/-- For the constant weight one and positive `n`, the partition function is the number of plane
trees of size `n`, namely `catalan (n - 1)`. The hypothesis excludes `n = 0`, where the left side
vanishes but `catalan (0 - 1) = 1`. -/
theorem partitionFunction_one {n : ℕ} (hn : 1 ≤ n) :
    partitionFunction (fun _ ↦ 1) n = catalan (n - 1) := by
  let _ : Finite {t : PlaneTree Unit // t.size = n} := Nat.finite_of_card_ne_zero (by
    rw [card_planeTree_size hn]
    exact (Nat.catalan_pos _).ne')
  rw [partitionFunction_def]
  calc
    (∑' t : {t : PlaneTree Unit // t.size = n}, t.val.weight (fun _ ↦ 1)) =
        ∑' _t : {t : PlaneTree Unit // t.size = n}, (1 : ℝ≥0∞) :=
      tsum_congr fun t ↦ weight_one t.val
    _ = (Nat.card {t : PlaneTree Unit // t.size = n} : ℝ≥0∞) := by
      rw [ENNReal.tsum_one, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    _ = _ := by rw [card_planeTree_size hn]

/-- Reindex a sum over admissible degree lists as one over finite degree words. -/
private theorem tsum_list_eq_tsum_fin (F : List ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' x : {x : List ℕ // x.length = n ∧ x.sum + 1 = n}, F x.val) =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, F (List.ofFn x.val) := by
  have hlist (x : Fin n → ℕ) :
      ((Equiv.vectorEquivFin ℕ n).symm x).val = List.ofFn x := by
    -- This pin has no `vectorEquivFin_symm_apply`; the inverse is definitionally `ofFn`.
    have hvec : (Equiv.vectorEquivFin ℕ n).symm x = List.Vector.ofFn x := rfl
    rw [hvec]
    exact List.Vector.toList_ofFn x
  let toVector := (Equiv.vectorEquivFin ℕ n).symm.subtypeEquiv
    (p := fun x => (∑ i, x i) + 1 = n) (q := fun x => x.val.sum + 1 = n)
    (fun x => by rw [hlist, List.sum_ofFn])
  let toList := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : List ℕ => x.length = n) (fun x => x.sum + 1 = n)
  let degreeWordEquiv := toVector.trans toList
  have degreeWordEquiv_apply (x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}) :
      (degreeWordEquiv x).val = List.ofFn x.val := by
    calc
      _ = (toList (toVector x)).val :=
        congrArg Subtype.val (Equiv.trans_apply toVector toList x)
      _ = (toVector x).val.val :=
        Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe
          (fun l : List ℕ => l.length = n) (fun l => l.sum + 1 = n) (toVector x)
      _ = List.ofFn x.val := by
        have hv : (toVector x).val = (Equiv.vectorEquivFin ℕ n).symm x.val := by
          rw [Equiv.subtypeEquiv_apply]
        rw [hv, hlist]
  symm
  simpa only [degreeWordEquiv_apply] using
    (Equiv.tsum_eq degreeWordEquiv (fun x => F x.val))

/-- Summing a function of the degree word rotated by a mark, over the plane trees with `n` vertices
and the marks `i < n`, gives its sum over all words of `n` numbers adding up to `n - 1`: each such
word is the rotated degree word of exactly one marked tree. At `n = 0` both sums are empty. -/
theorem tsum_degrees_rotate_eq_tsum (F : List ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' p : {t : PlaneTree Unit // t.size = n} × Fin n, F (p.1.val.degrees.rotate p.2)) =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, F (List.ofFn x.val) := by
  rw [← tsum_list_eq_tsum_fin F n]
  simpa only [markedTreeEquivRotatedDegrees_apply] using
    Equiv.tsum_eq (markedTreeEquivRotatedDegrees n) fun x ↦ F x.val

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
    _ = ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i) := by
      simpa only [weight_def, List.map_rotate, List.prod_rotate, List.map_ofFn, List.prod_ofFn,
        Function.comp_apply] using tsum_degrees_rotate_eq_tsum (fun x ↦ (x.map w).prod) n

end TauCeti.PlaneTree
