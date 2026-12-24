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
import TauCeti.Combinatorics.Enumerative.WeightedWords
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Combinatorics.Tree.Plane.ForgetOrder
import TauCeti.Combinatorics.Tree.Plane.Vervaat
import TauCeti.Data.List.Finite

/-!
# Product weights of plane trees

The product weight of a plane tree multiplies a weight indexed by the number of children over
all vertices. The partition function sums these weights over the unlabelled trees of a fixed
size. Kemperman's formula `TauCeti.PlaneForest.mul_tsum_prod_degrees_eq_mul_tsum_prod` identifies
the total weight of the forests of `r` trees with `n` vertices, multiplied by `n`, with `r` times a
sum over degree words. The case `r = 1` identifies the partition function multiplied by the tree
size with a sum over degree words (`TauCeti.PlaneTree.mul_partitionFunction_eq_tsum_prod`). For
arbitrary functions of the degree word, the marked-tree form of the discrete Vervaat transform turns
sums over trees with a marked index into sums over degree words
(`TauCeti.PlaneTree.tsum_degrees_rotate_eq_tsum`).

Tilting the weights by `a * b ^ k` multiplies `Z_n` by `a ^ n * b ^ (n - 1)`. The partition
function vanishes when `w 0 = 0`, and at every size other than one when `w` charges no positive
integer. When `w` charges only multiples of `d`, it vanishes at every size not congruent to `1`
modulo `d` (`TauCeti.PlaneTree.modEq_one_of_partitionFunction_ne_zero`). Every tree has weight one
for the constant weight sequence one, whose partition function at positive size `n` is
`catalan (n - 1)`. Mirroring a tree permutes its degrees and so preserves every product weight.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), equations (2.3)–(2.5), p. 6, (4.1)–(4.3), p. 9,
  and the proof of Theorem 14.5, pp. 63–64.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  (6.14), p. 128: Kemperman's formula for forests.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.Weight`, theorems
  `BGW.PlaneTree.weight_node` and `BGW.PlaneTree.weight_mirror`: an earlier Lean formalization, in
  a W-type encoding of plane trees, of product weights, their node recursion and their invariance
  under mirroring (proved there by induction on the tree, here from the permutation of the
  degrees); and module `BGW.Tree.Tilting`, theorem
  `BGW.PlaneTree.weight_tilt`, whose statement and proof `weight_tilt` follows. Its module
  `BGW.Tree.ForestCycle`, theorem `BGW.natCast_mul_forestWeight`, has the weighted formula for
  forests; the proof here is not adapted from it.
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

/-- The product weight of a plane tree vanishes exactly when one of its vertices has weight zero. -/
theorem weight_eq_zero_iff {α : Type*} {w : ℕ → ℝ≥0∞} {t : PlaneTree α} :
    t.weight w = 0 ↔ ∃ k ∈ t.degrees, w k = 0 := by
  simp [weight_def]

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

/-- When `w` charges only multiples of `d`, the partition function vanishes at every size not
congruent to `1` modulo `d`, since a tree with `n` vertices has `n - 1` edges. For `d = 0`, the
weights charge at most `0`, and the only size left is `1`. -/
theorem modEq_one_of_partitionFunction_ne_zero {w : ℕ → ℝ≥0∞} {d n : ℕ}
    (h : ∀ k, w k ≠ 0 → d ∣ k) (hn : partitionFunction w n ≠ 0) : n ≡ 1 [MOD d] := by
  obtain ⟨⟨t, rfl⟩, ht⟩ : ∃ t : {t : PlaneTree Unit // t.size = n}, t.val.weight w ≠ 0 := by
    rwa [partitionFunction_def, Ne, tsum_eq_zero_iff, not_forall] at hn
  have hdvd : d ∣ t.degrees.sum :=
    List.dvd_sum fun k hk ↦ h k fun hk0 ↦ ht (weight_eq_zero_iff.2 ⟨k, hk, hk0⟩)
  rw [← t.sum_degrees_add_one]
  exact Nat.add_modEq_right_iff.2 hdvd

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

/-- Summing a function of the degree word rotated by a mark, over the plane trees with `n` vertices
and the marks `i < n`, gives its sum over all words of `n` numbers adding up to `n - 1`: each such
word is the rotated degree word of exactly one marked tree. At `n = 0` both sums are empty. -/
theorem tsum_degrees_rotate_eq_tsum (F : List ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' p : {t : PlaneTree Unit // t.size = n} × Fin n, F (p.1.val.degrees.rotate p.2)) =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, F (List.ofFn x.val) := by
  rw [← tsum_list_length_sum_eq_tsum_fin F n 1 n]
  simpa only [markedTreeEquivRotatedDegrees_apply] using
    Equiv.tsum_eq (markedTreeEquivRotatedDegrees n) fun x ↦ F x.val

end TauCeti.PlaneTree

namespace TauCeti.PlaneForest

/-- **Kemperman's formula with weights.** The total weight of the plane forests of `r` trees with
`n` vertices, multiplied by `n`, is `r` times the total weight of the words `x` of length `n` with
`(∑ i, x i) + r = n`, where a vertex with `k` children and a letter `k` both have weight `w k`
(Pitman, (6.14)). It holds for arbitrary weights in `[0, ∞]`. For `n = 0` both sides
vanish, and for `n < r` both sums are empty. -/
theorem mul_tsum_prod_degrees_eq_mul_tsum_prod (w : ℕ → ℝ≥0∞) (r n : ℕ) :
    (n : ℝ≥0∞) * ∑' f : {f : PlaneForest Unit // f.length = r ∧ f.size = n},
        (f.val.degrees.map w).prod =
      r * ∑' x : {x : Fin n → ℕ // (∑ i, x i) + r = n}, ∏ i, w (x.val i) := by
  have hword := tsum_list_length_sum_eq_tsum_fin (fun x ↦ (x.map w).prod) n r n
  simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] at hword
  have hforest := tsum_prod_map_eq_tsum_natCard_mul w (degrees_injective.comp
    (Subtype.val_injective (p := fun f : PlaneForest Unit ↦
      f.length = r ∧ f.size = n))).finite_coe_multiset_eq
  simp only [Function.comp_apply] at hforest
  rw [← hword, hforest,
    tsum_prod_map_eq_tsum_natCard_mul w Subtype.val_injective.finite_coe_multiset_eq,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  -- Being an ordering of `M` is invariant under rotation, so the unweighted count applies.
  have hcard := mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate r n
    (fun x ↦ (x : Multiset ℕ) = M)
    fun x i hx ↦ (Multiset.coe_eq_coe.2 (x.rotate_perm i)).trans hx
  simp only [← and_assoc] at hcard
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun f : PlaneForest Unit ↦
      (f.degrees : Multiset ℕ) = M),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun x : List ℕ ↦
      (x : Multiset ℕ) = M)]
  rw [← mul_assoc, ← mul_assoc]
  exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ≥0∞) * (M.map w).prod) hcard

end TauCeti.PlaneForest

namespace TauCeti.PlaneTree

/-- `(n : ℝ≥0∞) * partitionFunction w n` equals
`∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i)`.
It is the case of one tree of Kemperman's formula
`TauCeti.PlaneForest.mul_tsum_prod_degrees_eq_mul_tsum_prod`. When `n = 0`, the
admissible degree-word subtype is empty. The conclusion applies to arbitrary `ℝ≥0∞` weights, without
finiteness or cancellation hypotheses. -/
theorem mul_partitionFunction_eq_tsum_prod (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (n : ℝ≥0∞) * partitionFunction w n =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i) := by
  -- A tree is a forest of one tree.
  let g (t : {t : PlaneTree Unit // t.size = n}) :
      {f : PlaneForest Unit // f.length = 1 ∧ f.size = n} := ⟨[t.val], by simp [t.property]⟩
  have hg : Function.Bijective g := by
    refine ⟨fun s t h ↦ Subtype.ext (by simpa [g] using h), ?_⟩
    rintro ⟨f, hf, hn⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hf
    exact ⟨⟨t, by simpa using hn⟩, rfl⟩
  have h := PlaneForest.mul_tsum_prod_degrees_eq_mul_tsum_prod w 1 n
  rw [Nat.cast_one, one_mul, ← (Equiv.ofBijective g hg).tsum_eq] at h
  simpa only [Equiv.ofBijective_apply, g, PlaneForest.degrees_singleton, partitionFunction_def,
    weight_def] using h

end TauCeti.PlaneTree
