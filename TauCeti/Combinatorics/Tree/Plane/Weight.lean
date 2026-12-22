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
import Mathlib.Data.List.Permutation
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Product weights of plane trees

The product weight of a plane tree multiplies a weight indexed by the number of children over
all vertices. The partition function sums these weights over the unlabelled trees of a fixed
size. Kemperman's formula `TauCeti.PlaneForest.mul_tsum_prod_degrees_eq_mul_tsum_prod` identifies
the total weight of the forests of `r` trees with `n` vertices, multiplied by `n`, with `r` times a
sum over degree words; for `r = 1` it computes the partition function. Tilting the weights by
`a * b ^ k` multiplies `Z_n` by `a ^ n * b ^ (n - 1)`. Every tree has weight one for the constant
weight sequence one, whose partition function at positive size `n` is `catalan (n - 1)`. Mirroring
a tree permutes its degrees and so preserves every product weight.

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

/-- Reindex a weighted sum over admissible degree lists as one over finite degree words. -/
private theorem tsum_list_prod_eq_tsum_fin_prod (w : ℕ → ℝ≥0∞) (r n : ℕ) :
    (∑' x : {x : List ℕ // x.length = n ∧ x.sum + r = n}, (x.val.map w).prod) =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + r = n}, ∏ i, w (x.val i) := by
  have hlist (x : Fin n → ℕ) :
      ((Equiv.vectorEquivFin ℕ n).symm x).val = List.ofFn x := by
    -- This pin has no `vectorEquivFin_symm_apply`; the inverse is definitionally `ofFn`.
    have hvec : (Equiv.vectorEquivFin ℕ n).symm x = List.Vector.ofFn x := rfl
    rw [hvec]
    exact List.Vector.toList_ofFn x
  let toVector := (Equiv.vectorEquivFin ℕ n).symm.subtypeEquiv
    (p := fun x => (∑ i, x i) + r = n) (q := fun x => x.val.sum + r = n)
    (fun x => by rw [hlist, List.sum_ofFn])
  let toList := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : List ℕ => x.length = n) (fun x => x.sum + r = n)
  let degreeWordEquiv := toVector.trans toList
  have degreeWordEquiv_apply (x : {x : Fin n → ℕ // (∑ i, x i) + r = n}) :
      (degreeWordEquiv x).val = List.ofFn x.val := by
    calc
      _ = (toList (toVector x)).val :=
        congrArg Subtype.val (Equiv.trans_apply toVector toList x)
      _ = (toVector x).val.val :=
        Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe
          (fun l : List ℕ => l.length = n) (fun l => l.sum + r = n) (toVector x)
      _ = List.ofFn x.val := by
        have hv : (toVector x).val = (Equiv.vectorEquivFin ℕ n).symm x.val := by
          rw [Equiv.subtypeEquiv_apply]
        rw [hv, hlist]
  symm
  simpa only [degreeWordEquiv_apply, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply] using
    (Equiv.tsum_eq degreeWordEquiv (fun x => (x.val.map w).prod))

/-- A sum of product weights over words read off injectively from the elements satisfying `p`,
grouped by the multiset of letters. -/
private theorem tsum_prod_map_eq_tsum_natCard_mul {β : Type*} (w : ℕ → ℝ≥0∞) (p : β → Prop)
    {g : β → List ℕ} (hg : Function.Injective g) :
    ∑' b : {b // p b}, ((g b.val).map w).prod =
      ∑' M : Multiset ℕ, Nat.card {b // p b ∧ (g b : Multiset ℕ) = M} * (M.map w).prod := by
  rw [← tsum_fiberwise _ fun b : {b // p b} ↦ (g b.val : Multiset ℕ)]
  refine tsum_congr fun M ↦ ?_
  have hword (b : (fun b : {b // p b} ↦ (g b.val : Multiset ℕ)) ⁻¹' {M}) :
      ((g b.val.val).map w).prod = (M.map w).prod := by
    have hb : (g b.val.val : Multiset ℕ) = M := b.property
    simpa using congrArg (fun N : Multiset ℕ ↦ (N.map w).prod) hb
  -- There are finitely many orderings of `M`.
  have hfin : Finite {x : List ℕ // (x : Multiset ℕ) = M} := by
    induction M using Quotient.inductionOn with
    | _ l =>
      exact Finite.of_injective (β := {x // x ∈ l.permutations})
        (fun x ↦ ⟨x.val, List.mem_permutations.2 (Multiset.coe_eq_coe.1 x.property)⟩)
        fun x y hxy ↦ Subtype.ext (congrArg (·.val) hxy)
  have : Finite {b // p b ∧ (g b : Multiset ℕ) = M} :=
    Finite.of_injective (β := {x : List ℕ // (x : Multiset ℕ) = M})
      (fun b ↦ ⟨g b.val, b.property.2⟩) fun b c hbc ↦
        Subtype.ext (hg (congrArg Subtype.val hbc))
  rw [tsum_congr hword, ENNReal.tsum_const, ← ENat.toENNReal_coe, ← ENat.card_eq_coe_natCard]
  congr 2
  exact ENat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun b ↦ (g b : Multiset ℕ) = M)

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
  rw [← PlaneTree.tsum_list_prod_eq_tsum_fin_prod,
    PlaneTree.tsum_prod_map_eq_tsum_natCard_mul w _ degrees_injective,
    show (∑' x : {x : List ℕ // x.length = n ∧ x.sum + r = n}, (x.val.map w).prod) = _ from
      PlaneTree.tsum_prod_map_eq_tsum_natCard_mul w _ Function.injective_id,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun M ↦ ?_
  -- Being an ordering of `M` is invariant under rotation, so the unweighted count applies.
  have hcard := mul_card_planeForest_size_eq_mul_card_length_sum_of_forall_rotate r n
    (fun x ↦ (x : Multiset ℕ) = M)
    fun x i hx ↦ (Multiset.coe_eq_coe.2 (x.rotate_perm i)).trans hx
  simp only [← and_assoc, id_eq] at hcard ⊢
  rw [← mul_assoc, ← mul_assoc]
  exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ≥0∞) * (M.map w).prod) hcard

end TauCeti.PlaneForest

namespace TauCeti.PlaneTree

/-- `(n : ℝ≥0∞) * partitionFunction w n` equals
`∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i)`.
When `n = 0`, the admissible degree-word subtype is empty. The conclusion applies to arbitrary
`ℝ≥0∞` weights, without finiteness or cancellation hypotheses. -/
theorem mul_partitionFunction_eq_tsum_prod (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (n : ℝ≥0∞) * partitionFunction w n =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + 1 = n}, ∏ i, w (x.val i) := by
  have h := PlaneForest.mul_tsum_prod_degrees_eq_mul_tsum_prod w 1 n
  rw [Nat.cast_one, one_mul] at h
  rw [← h, partitionFunction_def]
  congr 1
  -- A tree with `n` vertices is a forest of one tree with `n` vertices.
  have hmem (t : {t : PlaneTree Unit // t.size = n}) :
      [t.val].length = 1 ∧ PlaneForest.size [t.val] = n := by simp [t.property]
  have hbij : Function.Bijective fun t : {t : PlaneTree Unit // t.size = n} ↦
      (⟨[t.val], hmem t⟩ : {f : PlaneForest Unit // f.length = 1 ∧ f.size = n}) := by
    refine ⟨fun t s hts ↦ by simpa [Subtype.ext_iff] using hts, fun ⟨f, hf, hn⟩ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hf
    exact ⟨⟨t, by simpa using hn⟩, rfl⟩
  rw [← (Equiv.ofBijective _ hbij).tsum_eq]
  exact tsum_congr fun t ↦ by
    rw [Equiv.ofBijective_apply, PlaneForest.degrees_singleton, weight_def]

end TauCeti.PlaneTree
