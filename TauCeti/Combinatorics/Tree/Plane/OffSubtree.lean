/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Weight

/-!
# The degrees of a plane tree off a fringe subtree

Let `x` be a vertex of a plane tree `t`. Grafting a tree `s` at `x` replaces the fringe subtree at
`x` by `s` and keeps the vertices of `t` that do not extend `x`, with their numbers of children. So
the degrees of the graft are, up to order, a word that depends only on `t` and `x`, followed by the
degrees of `s`. This file studies that word and the resulting factorization of product weights.

## Main definitions

* `TauCeti.PlaneTree.degreesOffSubtree t x`: the numbers of children of the vertices of `t` that do
  not extend `x`, in depth-first order.

## Main statements

* `TauCeti.PlaneTree.degreesOffSubtree_node_succ_cons`: the recursion of `degreesOffSubtree` over
  the children of the root.
* `TauCeti.PlaneTree.degreesOffSubtree_graft`: grafting at `x` does not change this word.
* `TauCeti.PlaneTree.degrees_graft_perm`: the degrees of a graft at a vertex, up to order.
* `TauCeti.PlaneTree.sum_degreesOffSubtree`: when `x` is a vertex, the vertices that do not extend
  `x` have as many children in total as there are such vertices.
* `TauCeti.PlaneTree.lukasiewiczPath_degreesOffSubtree_nonneg`: when `x` is a vertex, the first `j`
  of these vertices already have at least `j` children in total.
* `TauCeti.PlaneTree.size_graft`: the number of vertices of a graft at a vertex.
* `TauCeti.PlaneTree.weight_graft` and `TauCeti.PlaneTree.weight_graft_mul_weight`: the product
  weight of a graft at a vertex.
* `TauCeti.PlaneTree.tsum_indicator_image_graft_weight`: the total weight of the grafts, at a given
  vertex, of the trees with `m` vertices in a set.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their
  local limits*, arXiv:1506.05571v3, §3.1.2, (23), p. 15: the product weight of a graft at a leaf.
* I. Kortchemski, *random-trees-lean* v1.1.3, module `BGW.Spine.GenerationSizeBias`, theorem
  `BGW.Spine.weight_graft_eq`: an earlier Lean formalization of the weight of a graft at a leaf, in
  a different encoding of plane trees. The proofs here are not adapted from it.
-/

public section

open scoped ENNReal

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- The numbers of children of the vertices of `t` that do not extend the address `x`, in
depth-first order. When `x` is not a vertex, these are all the vertices of `t`. -/
def degreesOffSubtree (t : PlaneTree α) (x : List ℕ) : List ℕ :=
  (t.vertices.filter fun u ↦ ¬x <+: u).map t.degreeAt

/-- The defining formula of `TauCeti.PlaneTree.degreesOffSubtree`. -/
theorem degreesOffSubtree_def (t : PlaneTree α) (x : List ℕ) :
    t.degreesOffSubtree x = (t.vertices.filter fun u ↦ ¬x <+: u).map t.degreeAt := (rfl)

/-- The entries of `degreesOffSubtree` are the numbers of children of the vertices that do not
extend `x`. -/
theorem mem_degreesOffSubtree_iff {t : PlaneTree α} {x : List ℕ} {k : ℕ} :
    k ∈ t.degreesOffSubtree x ↔ ∃ u ∈ t.vertices, ¬x <+: u ∧ t.degreeAt u = k := by
  simp [degreesOffSubtree_def, and_assoc]

/-- At the root, `degreesOffSubtree` is empty, since every vertex extends the root. -/
@[simp] theorem degreesOffSubtree_nil (t : PlaneTree α) : t.degreesOffSubtree [] = [] := by
  simp [degreesOffSubtree_def]

/-- At an address that is not a vertex, `degreesOffSubtree` is the whole depth-first degree word,
since no vertex extends this address. -/
theorem degreesOffSubtree_of_notMem {t : PlaneTree α} {x : List ℕ} (hx : x ∉ t.vertices) :
    t.degreesOffSubtree x = t.degrees := by
  rw [degreesOffSubtree_def, degrees_eq_map_degreeAt, List.filter_eq_self.2]
  refine fun u hu ↦ decide_eq_true ?_
  rintro ⟨v, rfl⟩
  exact hx (mem_vertices_of_append_mem hu)

/-- No vertex extends an address starting with `0`. -/
@[simp] theorem degreesOffSubtree_zero_cons (t : PlaneTree α) (u : List ℕ) :
    t.degreesOffSubtree (0 :: u) = t.degrees :=
  degreesOffSubtree_of_notMem (zero_cons_notMem_vertices t u)

/-- If `D` gives the degrees of the trees of a forest numbered from `i`, its values at the vertices
of the forest are the degrees of the forest, in depth-first order. -/
private theorem map_verticesFrom {D : List ℕ → ℕ} {ts : PlaneForest α} {i : ℕ}
    (hD : ∀ k t, ts[k]? = some t → ∀ v, D ((i + k) :: v) = t.degreeAt v) :
    (PlaneForest.verticesFrom ts i).map D = PlaneForest.degrees ts := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih =>
    have ht : (t.vertices.map (i :: ·)).map D = t.degrees := by
      rw [degrees_eq_map_degreeAt, List.map_map]
      exact List.map_congr_left fun v _ ↦ by simpa using hD 0 t (by simp) v
    rw [PlaneForest.verticesFrom_cons, List.map_append, ht, PlaneForest.degrees_cons,
      ih fun k t h v ↦ by simpa [add_assoc, add_comm 1 k] using hD (k + 1) t h v]

/-- If `D` gives the degrees of the trees of a forest numbered from `i`, its values at the vertices
that do not extend `(i + j) :: u` are the degrees of the trees other than the `j`-th one, and the
degrees of the `j`-th one off `u`, in depth-first order. -/
private theorem map_filter_verticesFrom {D : List ℕ → ℕ} {ts : PlaneForest α} {i : ℕ} (j : ℕ)
    (u : List ℕ) (hD : ∀ k t, ts[k]? = some t → ∀ v, D ((i + k) :: v) = t.degreeAt v) :
    ((PlaneForest.verticesFrom ts i).filter fun v ↦ ¬(i + j) :: u <+: v).map D =
      PlaneForest.degrees (ts.take j) ++ ts[j]?.elim [] (·.degreesOffSubtree u) ++
        PlaneForest.degrees (ts.drop (j + 1)) := by
  induction ts generalizing i j with
  | nil => simp
  | cons t ts ih =>
    have hD' (k : ℕ) (s : PlaneTree α) (h : ts[k]? = some s) (v : List ℕ) :
        D ((i + 1 + k) :: v) = s.degreeAt v := by
      simpa [add_assoc, add_comm 1 k] using hD (k + 1) s h v
    rw [PlaneForest.verticesFrom_cons, List.filter_append, List.map_append, List.filter_map,
      List.map_map]
    have hD₀ : D ∘ (i :: ·) = t.degreeAt := funext fun v ↦ by
      simpa using hD 0 t (by simp) v
    rw [hD₀]
    cases j with
    | zero =>
      -- the vertices of the other trees start with a larger number
      have hkeep : (PlaneForest.verticesFrom ts (i + 1)).filter (fun v ↦ ¬(i + 0) :: u <+: v) =
          PlaneForest.verticesFrom ts (i + 1) := by
        refine List.filter_eq_self.2 fun v hv ↦ ?_
        obtain ⟨k, v, hk, rfl⟩ := PlaneForest.exists_eq_cons_of_mem_verticesFrom hv
        simp [show i ≠ k by omega]
      rw [hkeep, map_verticesFrom hD']
      simp [degreesOffSubtree_def, Function.comp_def]
    | succ j =>
      have h := ih j hD'
      rw [add_assoc, add_comm 1 j] at h
      rw [h]
      simp [Function.comp_def, degrees_eq_map_degreeAt]

/-- The vertices of `node a ts` that do not extend `(j + 1) :: u` are the root, the vertices of the
children other than the `j`-th one, counted from `0`, and those of the `j`-th child that do not
extend `u`. When there is no `j`-th child, these are all the vertices. -/
@[simp] theorem degreesOffSubtree_node_succ_cons (a : α) (ts : PlaneForest α) (j : ℕ)
    (u : List ℕ) :
    (node a ts).degreesOffSubtree ((j + 1) :: u) =
      ts.length :: (PlaneForest.degrees (ts.take j) ++ ts[j]?.elim [] (·.degreesOffSubtree u) ++
        PlaneForest.degrees (ts.drop (j + 1))) := by
  rw [← map_filter_verticesFrom (D := (node a ts).degreeAt) (i := 1) j u, degreesOffSubtree_def,
    vertices_node, List.filter_cons_of_pos (by simp), List.map_cons, degreeAt_nil, add_comm]
  · simp
  · intro k t ht v
    simp [add_comm 1 k, ht]

/-- Grafting at `x` does not change the degrees of the vertices that do not extend `x`. When `x` is
not a vertex, the graft is `t` itself. -/
@[simp] theorem degreesOffSubtree_graft (t s : PlaneTree α) (x : List ℕ) :
    (t.graft x s).degreesOffSubtree x = t.degreesOffSubtree x := by
  induction x generalizing t with
  | nil => simp
  | cons j u ih =>
    obtain ⟨a, ts⟩ := t
    cases j with
    | zero => simp
    | succ j =>
      have htake : (ts.modify j (·.graft u s)).take j = ts.take j := by
        rw [List.take_modify, List.modify_eq_self (List.length_take_le j ts)]
      cases h : ts[j]? <;> simp [h, htake, ih, List.drop_modify_of_lt]

/-- A product over the entries of `degreesOffSubtree` is a product over the vertices that do not
extend `x`. -/
theorem prod_map_degreesOffSubtree {M : Type*} [CommMonoid M] (f : ℕ → M) (t : PlaneTree α)
    (x : List ℕ) :
    ((t.degreesOffSubtree x).map f).prod =
      ∏ u ∈ t.vertices.toFinset with ¬x <+: u, f (t.degreeAt u) := by
  rw [degreesOffSubtree_def, List.map_map, ← List.prod_toFinset _ (t.nodup_vertices.filter _),
    List.toFinset_filter]
  simp

/-- The degrees of the graft of `s` at a vertex `x` are, up to order, the degrees of the vertices
that do not extend `x` followed by those of `s`. -/
theorem degrees_graft_perm {t : PlaneTree α} {x : List ℕ} (hx : x ∈ t.vertices)
    (s : PlaneTree α) :
    (t.graft x s).degrees.Perm (t.degreesOffSubtree x ++ s.degrees) := by
  have hoff : (t.vertices.filter fun u ↦ ¬x <+: u).map (t.graft x s).degreeAt =
      t.degreesOffSubtree x := by
    rw [degreesOffSubtree_def]
    refine List.map_congr_left fun u hu ↦ ?_
    rw [degreeAt_graft hx, ite_eq_right (by simpa using (List.mem_filter.1 hu).2)]
  have hon : (s.vertices.map (x ++ ·)).map (t.graft x s).degreeAt = s.degrees := by
    rw [degrees_eq_map_degreeAt, List.map_map]
    refine List.map_congr_left fun v _ ↦ ?_
    simp [degreeAt_graft hx]
  rw [degrees_eq_map_degreeAt, ← hoff, ← hon, ← List.map_append]
  exact (vertices_graft_perm hx s).map _

/-- The number of vertices of the graft of `s` at a vertex `x`. -/
theorem size_graft {t : PlaneTree α} {x : List ℕ} (hx : x ∈ t.vertices) (s : PlaneTree α) :
    (t.graft x s).size = (t.degreesOffSubtree x).length + s.size := by
  rw [← length_degrees, (degrees_graft_perm hx s).length_eq, List.length_append, length_degrees]

/-- If `r` is the fringe subtree of `t` at `x`, the vertices of `t` are those of `r` and those that
do not extend `x`. -/
theorem length_degreesOffSubtree_add_size {t r : PlaneTree α} {x : List ℕ}
    (h : t.fringe? x = some r) : (t.degreesOffSubtree x).length + r.size = t.size := by
  rw [← size_graft (mem_vertices_of_fringe?_eq_some h), graft_eq_self_of_fringe?_eq_some h]

/-- When `x` is a vertex, the vertices that do not extend `x` have as many children in total as
there are such vertices. Indeed, when `x` is not the root, their children are `x` and all of these
vertices except the root; when `x` is the root, there are no such vertices. -/
theorem sum_degreesOffSubtree {t : PlaneTree α} {x : List ℕ} (hx : x ∈ t.vertices) :
    (t.degreesOffSubtree x).sum = (t.degreesOffSubtree x).length := by
  have hsum := (degrees_graft_perm hx t).sum_eq
  have hsize := size_graft hx t
  have hgraft := (t.graft x t).sum_degrees_add_one
  have ht := t.sum_degrees_add_one
  rw [List.sum_append] at hsum
  omega

/-- When `x` is a vertex, the Łukasiewicz path of `degreesOffSubtree` is nonnegative: the first `j`
vertices that do not extend `x` have at least `j` children in total. Indeed, among the root and
their children there is a vertex, `x` or an ancestor of `x`, that is not one of them. -/
theorem lukasiewiczPath_degreesOffSubtree_nonneg {t : PlaneTree α} {x : List ℕ}
    (hx : x ∈ t.vertices) (j : ℕ) : 0 ≤ (t.degreesOffSubtree x).lukasiewiczPath j := by
  induction x generalizing t j with
  | nil => simp
  | cons i u ih =>
    obtain ⟨a, ts⟩ := t
    cases i with
    | zero => exact absurd hx (zero_cons_notMem_vertices _ _)
    | succ i =>
      obtain ⟨s, hs, hu⟩ := succ_cons_mem_vertices_node.1 hx
      rw [Option.mem_def] at hs
      have hi := (List.getElem?_eq_some_iff.1 hs).1
      rw [degreesOffSubtree_node_succ_cons, hs, Option.elim_some]
      cases j with
      | zero => simp
      | succ j =>
        have h := List.add_le_lukasiewiczPath_append
          (List.add_le_lukasiewiczPath_append
            (PlaneForest.isForestCode_degrees (ts.take i)).neg_le_lukasiewiczPath (ih hu))
          (PlaneForest.isForestCode_degrees (ts.drop (i + 1))).neg_le_lukasiewiczPath j
        rw [List.length_take, List.length_drop] at h
        rw [List.lukasiewiczPath_cons_succ]
        omega

/-- The product weight of the graft of `s` at a vertex `x` is the product of the weights of the
vertices that do not extend `x`, times the weight of `s`. -/
theorem weight_graft (w : ℕ → ℝ≥0∞) {t : PlaneTree α} {x : List ℕ} (hx : x ∈ t.vertices)
    (s : PlaneTree α) :
    (t.graft x s).weight w = ((t.degreesOffSubtree x).map w).prod * s.weight w := by
  rw [weight_def, ((degrees_graft_perm hx s).map w).prod_eq, List.map_append, List.prod_append,
    ← weight_def]

/-- Replacing the fringe subtree `r` at `x` by `s` replaces the factor `r.weight w` of the product
weight by `s.weight w` (Abraham–Delmas, (23), when `x` is a leaf). In this form no division
is needed, and weights may be `0` or `∞`. -/
theorem weight_graft_mul_weight (w : ℕ → ℝ≥0∞) {t r : PlaneTree α} {x : List ℕ}
    (h : t.fringe? x = some r) (s : PlaneTree α) :
    (t.graft x s).weight w * r.weight w = t.weight w * s.weight w := by
  have hx := mem_vertices_of_fringe?_eq_some h
  have ht := weight_graft w hx r
  rw [graft_eq_self_of_fringe?_eq_some h] at ht
  rw [ht, weight_graft w hx, mul_right_comm]

/-- Let `x` be a vertex of `t`. The total weight of the trees with `n = ℓ + m` vertices of the form
`t.graft x s` with `s ∈ A` is the weight of the `ℓ` vertices of `t` that do not extend `x`, times
the total weight of the trees with `m` vertices in `A`. -/
theorem tsum_indicator_image_graft_weight (w : ℕ → ℝ≥0∞) {t : PlaneTree Unit} {x : List ℕ}
    (hx : x ∈ t.vertices) (m : ℕ) (A : Set (PlaneTree Unit)) :
    ∑' s : {s : PlaneTree Unit // s.size = (t.degreesOffSubtree x).length + m},
        (t.graft x '' A).indicator (weight w) s.val =
      ((t.degreesOffSubtree x).map w).prod *
        ∑' s : {s : PlaneTree Unit // s.size = m}, A.indicator (weight w) s.val := by
  let g : {s : PlaneTree Unit // s.size = m} →
      {s : PlaneTree Unit // s.size = (t.degreesOffSubtree x).length + m} :=
    fun s ↦ ⟨t.graft x s.val, by rw [size_graft hx, s.property]⟩
  have hg : Function.Injective g := fun s s' h ↦
    Subtype.ext (graft_injective hx (congrArg Subtype.val h))
  rw [← ENNReal.tsum_mul_left, ← hg.tsum_eq]
  · refine tsum_congr fun s ↦ ?_
    by_cases hs : s.val ∈ A
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hs), Set.indicator_of_mem hs,
        weight_graft w hx]
    · rw [Set.indicator_of_notMem (mt (graft_injective hx).mem_set_image.1 hs),
        Set.indicator_of_notMem hs, mul_zero]
  · intro s hs
    obtain ⟨r, -, hr⟩ := Set.mem_of_indicator_ne_zero (Function.mem_support.1 hs)
    refine ⟨⟨r, ?_⟩, Subtype.ext hr⟩
    have := s.property
    rw [← hr, size_graft hx] at this
    omega

end TauCeti.PlaneTree
