/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.JansonStefansson
public import TauCeti.Combinatorics.Tree.Plane.Weight

/-!
# Two-type weights of plane trees

Colour the vertices of a plane tree white at even depth and black at odd depth, so that the root is
white. For two weight sequences `w₀, w₁ : ℕ → ℝ≥0∞`, the two-type weight of the tree is the product
over its vertices of `w₀ k` for a white vertex with `k` children and `w₁ k` for a black one. When
`w₀` and `w₁` are the masses of two probability laws, this is the probability of the underlying
unlabelled plane tree under the alternating two-type Bienaymé–Galton–Watson law, in which the white
and the black vertices have these offspring laws. The labels of the tree play no role.

The Janson–Stefánsson bijection `TauCeti.PlaneTree.jsWhite` turns the product weights of a tree with
one type of vertices into two-type weights. For geometric white weights the converse also holds:
since the children of the white vertices are the black vertices, a factor `c ^ k` at every white
vertex with `k` children is the same as a factor `c` at every black vertex.

## Main definitions

* `TauCeti.PlaneTree.twoTypeWeight w₀ w₁ t`: the two-type weight of `t`.

## Main results

* `TauCeti.PlaneTree.twoTypeWeight_node`: the recursion at the root, which exchanges the two
  sequences.
* `TauCeti.PlaneTree.twoTypeWeight_self`: for `w₀ = w₁` it is the product weight.
* `TauCeti.PlaneTree.twoTypeWeight_mul_pow`: the factors `c ^ k` of the white vertices move to the
  black vertices.
* `TauCeti.PlaneTree.weight_jsWhite`: the product weight of the Janson–Stefánsson tree.
* `TauCeti.PlaneTree.twoTypeWeight_geometric`: the two-type weight for geometric white weights is a
  product weight of the Janson–Stefánsson tree.

## References

* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, (6).
* S. Janson, S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*, Ann.
  Probab. 43 (2015), 1045–1081, Appendix.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.Multitype.TwoType.Basic` and `BGW.Multitype.TwoType.GeometricReduction`: an earlier
  Lean formalization of alternating two-type weights and of the reduction of geometric weights, in a
  W-type encoding. The proofs here are different: they move the factors `c ^ k` first and then read
  the numbers of children of the Janson–Stefánsson tree.
-/

public section

open scoped ENNReal

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- The two-type weight of a plane tree: the product over its vertices of `w₀ k` for a vertex of
even depth with `k` children, and of `w₁ k` for a vertex of odd depth with `k` children. The labels
do not affect it. -/
noncomputable def twoTypeWeight (w₀ w₁ : ℕ → ℝ≥0∞) (t : PlaneTree α) : ℝ≥0∞ :=
  (t.vertices.map fun u ↦ if Even u.length then w₀ (t.degreeAt u) else w₁ (t.degreeAt u)).prod

/-- The two-type weight as a product over the vertices, in depth-first order. -/
theorem twoTypeWeight_def (w₀ w₁ : ℕ → ℝ≥0∞) (t : PlaneTree α) :
    t.twoTypeWeight w₀ w₁ =
      (t.vertices.map fun u ↦
        if Even u.length then w₀ (t.degreeAt u) else w₁ (t.degreeAt u)).prod := (rfl)

/-- The two-type weight of a tree is the weight of its root times the product of the weights of the
subtrees at the children of the root. In these subtrees the two types are exchanged. -/
@[simp] theorem twoTypeWeight_node (w₀ w₁ : ℕ → ℝ≥0∞) (a : α) (ts : PlaneForest α) :
    (node a ts).twoTypeWeight w₀ w₁ = w₀ ts.length * (ts.map (twoTypeWeight w₁ w₀)).prod := by
  have hswap : twoTypeWeight w₁ w₀ = fun t : PlaneTree α ↦ (t.vertices.map fun u ↦
      if Even (u.length + 1) then w₀ (t.degreeAt u) else w₁ (t.degreeAt u)).prod := by
    simp only [funext_iff, twoTypeWeight_def, Nat.even_add_one, ite_not, implies_true]
  rw [twoTypeWeight_def,
    map_length_degreeAt_vertices_node fun n k ↦ if Even n then w₀ k else w₁ k]
  simp [List.flatMap_def, List.prod_flatten, Function.comp_def, hswap]

/-- A leaf has a white root without children. -/
@[simp] theorem twoTypeWeight_leaf (w₀ w₁ : ℕ → ℝ≥0∞) (a : α) :
    (leaf a).twoTypeWeight w₀ w₁ = w₀ 0 := by
  simp [leaf_def]

/-- When the two types have the same weights, the two-type weight is the product weight. -/
@[simp] theorem twoTypeWeight_self (w : ℕ → ℝ≥0∞) (t : PlaneTree α) :
    t.twoTypeWeight w w = t.weight w := by
  simp [twoTypeWeight_def, weight_def, degrees_eq_map_degreeAt, Function.comp_def]

/-- **Moving a factor along the edges.** A factor `c ^ k` at each white vertex with `k` children is
the same as a factor `c` at each black vertex, since the black vertices are the children of the
white ones. -/
theorem twoTypeWeight_mul_pow (w₀ w₁ : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (t : PlaneTree α) :
    t.twoTypeWeight (fun k ↦ w₀ k * c ^ k) w₁ = t.twoTypeWeight w₀ fun k ↦ c * w₁ k := by
  -- For the exchanged types, the root is black and it is not a child of a white vertex.
  suffices t.twoTypeWeight (fun k ↦ w₀ k * c ^ k) w₁ = t.twoTypeWeight w₀ (fun k ↦ c * w₁ k) ∧
      c * t.twoTypeWeight w₁ (fun k ↦ w₀ k * c ^ k) = t.twoTypeWeight (fun k ↦ c * w₁ k) w₀ from
    this.1
  induction t with
  | step a ts ih =>
    simp only [twoTypeWeight_node]
    constructor
    · rw [← List.map_congr_left fun t ht ↦ (ih t ht).2, List.prod_map_mul]
      simp [mul_assoc]
    · rw [List.map_congr_left fun t ht ↦ (ih t ht).1, mul_assoc]

-- `simp↓`: use the weight of the original tree before `jsWhite_node_cons` expands a node.
/-- The product weight of the Janson–Stefánsson tree is a two-type weight of the original tree. The
white vertices become leaves, and a black vertex with `k` children becomes a vertex with `k + 1`
children. -/
@[simp, simp↓] theorem weight_jsWhite (w : ℕ → ℝ≥0∞) (t : PlaneTree α) :
    t.jsWhite.weight w = t.twoTypeWeight (fun _ ↦ w 0) fun k ↦ w (k + 1) := by
  rw [weight_def, (t.degrees_jsWhite_perm.map w).prod_eq, List.map_map, twoTypeWeight_def]
  simp only [Function.comp_def, apply_ite w]

/-- **The Janson–Stefánsson reduction of two-type weights.** When a white vertex with `k` children
has the geometric weight `w 0 * c ^ k`, and `c` times the weight of a black vertex with `k` children
is `w (k + 1)`, the two-type weight of a tree is the product weight of its Janson–Stefánsson tree
for the weights `w`. -/
theorem twoTypeWeight_geometric {w w₁ : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ k, c * w₁ k = w (k + 1))
    (t : PlaneTree α) : t.twoTypeWeight (fun k ↦ w 0 * c ^ k) w₁ = t.jsWhite.weight w := by
  simp only [twoTypeWeight_mul_pow, h, weight_jsWhite]

end TauCeti.PlaneTree
