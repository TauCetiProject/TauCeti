/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.LeafCount

/-!
# Bushy and tall trees

Two families of rooted trees carry the simplest order conditions of a Runge–Kutta method.

* The *bushy tree* `[•, …, •]` is a root with `q` leaves. It has order `q + 1` and density
  `q + 1`; its order condition is `∑ b_j (∑_l a_jl)^q = 1 / (q + 1)`. Under the row-sum
  condition `c = A 𝟙`, this is the quadrature condition `∑ b_i c_i^q = 1 / (q + 1)`.
* The *tall tree* `[[⋯[•]⋯]]` is a path. The tall tree with `k` edges has order `k + 1` and
  density `(k + 1)!`; its order condition is `bᵀ A^k 𝟙 = 1 / (k + 1)!`.

Both families are indexed by the number of edges, so that every index gives a tree: the single
vertex is `bushy 0 = tall 0`, and `bushy 1 = tall 1` is the tree `[•]` with two vertices.

The tall trees are obtained by repeatedly adding a *unary root*: `unary t = [t]` is the tree with a
new root whose single child is the root of `t`, and `tall k` is `unary` applied `k` times to the
single vertex.

## Main declarations

* `TauCeti.ButcherTree.bushy q`: the root with `q` leaves.
* `TauCeti.ButcherTree.tall k`: the path with `k` edges.
* `TauCeti.ButcherTree.unary t`: the tree `[t]` with a new root above `t`.

## Main results

* `TauCeti.ButcherTree.order_bushy`, `TauCeti.ButcherTree.density_bushy`: `|bushy q| = q + 1` and
  `γ(bushy q) = q + 1`.
* `TauCeti.ButcherTree.leafCount_bushy`: `bushy q` has `q` leaves for `q ≠ 0`.
* `TauCeti.ButcherTree.order_tall`, `TauCeti.ButcherTree.density_tall`: `|tall k| = k + 1` and
  `γ(tall k) = (k + 1)!`.
* `TauCeti.ButcherTree.leafCount_tall`: `tall k` has one leaf.
* `TauCeti.ButcherTree.tall_injective`, `TauCeti.ButcherTree.tall_inj`: tall trees with different
  numbers of edges are different.
* `TauCeti.ButcherTree.order_eq_two_iff`: the only tree of order two is `tall 1`.
* `TauCeti.ButcherTree.order_unary`, `TauCeti.ButcherTree.leafCount_unary`: a unary root adds a
  vertex and keeps the number of leaves.
* `TauCeti.ButcherTree.density_unary`, `TauCeti.ButcherTree.density_iterate_unary`:
  `γ([t]) = (|t| + 1) γ(t)`, and `k` unary roots multiply the density by `(|t| + k)! / |t|!`.
* `TauCeti.ButcherTree.iterate_unary_node_zero`: adding `k` unary roots over the single vertex gives
  `tall k`.
* `TauCeti.ButcherTree.eq_unary_iff`, `TauCeti.ButcherTree.mem_range_unary_iff`: the unary roots
  are the trees whose root has a single child.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Section II.7, p. 208.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  proof of Theorem 324A, p. 200.
-/

public section

namespace TauCeti

namespace ButcherTree

/-! ### The unary root -/

/-- The rooted tree `[t]` obtained from `t` by adding a new root whose single child is the root of
`t`. -/
noncomputable def unary (t : ButcherTree) : ButcherTree := node {t}

/-- The unary root over `t` is the graft `[t]` of the single tree `t`. -/
theorem unary_def (t : ButcherTree) : unary t = node {t} := (rfl)

/-- The unary root over `t` has the single child `t`. -/
@[simp] theorem children_unary (t : ButcherTree) : (unary t).children = {t} := by
  rw [unary_def, children_node]

/-- Adding a unary root is injective. -/
theorem unary_injective : Function.Injective unary := fun t u h ↦ by
  simpa using congrArg children h

/-- Two unary roots are equal exactly when the trees below them are. -/
@[simp] theorem unary_inj {t u : ButcherTree} : unary t = unary u ↔ t = u :=
  unary_injective.eq_iff

/-- A unary root adds one vertex. -/
@[simp] theorem order_unary (t : ButcherTree) : (unary t).order = t.order + 1 := by
  simp [unary_def, add_comm]

/-- The density of a unary root over `t` is `(|t| + 1) γ(t)`. -/
@[simp] theorem density_unary (t : ButcherTree) :
    (unary t).density = (t.order + 1) * t.density := by
  rw [unary_def, density_node, ← unary_def, order_unary, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- Adding `k` unary roots adds `k` vertices. -/
@[simp] theorem order_iterate_unary (k : ℕ) (t : ButcherTree) :
    (unary^[k] t).order = t.order + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', order_unary, ih, add_assoc]

/-- A unary root does not change the number of leaves. -/
@[simp] theorem leafCount_unary (t : ButcherTree) : (unary t).leafCount = t.leafCount := by
  simp [unary_def]

/-- Adding unary roots does not change the number of leaves. -/
@[simp] theorem leafCount_iterate_unary (k : ℕ) (t : ButcherTree) :
    (unary^[k] t).leafCount = t.leafCount := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', leafCount_unary, ih]

/-- A tree is the unary root over `u` exactly when `u` is its single child. -/
theorem eq_unary_iff {t u : ButcherTree} : t = unary u ↔ t.children = {u} := by
  refine ⟨fun h ↦ by rw [h, children_unary], fun h ↦ ?_⟩
  rw [← node_children t, h, unary_def]

-- High priority, so that this fires before `Set.mem_range` unfolds the membership.
/-- The unary roots are the trees whose root has a single child. -/
@[simp high] theorem mem_range_unary_iff {t : ButcherTree} :
    t ∈ Set.range unary ↔ Multiset.card t.children = 1 := by
  rw [Multiset.card_eq_one]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, eq_unary_iff.1 hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, (eq_unary_iff.2 hu).symm⟩⟩

/-! ### Bushy and tall trees -/

/-- The bushy tree `[•, …, •]`: a root with `q` children, all of them leaves. It has `q + 1`
vertices. -/
noncomputable def bushy (q : ℕ) : ButcherTree := node (Multiset.replicate q (node 0))

/-- Unfolds `TauCeti.ButcherTree.bushy`. -/
theorem bushy_def (q : ℕ) : bushy q = node (Multiset.replicate q (node 0)) := (rfl)

/-- The tall tree `[[⋯[•]⋯]]`: the path with `k` edges, rooted at one end. It has `k + 1`
vertices. -/
noncomputable def tall : ℕ → ButcherTree
  | 0 => node 0
  | k + 1 => node {tall k}

/-- The tall tree without edges is the single vertex. -/
@[simp]
theorem tall_zero : tall 0 = node 0 := by
  rw [tall]

/-- The tall tree with `k + 1` edges is the unary root over `tall k`. -/
theorem tall_succ (k : ℕ) : tall (k + 1) = unary (tall k) := by
  rw [tall, unary_def]

/-- The bushy tree without leaves below the root is the single vertex. -/
@[simp]
theorem bushy_zero : bushy 0 = node 0 := by
  rw [bushy_def, Multiset.replicate_zero]

/-- The bushy tree with one leaf below the root is the tall tree with one edge. -/
theorem bushy_one : bushy 1 = tall 1 := by
  rw [bushy_def, Multiset.replicate_one, tall_succ, tall_zero, unary_def]

/-- The bushy tree with `q` leaves below the root has `q + 1` vertices. -/
@[simp]
theorem order_bushy (q : ℕ) : (bushy q).order = q + 1 := by
  simp [bushy_def, add_comm]

/-- The bushy tree with `q ≠ 0` leaves below the root has `q` leaves. -/
@[simp]
theorem leafCount_bushy {q : ℕ} (hq : q ≠ 0) : (bushy q).leafCount = q := by
  rw [bushy_def, leafCount_node_of_ne_zero fun h ↦ hq (by simpa using congrArg Multiset.card h)]
  simp

/-- The density of the bushy tree with `q` leaves below the root is `q + 1`. -/
@[simp]
theorem density_bushy (q : ℕ) : (bushy q).density = q + 1 := by
  rw [bushy_def, density_node, ← bushy_def, order_bushy]
  simp

/-- The tall tree with `k` edges has `k + 1` vertices. -/
@[simp]
theorem order_tall (k : ℕ) : (tall k).order = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tall_succ, order_unary, ih]

/-- The tall tree with `k` edges has one leaf. -/
@[simp]
theorem leafCount_tall (k : ℕ) : (tall k).leafCount = 1 := by
  induction k with
  | zero => rw [tall_zero, leafCount_node_zero]
  | succ k ih => rw [tall_succ, leafCount_unary, ih]

/-- Tall trees with different numbers of edges are different. -/
theorem tall_injective : Function.Injective tall := fun i j h ↦ by
  simpa using congrArg order h

/-- Two tall trees are equal exactly when they have the same number of edges. -/
@[simp]
theorem tall_inj {i j : ℕ} : tall i = tall j ↔ i = j :=
  tall_injective.eq_iff

/-- The density of the tall tree with `k` edges is `(k + 1)!`. -/
@[simp]
theorem density_tall (k : ℕ) : (tall k).density = (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tall_succ, density_unary, order_tall, ih, ← Nat.factorial_succ]

/-- The only rooted tree of order two is the tall tree `[•]`. -/
theorem order_eq_two_iff {t : ButcherTree} : t.order = 2 ↔ t = tall 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, order_tall]⟩
  rw [← node_children t, order_node] at h
  have hsum : (t.children.map order).sum = 1 := by omega
  -- The orders of the children are at least `1` and add up to `1`: there is one child.
  have hcard : (t.children.map order).card • 1 ≤ (t.children.map order).sum :=
    Multiset.card_nsmul_le_sum fun x hx ↦ by
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hx
      exact one_le_order u
  rw [Multiset.card_map] at hcard
  have hne : t.children ≠ 0 := fun h0 ↦ by simp [h0] at hsum
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.1
    (le_antisymm (by simpa [hsum] using hcard) (Multiset.card_pos.2 hne))
  rw [hu, Multiset.map_singleton, Multiset.sum_singleton, order_eq_one_iff] at hsum
  rw [← node_children t, hu, hsum, tall_succ, tall_zero, unary_def]

/-- Adding `k` unary roots to `t` multiplies the density by the falling factorial
`(|t| + k)! / |t|!`. -/
@[simp]
theorem density_iterate_unary (k : ℕ) (t : ButcherTree) :
    (unary^[k] t).density = (t.order + k).descFactorial k * t.density := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', density_unary, order_iterate_unary, ih, ← add_assoc,
      Nat.succ_descFactorial_succ, mul_assoc]

/-- Adding `k` unary roots over the single vertex gives the tall tree with `k` edges. -/
@[simp]
theorem iterate_unary_node_zero (k : ℕ) : unary^[k] (node 0) = tall k := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, tall_zero]
  | succ k ih => rw [Function.iterate_succ_apply', ih, tall_succ]

end ButcherTree

end TauCeti
