/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Algebra.BigOperators.Pi
public import TauCeti.Combinatorics.SimpleGraph.Walk.PathCount
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# The hypercubic lattice `ℤ^d`

The hypercubic lattice is the nearest-neighbour graph `TauCeti.latticeGraph d` on `ℤ^d`, written
`Fin d → ℤ`: two points are adjacent when their `ℓ¹` distance `∑ i, |x i - y i|` is `1`. It is the
graph on which Bernoulli bond percolation is studied.

The adjacency is characterised coordinatewise: the neighbours of `x` are the `2d` points
`x ± eᵢ`, where `eᵢ = Pi.single i 1` is the `i`-th unit vector. The graph is therefore locally
finite and `2d`-regular, and it is connected, since every unit vector is a single step.
Extending points by zero along an injection of coordinates embeds `ℤ^d` into `ℤ^{d'}` as an
induced subgraph, which compares the lattices of different dimensions.

Since every point has `2d` neighbours, at most `2d (2d - 1) ^ (n - 1)` paths (self-avoiding walks)
of length `n ≥ 1` start at a point `x`, and at most `(2d - 1) ^ (n - 1)` of them have a prescribed
second vertex. The subtraction `2d - 1` in these counts is the truncated subtraction of `ℕ`, which
matters only for `d = 0`. In a subgraph of `ℤ^d`, every ball of finite radius is finite.

## Main definitions

* `TauCeti.latticeGraph d` — the nearest-neighbour graph on `ℤ^d`.

## Main results

* `TauCeti.latticeGraph_adj_iff_exists` — `y` is a neighbour of `x` iff `y = x ± eᵢ` for some `i`;
* `TauCeti.mem_edgeSet_latticeGraph_iff` — every edge joins some `x` to `x + eᵢ`;
* `TauCeti.latticeGraph_edge_eq_of_add_eq_add` — an edge is determined by the sum of its
  endpoints;
* `TauCeti.latticeGraph_neighborSet` — the neighbours of `x` are the `2d` points `x ± eᵢ`;
* `TauCeti.latticeGraph_degree` — every point has exactly `2d` neighbours;
* `TauCeti.sum_neighborFinset_latticeGraph` — a sum over the neighbours of `x` as a sum over the
  points `x ± eᵢ`;
* `TauCeti.degree_eq_card_filter_of_le_latticeGraph` — in a subgraph `H` of `ℤ^d`, the degree of
  `x` counts the points `x ± eᵢ` adjacent to `x` in `H`;
* `TauCeti.connected_latticeGraph` — the lattice is connected;
* `SimpleGraph.Walk.latticeGraph_sum_abs_sub_le_length` — a walk is at least as long as the
  `ℓ¹` distance between its endpoints;
* `TauCeti.latticeGraph_zero` — `ℤ^0` is a single point and its lattice has no edge;
* `TauCeti.latticeGraph_comap_extend` — extending by zero along an injection of coordinates embeds
  `ℤ^d` into `ℤ^{d'}` as an induced subgraph;
* `TauCeti.latticeGraph_encard_setOfPred_isPath_length_le` — for `n ≠ 0` at most
  `2d (2d - 1) ^ (n - 1)` paths of length `n` start at `x`;
* `TauCeti.latticeGraph_encard_setOfPred_isPath_length_getVert_one_le` — at most
  `(2d - 1) ^ (n - 1)` of the paths of length `n` from `x` have second vertex `y`;
* `TauCeti.latticeGraph_encard_setOfPred_isCycle_length_snd_le` — at most `(2d - 1) ^ (n - 2)`
  cycles of length `n` start at `x` with second vertex `y`;
* `TauCeti.finite_ball_of_le_latticeGraph` — in a subgraph of `ℤ^d`, every ball of finite radius
  is finite.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Section 3.1,
  and inequality (3.5), p. 41.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {d : ℕ}

/-- The nearest-neighbour graph on `ℤ^d`: two points are adjacent when their `ℓ¹` distance is
`1`, that is, when they differ by `±1` in exactly one coordinate. -/
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) :=
  SimpleGraph.fromRel fun x y => ∑ i, |x i - y i| = 1

/-- Two points of `ℤ^d` are adjacent exactly when their `ℓ¹` distance is `1`. -/
@[simp]
theorem latticeGraph_adj {x y : Fin d → ℤ} :
    (latticeGraph d).Adj x y ↔ ∑ i, |x i - y i| = 1 := by
  rw [latticeGraph, fromRel_adj]
  refine ⟨fun ⟨_, h⟩ => h.elim id fun h => ?_, fun h => ⟨?_, .inl h⟩⟩
  · simpa only [abs_sub_comm] using h
  · rintro rfl
    simp at h

instance (d : ℕ) : DecidableRel (latticeGraph d).Adj := fun _ _ =>
  decidable_of_iff' _ latticeGraph_adj

/-- The neighbours of `x` in `ℤ^d` are the points `x + eᵢ` and `x - eᵢ`. -/
theorem latticeGraph_adj_iff_exists {x y : Fin d → ℤ} :
    (latticeGraph d).Adj x y ↔ ∃ i, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
  have h i : |x i - y i| = |(y - x) i| := by simp [abs_sub_comm]
  simp only [latticeGraph_adj, h, sum_abs_eq_one_iff, sub_eq_iff_eq_add', ← sub_eq_add_neg]

end TauCeti

namespace SimpleGraph.Adj

open TauCeti

variable {d : ℕ}

/-- Adjacent points of `ℤ^d` differ by at most `1` in each coordinate. -/
theorem latticeGraph_abs_sub_le_one {x y : Fin d → ℤ} (h : (latticeGraph d).Adj x y)
    (i : Fin d) : |x i - y i| ≤ 1 :=
  latticeGraph_adj.1 h ▸ single_le_sum (fun j _ => abs_nonneg (x j - y j)) (mem_univ i)

/-- Adjacent points of `ℤ^d` differ in exactly one coordinate: two coordinates in which they
differ are equal. -/
theorem latticeGraph_eq_of_ne_of_ne {x y : Fin d → ℤ} (h : (latticeGraph d).Adj x y)
    {i j : Fin d} (hi : x i ≠ y i) (hj : x j ≠ y j) : i = j := by
  obtain ⟨k, rfl | rfl⟩ := latticeGraph_adj_iff_exists.1 h <;>
  · by_contra hij
    rcases eq_or_ne i k with rfl | hik
    · exact hj (by simp [Ne.symm hij])
    · exact hi (by simp [hik])

/-- Adjacent points of `ℤ^d` that differ in the coordinate `i` agree in every other coordinate. -/
theorem latticeGraph_apply_eq_of_ne_of_ne {x y : Fin d → ℤ} (h : (latticeGraph d).Adj x y)
    {i j : Fin d} (hi : x i ≠ y i) (hji : j ≠ i) : x j = y j := by
  by_contra hj
  exact hji (h.latticeGraph_eq_of_ne_of_ne hj hi)

end SimpleGraph.Adj

namespace SimpleGraph.Walk

open TauCeti

variable {d : ℕ}

/-- A walk in `ℤ^d` is at least as long as the `ℓ¹` distance between its endpoints. -/
theorem latticeGraph_sum_abs_sub_le_length {x y : Fin d → ℤ}
    (p : (latticeGraph d).Walk x y) : ∑ i, |y i - x i| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    calc ∑ i, |z i - x i| ≤ ∑ i, (|z i - y i| + |x i - y i|) :=
          sum_le_sum fun i _ => (abs_sub_le _ _ _).trans_eq (by rw [abs_sub_comm (y i)])
      _ ≤ _ := by
          rw [sum_add_distrib, latticeGraph_adj.1 h, length_cons]
          omega

end SimpleGraph.Walk

namespace TauCeti

variable {d : ℕ}

/-- Every edge of `ℤ^d` joins a point `x` to `x + eᵢ` for some `i`. -/
theorem mem_edgeSet_latticeGraph_iff {e : Sym2 (Fin d → ℤ)} :
    e ∈ (latticeGraph d).edgeSet ↔ ∃ x i, e = s(x, x + Pi.single i 1) := by
  induction e using Sym2.ind with | _ x y => ?_
  rw [mem_edgeSet, latticeGraph_adj_iff_exists]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨x, i, rfl⟩
    · exact ⟨x - Pi.single i 1, i, by rw [sub_add_cancel, Sym2.eq_swap]⟩
  · rintro ⟨z, i, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, .inl rfl⟩
    · exact ⟨i, .inr (add_sub_cancel_right _ _).symm⟩

/-- An edge of `ℤ^d` is determined by the sum of its endpoints, hence by its midpoint. -/
theorem latticeGraph_edge_eq_of_add_eq_add {x y x' y' : Fin d → ℤ} (h : (latticeGraph d).Adj x y)
    (h' : (latticeGraph d).Adj x' y') (hadd : x + y = x' + y') : s(x, y) = s(x', y') := by
  obtain ⟨z, i, he⟩ := mem_edgeSet_latticeGraph_iff.1 ((mem_edgeSet _).2 h)
  obtain ⟨z', j, he'⟩ := mem_edgeSet_latticeGraph_iff.1 ((mem_edgeSet _).2 h')
  have key : z + (z + Pi.single i 1) = z' + (z' + Pi.single j 1) := by
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hadd | simpa only [add_comm] using hadd
  -- The coordinate of the edge direction is the only odd one of the sum.
  obtain rfl : i = j := by
    by_contra hij
    have := congrFun key i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
    omega
  have hz : z = z' := funext fun k ↦ by
    have := congrFun key k
    simp only [Pi.add_apply] at this
    omega
  rw [he, he', hz]

/-- `ℤ^0` is a single point, and its lattice has no edge. -/
@[simp]
theorem latticeGraph_zero : latticeGraph 0 = ⊥ := by
  ext x y
  simp

/-- Extending points by zero along an injection `σ` of the coordinates embeds `ℤ^d` into `ℤ^{d'}`
as an induced subgraph: pulling `latticeGraph d'` back along the embedding gives
`latticeGraph d`. -/
theorem latticeGraph_comap_extend {d' : ℕ} {σ : Fin d → Fin d'} (hσ : Function.Injective σ) :
    (latticeGraph d').comap (fun x : Fin d → ℤ => Function.extend σ x 0) = latticeGraph d := by
  ext x y
  have h (j : Fin d') : |Function.extend σ x 0 j - Function.extend σ y 0 j| =
      Function.extend σ (fun i => |x i - y i|) 0 j := by
    by_cases hj : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [hσ.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hj, Pi.zero_apply, sub_self, abs_zero]
  simp only [comap_adj, latticeGraph_adj, h,
    sum_extend_zero_of_injective _ hσ fun _ => mem_univ _]

/-- The `2d` points `x + eᵢ` and `x - eᵢ`, indexed by `Fin d ⊕ Fin d`, are pairwise distinct. -/
theorem injective_sumElim_add_sub_single (x : Fin d → ℤ) :
    Function.Injective (Sum.elim (fun i => x + Pi.single i 1) fun i => x - Pi.single i 1) := by
  -- Compare coordinate `i`. Two points `x ± eᵢ`, `x ± eⱼ` with the same sign agree there only if
  -- `i = j`, and points of opposite signs never agree there: `x i + 1 ≠ x i - [j = i]`.
  rintro (i | i) (j | j) h <;>
    · have := congrFun h i
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Pi.single_apply] at this
      split_ifs at this <;> first | omega | simp_all

/-- The neighbours of `x` in `ℤ^d` are the `2d` points `x + eᵢ` and `x - eᵢ`. -/
theorem latticeGraph_neighborSet (x : Fin d → ℤ) : (latticeGraph d).neighborSet x =
    Set.range (Sum.elim (fun i => x + Pi.single i 1) fun i => x - Pi.single i 1) := by
  ext y
  rw [mem_neighborSet, latticeGraph_adj_iff_exists]
  simp [exists_or, eq_comm]

instance (x : Fin d → ℤ) : Fintype ((latticeGraph d).neighborSet x) :=
  Fintype.ofFinset (univ.image (Sum.elim (fun i => x + Pi.single i 1) fun i => x - Pi.single i 1))
    fun y => by simp [latticeGraph_neighborSet]

/-- Every point of `ℤ^d` has exactly `2d` neighbours. -/
@[simp]
theorem latticeGraph_degree (x : Fin d → ℤ) : (latticeGraph d).degree x = 2 * d := by
  rw [← card_neighborSet_eq_degree]
  simp only [Fintype.card_ofFinset]
  rw [card_image_of_injective _ (injective_sumElim_add_sub_single x), card_univ,
    Fintype.card_sum, Fintype.card_fin, two_mul]

/-- A sum over the neighbours of `x` in `ℤ^d` is the sum over the points `x + eᵢ` and `x - eᵢ`. -/
theorem sum_neighborFinset_latticeGraph {M : Type*} [AddCommMonoid M] (x : Fin d → ℤ)
    (f : (Fin d → ℤ) → M) : ∑ y ∈ (latticeGraph d).neighborFinset x, f y =
      ∑ i, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := by
  have h : (latticeGraph d).neighborFinset x =
      univ.image (Sum.elim (fun i => x + Pi.single i 1) fun i => x - Pi.single i 1) := by
    ext y
    rw [mem_neighborFinset, ← mem_neighborSet, latticeGraph_neighborSet]
    simp
  rw [h, sum_image (injective_sumElim_add_sub_single x).injOn, Fintype.sum_sum_type,
    sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- In a subgraph `H` of `ℤ^d`, the neighbours of `x` are those of the `2d` points `x ± eᵢ` that
are adjacent to `x` in `H`. -/
theorem neighborFinset_eq_image_filter_of_le_latticeGraph {H : SimpleGraph (Fin d → ℤ)}
    (hle : H ≤ latticeGraph d) (x : Fin d → ℤ) [Fintype (H.neighborSet x)] [DecidableRel H.Adj] :
    H.neighborFinset x = (univ.filter fun j => H.Adj x (Sum.elim (fun i => x + Pi.single i 1)
      (fun i => x - Pi.single i 1) j)).image
      (Sum.elim (fun i => x + Pi.single i 1) fun i => x - Pi.single i 1) := by
  ext y
  simp only [mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ?_, fun ⟨_, hj, hy⟩ => hy ▸ hj⟩
  have hy : y ∈ (latticeGraph d).neighborSet x := hle h
  rw [latticeGraph_neighborSet] at hy
  obtain ⟨j, rfl⟩ := hy
  exact ⟨j, h, rfl⟩

/-- In a subgraph `H` of `ℤ^d`, the degree of `x` is the number of the `2d` points `x ± eᵢ` that
are adjacent to `x` in `H`. -/
theorem degree_eq_card_filter_of_le_latticeGraph {H : SimpleGraph (Fin d → ℤ)}
    (hle : H ≤ latticeGraph d) (x : Fin d → ℤ) [Fintype (H.neighborSet x)] [DecidableRel H.Adj] :
    H.degree x =
      #{j | H.Adj x (Sum.elim (fun i => x + Pi.single i 1) (fun i => x - Pi.single i 1) j)} := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_image_filter_of_le_latticeGraph hle,
    card_image_of_injective _ (injective_sumElim_add_sub_single x)]

private theorem latticeGraph_reachable_add_single (x : Fin d → ℤ) (i : Fin d) (k : ℤ) :
    (latticeGraph d).Reachable x (x + Pi.single i k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    refine ih.trans (Adj.reachable (latticeGraph_adj_iff_exists.2 ⟨i, .inl ?_⟩))
    rw [Pi.single_add, add_assoc]
  | pred k ih =>
    refine ih.trans (Adj.reachable (latticeGraph_adj_iff_exists.2 ⟨i, .inr ?_⟩))
    rw [Pi.single_sub, add_sub_assoc]

/-- The lattice `ℤ^d` is connected. -/
theorem connected_latticeGraph : (latticeGraph d).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun y => ?_⟩
  have key (s : Finset (Fin d)) : (latticeGraph d).Reachable 0 (∑ i ∈ s, Pi.single i (y i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, add_comm]
      exact ih.trans (latticeGraph_reachable_add_single _ a _)
  simpa [Finset.univ_sum_single] using key univ

/-- For `n ≠ 0`, at most `2d (2d - 1) ^ (n - 1)` self-avoiding walks of length `n` in `ℤ^d`
start at `x`. In particular there are finitely many. -/
theorem latticeGraph_encard_setOfPred_isPath_length_le (x : Fin d → ℤ) {n : ℕ} (hn : n ≠ 0) :
    {q : Σ y, (latticeGraph d).Walk x y | q.2.IsPath ∧ q.2.length = n}.encard ≤
      (2 * d * (2 * d - 1) ^ (n - 1) : ℕ) :=
  encard_setOfPred_isPath_length_le (fun _ => by simp) x hn

/-- At most `(2d - 1) ^ (n - 1)` self-avoiding walks of length `n` in `ℤ^d` start at `x` and have
second vertex `y`. -/
theorem latticeGraph_encard_setOfPred_isPath_length_getVert_one_le (x y : Fin d → ℤ) (n : ℕ) :
    {q : Σ z, (latticeGraph d).Walk x z | q.2.IsPath ∧ q.2.length = n ∧ q.2.getVert 1 = y}.encard ≤
      ((2 * d - 1) ^ (n - 1) : ℕ) :=
  encard_setOfPred_isPath_length_getVert_one_le (fun _ => by simp) x y n

/-- At most `(2d - 1) ^ (n - 2)` cycles of length `n` in `ℤ^d` start with the step
from `x` to `y`. -/
theorem latticeGraph_encard_setOfPred_isCycle_length_snd_le (x y : Fin d → ℤ) (n : ℕ) :
    {c : (latticeGraph d).Walk x x | c.IsCycle ∧ c.length = n ∧ c.snd = y}.encard ≤
      ((2 * d - 1) ^ (n - 2) : ℕ) :=
  encard_setOfPred_isCycle_length_snd_le (fun _ => by simp) x y n

/-- In a subgraph of `ℤ^d`, every ball of finite radius is finite. -/
theorem finite_ball_of_le_latticeGraph {G : SimpleGraph (Fin d → ℤ)}
    (hle : G ≤ latticeGraph d) (x : Fin d → ℤ) (n : ℕ) : (G.ball x n).Finite :=
  finite_ball_of_le (fun v => ((latticeGraph d).neighborSet v).toFinite) hle x n

end TauCeti
