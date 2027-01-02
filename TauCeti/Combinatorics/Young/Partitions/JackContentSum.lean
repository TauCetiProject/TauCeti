/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.Combinatorics.Young.Partitions.Dominance
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# The `α`-content sum of a Young diagram, along the dominance order

Give the cell of a Young diagram in row `i` and column `j`, both numbered from `0`, the
`α`-content `α j - i`, where `α` is an element of a ring. The sum of the `α`-contents of the cells
of the diagram of a partition `λ` is `α n(λ') - n(λ)`, where `n(λ) = ∑ᵢ i λᵢ` is the sum of the row
indices of the cells and `n(λ')` the sum of their column indices
(`YoungDiagram.jackContentSum`). For `α = 1` it is the sum of the contents `j - i`.

These sums are, up to a constant depending only on the size of `λ` and the number of variables, the
eigenvalues of the Laplace–Beltrami operator on Jack polynomials. We compare them along the
dominance order. If `λ` strictly dominates `μ`, then `n(λ) < n(μ)` and `n(μ') < n(λ')`, so the
`α`-content sum of `λ` is that of `μ` plus `a α + b` for positive integers `a` and `b` that do not
depend on `α`. The two sums are therefore distinct unless `a α + b = 0`, and for `α ≥ 0` in a
nontrivial ordered ring the `α`-content sum is strictly increasing in the dominance order.

Partitions that are not comparable can have the same `α`-content sum for every `α`: the partitions
`(4, 1, 1)` and `(3, 3)` both have `6 α - 3`.

## Main definitions

* `YoungDiagram.jackContentSum μ α`: the sum of `α j - i` over the cells `(i, j)` of `μ`.

## Main results

* `YoungDiagram.jackContentSum_eq_sum_fin`: the `α`-content sum in terms of the row lengths,
  `α ∑ᵢ (μᵢ choose 2) - ∑ᵢ i μᵢ`.
* `Nat.Partition.StrictlyDominates.exists_jackContentSum_eq_add`: the difference of the
  `α`-content sums is `a α + b` with positive integers `a` and `b`.
* `Nat.Partition.StrictlyDominates.isUnit_jackContentSum_sub`: this difference is a unit when all
  these `a α + b` are.
* `Nat.Partition.StrictlyDominates.jackContentSum_lt`: the `α`-content sum is strictly increasing
  in the dominance order, for `α ≥ 0`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, §1, (1.5) and (1.6), for `n(λ)`.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115: Theorem 3.1, p. 84, for the eigenvalues `α n(λ') - n(λ) + (N - 1) |λ|`, and
  Lemma 3.2, p. 85, stated there without proof, that for an indeterminate `α` distinct partitions of
  the same size with equal eigenvalues are incomparable in the dominance order.
-/

public section

open Finset

namespace YoungDiagram

section Ring

variable {R : Type*} [Ring R] (μ : YoungDiagram)

/-- The `α`-content sum of a Young diagram: the sum of `α j - i` over its cells `(i, j)`, where the
rows `i` and the columns `j` are numbered from `0`. For the diagram of a partition `λ` it is
`α n(λ') - n(λ)`. -/
def jackContentSum (α : R) : R :=
  ∑ c ∈ μ.cells, (α * c.2 - c.1)

/-- The defining formula of `YoungDiagram.jackContentSum`. -/
theorem jackContentSum_def (α : R) : μ.jackContentSum α = ∑ c ∈ μ.cells, (α * c.2 - c.1) :=
  (rfl)

/-- The `α`-content sum is `α` times the sum of the column indices of the cells minus the sum of
their row indices. -/
theorem jackContentSum_eq_mul_sub (α : R) :
    μ.jackContentSum α =
      α * ((∑ c ∈ μ.cells, c.2 : ℕ) : R) - ((∑ c ∈ μ.cells, c.1 : ℕ) : R) := by
  rw [jackContentSum_def, sum_sub_distrib, ← mul_sum, Nat.cast_sum, Nat.cast_sum]

/-- The empty diagram has `α`-content sum `0`. -/
@[simp]
theorem jackContentSum_bot (α : R) : (⊥ : YoungDiagram).jackContentSum α = 0 := by
  simp [jackContentSum_def]

/-- The `1`-content sum is the sum of the contents `j - i` of the cells. -/
@[simp]
theorem jackContentSum_one :
    μ.jackContentSum (1 : R) = ((∑ c ∈ μ.cells, cellContent c : ℤ) : R) := by
  simp [jackContentSum_def, cellContent_def]

/-- Ring homomorphisms commute with `α`-content sums. The map `φ` can be of any type of bundled ring
homomorphisms, such as an algebra homomorphism or a ring equivalence. -/
@[simp]
theorem map_jackContentSum {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S] (φ : F)
    (α : R) :
    φ (μ.jackContentSum α) = μ.jackContentSum (φ α) := by
  simp [jackContentSum_def]

/-- **The `α`-content sum in terms of the row lengths.** For a diagram with at most `N` rows, of
lengths `μᵢ`, it is `α ∑ᵢ (μᵢ choose 2) - ∑ᵢ i μᵢ`, with `i` running over `0, …, N - 1`. -/
theorem jackContentSum_eq_sum_fin (α : R) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    μ.jackContentSum α = α * ∑ i : Fin N, ((μ.rowLen i).choose 2 : R) -
      ∑ i : Fin N, ((i : ℕ) * μ.rowLen i : R) := by
  rw [jackContentSum_eq_mul_sub, μ.sum_cells_fst_eq_sum_range hN,
    μ.sum_cells_snd_eq_sum_range hN, Nat.cast_sum, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range fun i ↦ ((μ.rowLen i).choose 2 : R),
    Fin.sum_univ_eq_sum_range fun i ↦ (i * μ.rowLen i : R)]
  simp only [Nat.cast_mul]

/-- The `α`-content sum of the transposed diagram: exchanging rows and columns replaces the
`α`-content `α j - i` of a cell by `α i - j`. -/
theorem jackContentSum_transpose (α : R) :
    μ.transpose.jackContentSum α = ∑ c ∈ μ.cells, (α * c.1 - c.2) := by
  simp [jackContentSum_def]

end Ring

end YoungDiagram

namespace Nat.Partition

open YoungDiagram

variable {n : ℕ} {lam μ : n.Partition}

section Ring

variable (R : Type*) [Ring R]

/-- **The difference of the `α`-content sums of partitions comparable in the dominance order.** If
`λ` strictly dominates `μ`, then the `α`-content sum of `λ` is that of `μ` plus `a α + b`, with
positive integers `a` and `b` that do not depend on `α`. In particular the two sums are distinct
whenever `a α + b ≠ 0` for all positive integers `a` and `b`. -/
theorem StrictlyDominates.exists_jackContentSum_eq_add (h : lam.StrictlyDominates μ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∀ α : R,
      (ofPartition lam).jackContentSum α = (ofPartition μ).jackContentSum α + (a * α + b) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h.sum_cells_snd_lt
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt h.sum_cells_fst_lt
  refine ⟨a + 1, b + 1, a.succ_pos, b.succ_pos, fun α ↦ ?_⟩
  rw [jackContentSum_eq_mul_sub, jackContentSum_eq_mul_sub, ha, hb, (Nat.cast_commute _ α).eq]
  push_cast
  noncomm_ring

end Ring

/-- **Separation of the `α`-content sums by units**: if `λ` strictly dominates `μ` and `a α + b` is
a unit for all positive integers `a` and `b`, then the `α`-content sums of `λ` and `μ` differ by a
unit. -/
theorem StrictlyDominates.isUnit_jackContentSum_sub {R : Type*} [Ring R]
    (h : lam.StrictlyDominates μ) {α : R}
    (hα : ∀ a b : ℕ, 0 < a → 0 < b → IsUnit (a * α + b : R)) :
    IsUnit ((ofPartition lam).jackContentSum α - (ofPartition μ).jackContentSum α) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_jackContentSum_eq_add R
  rw [hab, add_sub_cancel_left]
  exact hα a b ha hb

/-- **The `α`-content sum is strictly increasing in the dominance order**, for `α ≥ 0` in a
nontrivial ordered ring. -/
theorem StrictlyDominates.jackContentSum_lt {R : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [Nontrivial R] (h : lam.StrictlyDominates μ) {α : R} (hα : 0 ≤ α) :
    (ofPartition μ).jackContentSum α < (ofPartition lam).jackContentSum α := by
  obtain ⟨a, b, -, hb, hab⟩ := h.exists_jackContentSum_eq_add R
  rw [hab]
  exact lt_add_of_pos_right _ (by positivity)

end Nat.Partition
