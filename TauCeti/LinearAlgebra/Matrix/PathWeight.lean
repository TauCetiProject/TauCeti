/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Path weights of a square matrix

For a square matrix `M` indexed by `α` and a word `w` of length `n + 1` in `α`, the path weight
`M.pathWeight w` is the product `∏ k, M (w k) (w (k + 1))` of the entries of `M` along `w`.
Summing the path weights of the words starting at `i` gives the `i`-th row sum `(M ^ n *ᵥ 1) i`
of `M ^ n`: prepending `i` to a word starting at `j` multiplies its weight by `M i j`, which is the
recursion `M ^ (n + 1) *ᵥ 1 = M *ᵥ (M ^ n *ᵥ 1)`.

The additive version `M.walkWeight w = ∑ k, M (w k) (w (k + 1))` is the weight of the walk `w` in
the weighted digraph with an arc `i → j` of weight `M i j`; over `WithBot R` it is the weight that
max-plus matrix powers maximize.

## Main definitions

* `Matrix.pathWeight M w`: the product `∏ k, M (w k) (w (k + 1))` along a word `w`.
* `Matrix.cycleWeight M c`: the sum along a nonempty word read cyclically.
* `Matrix.walkWeight M w`: the sum `∑ k, M (w k) (w (k + 1))` along a word `w`.

## Main results

* `Matrix.sum_pathWeight_cons`: the path weights of words starting at `i` sum to `(M ^ n *ᵥ 1) i`.
* `Matrix.sum_pathWeight`: all path weights of words of length `n + 1` sum to
  `∑ i, (M ^ n *ᵥ 1) i`.
-/

public section

open scoped Matrix

namespace Matrix

variable {α R : Type*}

section CommMonoid

variable [CommMonoid R]

/-- The product `∏ k, M (w k) (w (k + 1))` of the entries of `M` along a word `w` of length
`n + 1`. -/
@[to_additive walkWeight /-- The sum `∑ k, M (w k) (w (k + 1))` of the entries of `M` along a
word `w` of length `n + 1`: the weight of the walk `w 0 → w 1 → ⋯ → w n` of length `n` when
`M i j` is the weight of the arc `i → j`. -/]
def pathWeight (M : Matrix α α R) {n : ℕ} (w : Fin (n + 1) → α) : R :=
  ∏ k : Fin n, M (w k.castSucc) (w k.succ)

@[to_additive walkWeight_def]
theorem pathWeight_def (M : Matrix α α R) {n : ℕ} (w : Fin (n + 1) → α) :
    M.pathWeight w = ∏ k : Fin n, M (w k.castSucc) (w k.succ) :=
  (rfl)

/-- A word of length `1` has no transitions, so its path weight is the empty product `1`. -/
@[to_additive (attr := simp) walkWeight_fin_one
/-- A word of length `1` has no transitions, so its walk weight is the empty sum `0`. -/]
theorem pathWeight_fin_one (M : Matrix α α R) (w : Fin 1 → α) : M.pathWeight w = 1 := by
  simp [pathWeight_def]

@[to_additive (attr := simp) walkWeight_cons]
theorem pathWeight_cons (M : Matrix α α R) {n : ℕ} (i : α) (w : Fin (n + 1) → α) :
    M.pathWeight (Fin.cons i w : Fin (n + 2) → α) = M i (w 0) * M.pathWeight w := by
  simp only [pathWeight_def, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
    Fin.castSucc_succ, Fin.cons_succ]

/-- Appending `j` to a word multiplies its path weight by the entry from its last letter to `j`. -/
@[to_additive (attr := simp) walkWeight_snoc
/-- Appending `j` to a word adds to its walk weight the entry from its last letter to `j`. -/]
theorem pathWeight_snoc (M : Matrix α α R) {n : ℕ} (w : Fin (n + 1) → α) (j : α) :
    M.pathWeight (Fin.snoc w j : Fin (n + 2) → α) = M.pathWeight w * M (w (Fin.last n)) j := by
  simp only [pathWeight_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.succ_last, Fin.snoc_last]

end CommMonoid

section CycleWeight

variable [AddCommMonoid R]

/-- The weight of a nonempty closed walk, with its vertices read cyclically. -/
def cycleWeight (A : Matrix α α R) {k : ℕ} (c : Fin (k + 1) → α) : R :=
  ∑ t, A (c t) (c (t + 1))

theorem cycleWeight_def (A : Matrix α α R) {k : ℕ} (c : Fin (k + 1) → α) :
    A.cycleWeight c = ∑ t, A (c t) (c (t + 1)) :=
  (rfl)

/-- A closed walk consisting of one vertex has the weight of its loop. -/
@[simp]
theorem cycleWeight_fin_one (A : Matrix α α R) (c : Fin 1 → α) :
    A.cycleWeight c = A (c 0) (c 0) := by
  simp [cycleWeight_def]

/-- Closing a word by appending its first vertex gives its closed-walk weight. -/
theorem cycleWeight_eq_walkWeight (A : Matrix α α R) {k : ℕ} (c : Fin (k + 1) → α) :
    A.cycleWeight c = A.walkWeight (Fin.snoc c (c 0)) := by
  rw [cycleWeight_def, Fin.sum_univ_castSucc, walkWeight_snoc, walkWeight_def]
  simp only [Fin.last_add_one]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  apply Fin.ext
  simp

/-- Adding a constant to every arc adds the length times that constant to a closed-walk weight. -/
theorem cycleWeight_map_add (A : Matrix α α R) (a : R) {k : ℕ} (c : Fin (k + 1) → α) :
    (A.map (· + a)).cycleWeight c = A.cycleWeight c + (k + 1) • a := by
  simp [cycleWeight_def, Finset.sum_add_distrib]

end CycleWeight

variable [Fintype α] [DecidableEq α] [CommSemiring R]

/-- The path weights of the words of length `n + 1` starting at `i` sum to `(M ^ n *ᵥ 1) i`. -/
theorem sum_pathWeight_cons (M : Matrix α α R) (n : ℕ) (i : α) :
    ∑ w : Fin n → α, M.pathWeight (Fin.cons i w : Fin (n + 1) → α) = (M ^ n *ᵥ 1) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct, ← (Fin.consEquiv fun _ ↦ α).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.consEquiv_apply, pathWeight_cons, Fin.cons_zero, ← Finset.mul_sum, ih]

/-- All path weights of words of length `n + 1` sum to `∑ i, (M ^ n *ᵥ 1) i`. -/
theorem sum_pathWeight (M : Matrix α α R) (n : ℕ) :
    ∑ w : Fin (n + 1) → α, M.pathWeight w = ∑ i, (M ^ n *ᵥ 1) i := by
  rw [← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.consEquiv_apply, sum_pathWeight_cons]

end Matrix
