/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.List.OfFn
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

The quiver-path comparison lemmas identify these word weights with Mathlib's additive
path weights, in both directions, while preserving the vertex list.

## Main definitions

* `Matrix.pathWeight M w`: the product `∏ k, M (w k) (w (k + 1))` along a word `w`.
* `Matrix.cycleWeight M c`: the sum along a nonempty word read cyclically.
* `Matrix.walkWeight M w`: the sum `∑ k, M (w k) (w (k + 1))` along a word `w`.

## Main results

* `Matrix.sum_pathWeight_cons`: the path weights of words starting at `i` sum to `(M ^ n *ᵥ 1) i`.
* `Matrix.pathWeight_append_init`: the path weight of two words joined at a shared letter is the
  product of their path weights.
* `Matrix.pathWeight_transpose`: the path weight for the transpose is the path weight of the
  reversed word.
* `Matrix.pathWeight_eq_prod_range`: the path weight of a word cut from a sequence `c : ℕ → α`, as
  a product over `Finset.range n`.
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

/-- The path weight of the word `c 0, ..., c n` cut from a sequence `c : ℕ → α` is the product of
the entries `M (c k) (c (k + 1))` over `k < n`. -/
@[to_additive walkWeight_eq_sum_range
/-- The walk weight of the word `c 0, ..., c n` cut from a sequence `c : ℕ → α` is the sum of the
entries `M (c k) (c (k + 1))` over `k < n`. -/]
theorem pathWeight_eq_prod_range (M : Matrix α α R) (n : ℕ) (c : ℕ → α) :
    M.pathWeight (fun k : Fin (n + 1) ↦ c k) = ∏ k ∈ Finset.range n, M (c k) (c (k + 1)) := by
  simp only [pathWeight_def, Fin.val_castSucc, Fin.val_succ]
  exact Fin.prod_univ_eq_prod_range (fun k ↦ M (c k) (c (k + 1))) n

/-- **Concatenation.** If the word `v` starts at the last letter of the word `u`, then the path
weight of `u` followed by `v`, with the shared letter written once, is the product of the path
weights of `u` and `v`. -/
@[to_additive walkWeight_append_init
/-- **Concatenation.** If the word `v` starts at the last letter of the word `u`, then the walk
weight of `u` followed by `v`, with the shared letter written once, is the sum of the walk weights
of `u` and `v`. -/]
theorem pathWeight_append_init (M : Matrix α α R) {n m : ℕ} (u : Fin (n + 1) → α)
    (v : Fin (m + 1) → α) (h : u (Fin.last n) = v 0) :
    M.pathWeight (Fin.append (Fin.init u) v : Fin (n + (m + 1)) → α) =
      M.pathWeight u * M.pathWeight v := by
  induction m with
  | zero => rw [Fin.append_right_eq_snoc, ← h, Fin.snoc_init_self, pathWeight_fin_one, mul_one]
  | succ m ih =>
    cases v using Fin.snocCases with
    | snoc v j =>
      rw [Fin.append_snoc, pathWeight_snoc, pathWeight_snoc,
        ih v (by rw [h, Fin.snoc_apply_zero]), mul_assoc]
      -- The last letter of the joined word is the last letter of `v`.
      exact congrArg (fun i ↦ M.pathWeight u * (M.pathWeight v * M i j))
        (Fin.append_right (Fin.init u) v (Fin.last m))

/-- **Reversal.** The path weight of a word for the transpose is the path weight of the reversed
word. -/
@[to_additive walkWeight_transpose
/-- **Reversal.** The walk weight of a word for the transpose is the walk weight of the reversed
word. -/]
theorem pathWeight_transpose (M : Matrix α α R) {n : ℕ} (w : Fin (n + 1) → α) :
    Mᵀ.pathWeight w = M.pathWeight (w ∘ Fin.rev) := by
  simp only [pathWeight_def, transpose_apply]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ by simp [Fin.rev_castSucc, Fin.rev_succ]

/-- If every transition `i → j` of a word satisfies `M i j * x j = x i`, then the path weight of
the word times the value of `x` at its last letter is the value of `x` at its first letter. -/
@[to_additive walkWeight_add_eq_of_forall_add_eq
/-- If every arc `i → j` of a walk satisfies `M i j + x j = x i`, then the weight of the walk is
the change of `x` between its ends: `M.walkWeight w + x (w (Fin.last n)) = x (w 0)`. -/]
theorem pathWeight_mul_eq_of_forall_mul_eq (M : Matrix α α R) (x : α → R) {n : ℕ}
    (w : Fin (n + 1) → α)
    (h : ∀ k : Fin n, M (w k.castSucc) (w k.succ) * x (w k.succ) = x (w k.castSucc)) :
    M.pathWeight w * x (w (Fin.last n)) = x (w 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases w using Fin.snocCases with
    | snoc w j =>
      have hj : M (w (Fin.last n)) j * x j = x (w (Fin.last n)) := by simpa using h (Fin.last n)
      rw [pathWeight_snoc, Fin.snoc_last, Fin.snoc_apply_zero, mul_assoc, hj,
        ih w fun k ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using h k.castSucc]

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
  rw [walkWeight_snoc]
  simp [cycleWeight_def, walkWeight_def, Fin.sum_univ_castSucc]

/-- A positive-length walk whose endpoints agree has the weight of its cyclic vertex word. -/
theorem cycleWeight_init (A : Matrix α α R) {k : ℕ} (w : Fin (k + 2) → α)
    (h : w (Fin.last (k + 1)) = w 0) :
    A.cycleWeight (Fin.init w) = A.walkWeight w := by
  rw [cycleWeight_eq_walkWeight]
  have hzero : Fin.init w 0 = w (Fin.last (k + 1)) := by
    simpa only [Fin.init_def, Fin.castSucc_zero] using h.symm
  rw [hzero, Fin.snoc_init_self]

/-- Rotating a closed walk, so that it starts at its vertex `s`, keeps its weight. -/
theorem cycleWeight_comp_add_right (A : Matrix α α R) {k : ℕ} (c : Fin (k + 1) → α)
    (s : Fin (k + 1)) : A.cycleWeight (fun t ↦ c (t + s)) = A.cycleWeight c := by
  simp only [cycleWeight_def, add_right_comm _ (1 : Fin (k + 1)) s]
  exact Equiv.sum_comp (Equiv.addRight s) fun t ↦ A (c t) (c (t + 1))

/-- Adding a constant to every arc adds the length times that constant to a closed-walk weight. -/
theorem cycleWeight_map_add (A : Matrix α α R) (a : R) {k : ℕ} (c : Fin (k + 1) → α) :
    (A.map (· + a)).cycleWeight c = A.cycleWeight c + (k + 1) • a := by
  simp [cycleWeight_def, Finset.sum_add_distrib]

end CycleWeight

section Quiver

variable [Quiver α] [AddCommMonoid R]

/-- A quiver path has a vertex word of the same length and matrix weight. The vertex-list
identity also transfers simplicity to injectivity of the word. -/
theorem exists_walkWeight_eq_addWeight (A : Matrix α α R) {i j : α} (p : Quiver.Path i j) :
    ∃ w : Fin (p.length + 1) → α,
      w 0 = i ∧ w (Fin.last p.length) = j ∧ List.ofFn w = p.vertices ∧
        A.walkWeight w = p.addWeight (fun {i j} _ ↦ A i j) := by
  induction p with
  | nil => exact ⟨fun _ ↦ i, rfl, rfl, by simp, by simp⟩
  | @cons j l p e ih =>
    obtain ⟨w, hfirst, hlast, hvertices, hweight⟩ := ih
    simp only [Quiver.Path.length_cons]
    refine ⟨Fin.snoc w l, ?_, by simp, ?_, ?_⟩
    · exact (Fin.snoc_apply_zero (α := fun _ ↦ α) l w).trans hfirst
    · rw [List.ofFn_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hvertices, Quiver.Path.vertices_cons]
    · simp only [walkWeight_snoc, Quiver.Path.addWeight_cons, hweight, hlast]

/-- A word whose consecutive vertices admit arrows can be read as a quiver path with the
same length, vertex list and matrix weight. -/
theorem exists_path_length_eq_addWeight_eq_walkWeight (A : Matrix α α R) {k : ℕ}
    (w : Fin (k + 1) → α)
    (h : ∀ t : Fin k, Nonempty (w t.castSucc ⟶ w t.succ)) :
    ∃ (i j : α) (p : Quiver.Path i j), w 0 = i ∧ w (Fin.last k) = j ∧
      p.length = k ∧ p.vertices = List.ofFn w ∧
        p.addWeight (fun {i j} _ ↦ A i j) = A.walkWeight w := by
  induction k with
  | zero => exact ⟨w 0, w 0, .nil, rfl, rfl, rfl, by simp, by simp⟩
  | succ k ih =>
    cases w using Fin.snocCases with
    | snoc w j =>
      obtain ⟨i, l, p, hfirst, hlast, hp, hv, hw⟩ := ih w (fun t ↦ by
        simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using h t.castSucc)
      obtain ⟨e⟩ := h (Fin.last k)
      have he : l ⟶ j := by
        simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast] using e
      refine ⟨i, j, p.cons he, ?_, by simp, by simp [hp], ?_, ?_⟩
      · exact (Fin.snoc_apply_zero (α := fun _ ↦ α) j w).trans hfirst
      · rw [Quiver.Path.vertices_cons, hv]
        conv_rhs => rw [List.ofFn_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
      · simp only [Quiver.Path.addWeight_cons, hw, walkWeight_snoc, hlast]

end Quiver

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
