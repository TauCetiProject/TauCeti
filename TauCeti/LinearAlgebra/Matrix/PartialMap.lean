/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Products with the matrix of a partial map on indices

A partial map on basis indices, given by a map `σ : n → m` defined on the indices satisfying a
predicate `p`, has the `0`/`1` matrix `X` with `X a b = if p b ∧ a = σ b then 1 else 0`: column
`b` is the standard basis vector at `σ b` when `p b` holds, and zero otherwise. Raising and
lowering matrices of a weight basis have this shape, with `σ` a reflection of the indices.

The lemmas here evaluate the matrix products with such an `X` entrywise, and more generally with
a weighted matrix `X a b = if p b ∧ a = σ b then ε b else 0`, whose column `b` is `ε b` times the
standard basis vector at `σ b` when `p b` holds, and zero otherwise; the raising and lowering
matrices of a sum of a module and its dual have this shape with signs `ε`. Multiplying by `X` on
the right at column `b` selects column `σ b` scaled on the right by `ε b` when `p b` holds and
returns zero otherwise; multiplying on the left at a row `a` for which any active index `k` (one
satisfying `p k`) has `σ k = a` iff `k = c` (for instance `c = σ a` when `σ` is an involution, or
`c = e.symm a` for an equivalence `e`) selects row `c` scaled on the left by `ε c` when `p c` holds
and returns zero otherwise; and the linear combination `∑ d, X d c • v d` of a family `v : m → M`
selects `ε c • v (σ c)` when `p c` holds and returns zero otherwise.

Mathlib's `PEquiv.toMatrix_mul_apply` and `PEquiv.mul_toMatrix_apply` are the corresponding
statements for the matrix of a bundled partial equivalence; the lemmas here take the entries of
`X` as a hypothesis instead, as they arise from explicit raising and lowering matrices.

## Main results

* `Matrix.mul_apply_of_apply_eq_ite_weight_left` and `Matrix.mul_apply_of_apply_eq_ite_left`:
  the entry `(X * N) a b` when `σ k = a ↔ k = c` for every active index `k`.
* `Matrix.mul_apply_of_apply_eq_ite_weight_right` and `Matrix.mul_apply_of_apply_eq_ite_right`:
  the entry `(N * X) a b`.
* `Matrix.sum_smul_of_apply_eq_ite_weight` and `Matrix.sum_smul_of_apply_eq_ite`:
  the linear combination `∑ d, X d c • v d`.
-/

public section

namespace Matrix

variable {l m n o α M : Type*} {p : n → Prop} [DecidablePred p]

/-- Let `a` be a row and `c` an index such that every index `k` satisfying `p k` has
`σ k = a ↔ k = c`. Then row `a` of the product with a weighted matrix of the partial map `σ` on the
left is row `c`, scaled on the left by the weight of column `c`, when `p c` holds, and zero
otherwise. -/
theorem mul_apply_of_apply_eq_ite_weight_left [NonUnitalNonAssocSemiring α]
    [Fintype n] [DecidableEq m] {X : Matrix m n α} {σ : n → m} {ε : n → α}
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then ε b else 0)
    {a : m} {c : n} (hc : ∀ k, p k → (σ k = a ↔ k = c)) (N : Matrix n o α) (b : o) :
    (X * N) a b = if p c then ε c * N c b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · by_cases hp : p c
    · simp [hX, hp, ((hc c hp).mpr rfl).symm]
    · simp [hX, hp]
  · intro k _ hk
    have : ¬ (p k ∧ a = σ k) := fun h => hk ((hc k h.1).mp h.2.symm)
    simp [hX, this]
  · simp

/-- Let `a` be a row and `c` an index such that every index `k` satisfying `p k` has
`σ k = a ↔ k = c`. Then row `a` of the product with the matrix of the partial map `σ` on the left is
row `c` when `p c` holds, and zero otherwise. -/
theorem mul_apply_of_apply_eq_ite_left [NonAssocSemiring α] [Fintype n] [DecidableEq m]
    {X : Matrix m n α} {σ : n → m} (hX : ∀ a b, X a b = if p b ∧ a = σ b then 1 else 0)
    {a : m} {c : n} (hc : ∀ k, p k → (σ k = a ↔ k = c)) (N : Matrix n o α) (b : o) :
    (X * N) a b = if p c then N c b else 0 := by
  simpa using mul_apply_of_apply_eq_ite_weight_left (ε := fun _ => 1) hX hc N b

/-- Multiplying on the right by a weighted matrix of a partial map `σ` on indices picks out column
`σ b`, scaled on the right by the weight of column `b`, when `p b` holds, and returns zero
otherwise. -/
theorem mul_apply_of_apply_eq_ite_weight_right [NonUnitalNonAssocSemiring α]
    [Fintype m] [DecidableEq m] {X : Matrix m n α} {σ : n → m} {ε : n → α}
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then ε b else 0) (N : Matrix l m α) (a : l) (b : n) :
    (N * X) a b = if p b then N a (σ b) * ε b else 0 := by
  simp [Matrix.mul_apply, hX, ite_and, mul_ite]

/-- Multiplying on the right by the matrix of a partial map `σ` on indices picks out column `σ b`
when `p b` holds, and returns zero otherwise. -/
theorem mul_apply_of_apply_eq_ite_right [NonAssocSemiring α] [Fintype m] [DecidableEq m]
    {X : Matrix m n α} {σ : n → m} (hX : ∀ a b, X a b = if p b ∧ a = σ b then 1 else 0)
    (N : Matrix l m α) (a : l) (b : n) :
    (N * X) a b = if p b then N a (σ b) else 0 := by
  simpa using mul_apply_of_apply_eq_ite_weight_right (ε := fun _ => 1) hX N a b

/-- Combining a family of elements with the coefficients of column `c` of a weighted matrix of a
partial map `σ` on indices picks out the member at `σ c`, scaled by the weight of column `c`, when
`p c` holds, and returns zero otherwise. -/
theorem sum_smul_of_apply_eq_ite_weight [Zero α] [AddCommMonoid M] [SMulWithZero α M]
    [Fintype m] [DecidableEq m] {X : Matrix m n α} {σ : n → m} {ε : n → α}
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then ε b else 0) (v : m → M) (c : n) :
    ∑ d, X d c • v d = if p c then ε c • v (σ c) else 0 := by
  simp [hX, ite_and, ite_smul]

/-- Combining a family of elements with the coefficients of column `c` of the matrix of a partial
map `σ` on indices picks out the member at `σ c` when `p c` holds, and returns zero otherwise. -/
theorem sum_smul_of_apply_eq_ite [MonoidWithZero α] [AddCommMonoid M] [MulActionWithZero α M]
    [Fintype m] [DecidableEq m] {X : Matrix m n α} {σ : n → m}
    (hX : ∀ a b, X a b = if p b ∧ a = σ b then 1 else 0) (v : m → M) (c : n) :
    ∑ d, X d c • v d = if p c then v (σ c) else 0 := by
  simpa using sum_smul_of_apply_eq_ite_weight (ε := fun _ => 1) hX v c

end Matrix
