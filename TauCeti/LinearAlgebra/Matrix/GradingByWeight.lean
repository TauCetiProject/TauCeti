/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Weight matrices

Let `μ : n → X` be a family of weights in an additive monoid. A square matrix `M` has weight `β` for
`μ` if `M a b ≠ 0` implies `μ a = μ b + β`. If the basis vectors `v_b` have weights `μ b`, this says
that `M` raises weights by `β`. The matrices of weight `β` form a submodule, and weights add under
multiplication. For weights in a group, `Matrix.mul_apply_eq_zero_of_sub_ne_add` is the product
rule for two matrices over a nonassociative semiring.

## Main definitions

* `TauCeti.weightMatrix`: the submodule of the matrices of weight `β`.

## Main results

* `TauCeti.weightMatrix.gradedMonoid`: `1` has weight `0`, and weights add under multiplication.
* `TauCeti.eq_zero_of_mem_weightMatrix`: a matrix of weight `β` is zero if no two weights differ by
  `β`.
-/

public section

namespace TauCeti

variable (R : Type*) {n X : Type*} [Semiring R]

/-- The matrices `M` of weight `β` for the family of weights `μ`: those with `μ a = μ b + β`
whenever `M a b ≠ 0`. -/
def weightMatrix [Add X] (μ : n → X) (β : X) : Submodule R (Matrix n n R) where
  carrier := {M | ∀ a b, M a b ≠ 0 → μ a = μ b + β}
  zero_mem' _ _ h := (h rfl).elim
  add_mem' {M N} hM hN a b h := by
    by_cases hMab : M a b = 0
    · exact hN a b fun hNab => h (by rw [Matrix.add_apply, hMab, hNab, add_zero])
    · exact hM a b hMab
  smul_mem' c M hM a b h := hM a b fun hMab => h (by rw [Matrix.smul_apply, hMab, smul_zero])

variable {R}

theorem mem_weightMatrix [Add X] {μ : n → X} {β : X} {M : Matrix n n R} :
    M ∈ weightMatrix R μ β ↔ ∀ a b, M a b ≠ 0 → μ a = μ b + β :=
  Iff.rfl

/-- If no two weights differ by `β`, then every matrix of weight `β` is zero. -/
theorem eq_zero_of_mem_weightMatrix [Add X] {μ : n → X} {β : X} {M : Matrix n n R}
    (hM : M ∈ weightMatrix R μ β) (hβ : ∀ a b, μ a ≠ μ b + β) : M = 0 := by
  ext a b
  by_contra h
  exact hβ a b (hM a b h)

/-- A diagonal matrix has weight `0`. -/
theorem diagonal_mem_weightMatrix_zero [AddZeroClass X] [DecidableEq n] (μ : n → X) (d : n → R) :
    Matrix.diagonal d ∈ weightMatrix R μ 0 := fun a b h => by
  rw [add_zero, Matrix.diagonal_apply_ne' d |>.mt h |> not_not.mp]

/-- The identity matrix has weight `0`, and the weight of a product is the sum of the weights. -/
instance weightMatrix.gradedMonoid [AddCommMonoid X] [Fintype n] [DecidableEq n] (μ : n → X) :
    SetLike.GradedMonoid (weightMatrix R μ) where
  one_mem := Matrix.diagonal_one (n := n) (α := R) ▸ diagonal_mem_weightMatrix_zero μ _
  mul_mem β γ M N hM hN a b h := by
    rw [Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hM a c (left_ne_zero_of_mul hc), hN c b (right_ne_zero_of_mul hc), add_assoc,
      add_comm γ β]

end TauCeti
