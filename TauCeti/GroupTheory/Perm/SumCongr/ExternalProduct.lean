/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum

/-!
# The external product of functions on permutation groups

For functions `f` on the permutations of `α` and `g` on the permutations of `β`, the external
product `f × g` is the function on the permutations of `α ⊕ β` with value `f(σ) g(τ)` at the block
permutation `Equiv.Perm.sumCongr σ τ` and vanishing off the block permutations. It is the function
on `Perm (α ⊕ β)` supported on the block subgroup `Perm α × Perm β` that underlies induction
products.

## Main definitions

* `Equiv.Perm.externalProduct`: the external product `f × g`.

## Main results

* `Equiv.Perm.externalProduct_sumCongr`: `(f × g)(σ ⊕ τ) = f(σ) g(τ)`.
* `Equiv.Perm.externalProduct_apply_eq_zero`: `f × g` vanishes off the block permutations.
* `Equiv.Perm.externalProduct_add_left`, `Equiv.Perm.externalProduct_smul_left` and their
  counterparts: `f × g` is additive and compatible with scalar multiplication in each argument.
-/

public section

namespace Equiv.Perm

variable {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [NonUnitalNonAssocSemiring R]

/-- The **external product** `f × g` of functions on the permutations of `α` and of `β`: the
function on the permutations of `α ⊕ β` with value `f(σ) g(τ)` at the block permutation `σ ⊕ τ`,
vanishing off the block permutations. -/
noncomputable def externalProduct (f : Perm α → R) (g : Perm β → R) : Perm (α ⊕ β) → R :=
  ∑ a, ∑ b, (Pi.single (Perm.sumCongr a b) (f a * g b) : Perm (α ⊕ β) → R)

/-- The external product is the sum of the functions supported at the block permutations
`σ ⊕ τ` with values `f(σ) g(τ)`. -/
theorem externalProduct_def (f : Perm α → R) (g : Perm β → R) :
    externalProduct f g =
      ∑ a, ∑ b, (Pi.single (Perm.sumCongr a b) (f a * g b) : Perm (α ⊕ β) → R) :=
  (rfl)

/-- The value of the external product at a block permutation: `(f × g)(σ ⊕ τ) = f(σ) g(τ)`. -/
@[simp]
theorem externalProduct_sumCongr (f : Perm α → R) (g : Perm β → R) (σ : Perm α) (τ : Perm β) :
    externalProduct f g (Perm.sumCongr σ τ) = f σ * g τ := by
  have h (a : Perm α) (b : Perm β) :
      Perm.sumCongr σ τ = Perm.sumCongr a b ↔ σ = a ∧ τ = b :=
    ((sumCongrHom_injective (α := α) (β := β)).eq_iff (a := (σ, τ)) (b := (a, b))).trans
      Prod.ext_iff
  simp [externalProduct_def, Finset.sum_apply, Pi.single_apply, h, ite_and]

/-- The external product vanishes off the block permutations. -/
theorem externalProduct_apply_eq_zero (f : Perm α → R) (g : Perm β → R) {x : Perm (α ⊕ β)}
    (hx : ∀ σ τ, Perm.sumCongr σ τ ≠ x) : externalProduct f g x = 0 := by
  simp [externalProduct_def, Finset.sum_apply, (hx _ _).symm]

/-- The external product with the zero function on the left is zero. -/
@[simp]
theorem externalProduct_zero_left (g : Perm β → R) :
    externalProduct (0 : Perm α → R) g = 0 := by
  simp [externalProduct_def]

/-- The external product with the zero function on the right is zero. -/
@[simp]
theorem externalProduct_zero_right (f : Perm α → R) :
    externalProduct f (0 : Perm β → R) = 0 := by
  simp [externalProduct_def]

/-- The external product is additive in its left argument. -/
@[simp]
theorem externalProduct_add_left (f₁ f₂ : Perm α → R) (g : Perm β → R) :
    externalProduct (f₁ + f₂) g = externalProduct f₁ g + externalProduct f₂ g := by
  simp [externalProduct_def, add_mul, Pi.single_add, Finset.sum_add_distrib]

/-- The external product is additive in its right argument. -/
@[simp]
theorem externalProduct_add_right (f : Perm α → R) (g₁ g₂ : Perm β → R) :
    externalProduct f (g₁ + g₂) = externalProduct f g₁ + externalProduct f g₂ := by
  simp [externalProduct_def, mul_add, Pi.single_add, Finset.sum_add_distrib]

variable {S : Type*} [Monoid S] [DistribMulAction S R]

/-- The external product commutes with scalar multiplication in its left argument. -/
@[simp]
theorem externalProduct_smul_left [IsScalarTower S R R] (c : S) (f : Perm α → R)
    (g : Perm β → R) : externalProduct (c • f) g = c • externalProduct f g := by
  simp [externalProduct_def, Finset.smul_sum, smul_mul_assoc, Pi.single_smul']

/-- The external product commutes with scalar multiplication in its right argument. -/
@[simp]
theorem externalProduct_smul_right [SMulCommClass S R R] (c : S) (f : Perm α → R)
    (g : Perm β → R) : externalProduct f (c • g) = c • externalProduct f g := by
  simp [externalProduct_def, Finset.smul_sum, mul_smul_comm, Pi.single_smul']

end Equiv.Perm
