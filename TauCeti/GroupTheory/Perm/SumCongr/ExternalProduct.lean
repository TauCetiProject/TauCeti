/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.End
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

end Equiv.Perm
