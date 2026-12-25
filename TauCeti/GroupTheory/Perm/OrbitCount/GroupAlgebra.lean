/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.GroupTheory.Perm.Option
import TauCeti.GroupTheory.Perm.OrbitCount.Option

/-!
# The cycle-count element of the group algebra of a symmetric group

For a finite type `α` and a scalar `x`, the **cycle-count element** of the group algebra of
`Equiv.Perm α` is

`∑ σ, x ^ c(σ) σ`,

where `c(σ)` is the number of cycles of `σ`, fixed points included (`TauCeti.orbitCount`). For a
natural number `x = n` the coefficient `n ^ c(σ)` is the trace of `σ` acting on the tensor power
`(kⁿ)^{⊗α}` by permuting the factors, so this element is the Gram matrix of the permutation
operators. Its inverse, when it exists, is the Weingarten function of the unitary group.

The element is central. It factors as a product of linear factors in the Jucys–Murphy elements: when
one point `none` is adjoined to `α`, the element of `Option α` is the image of the one of `α`
multiplied by `x + ∑ a, (none a)`. In particular its coefficients sum to
`x (x + 1) ⋯ (x + |α| - 1)`.

## Main definitions

* `TauCeti.orbitCountSum α x`: the element `∑ σ, x ^ c(σ) σ`.

## Main results

* `Equiv.mapDomain_permCongr_orbitCountSum`: the element is invariant under relabelling the points.
* `TauCeti.commute_orbitCountSum`: the element is central.
* `TauCeti.orbitCountSum_option`: the factorization over one adjoined point.
* `TauCeti.sum_pow_orbitCount`: `∑ σ, x ^ c(σ) = x (x + 1) ⋯ (x + |α| - 1)`.

## References

* A. Jucys, *Symmetric polynomials and the center of the symmetric group ring*, Rep. Math. Phys. 5
  (1974), 107–112.
* S. Matsumoto, J. Novak, *Jucys–Murphy elements and unitary matrix integrals*, Int. Math. Res. Not.
  2013, 362–397.
-/

public section

open Equiv Equiv.Perm MonoidAlgebra

namespace TauCeti

variable {R α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

section Semiring

variable [Semiring R]

variable (α) in
/-- The **cycle-count element** `∑ σ, x ^ c(σ) σ` of the group algebra of `Equiv.Perm α`, where
`c(σ)` is the number of cycles of `σ`, fixed points included. -/
noncomputable def orbitCountSum (x : R) : MonoidAlgebra R (Perm α) :=
  ∑ σ : Perm α, single σ (x ^ orbitCount σ)

variable (α) in
/-- The defining formula of the cycle-count element. -/
theorem orbitCountSum_def (x : R) :
    orbitCountSum α x = ∑ σ : Perm α, single σ (x ^ orbitCount σ) := (rfl)

/-- The coefficient of the cycle-count element at `σ` is `x ^ c(σ)`. -/
@[simp]
theorem coeff_orbitCountSum (x : R) (σ : Perm α) :
    (orbitCountSum α x).coeff σ = x ^ orbitCount σ := by
  simp [orbitCountSum_def, Finsupp.single_apply]

/-- Relabelling the points carries the cycle-count element to the cycle-count element. -/
theorem _root_.Equiv.mapDomain_permCongr_orbitCountSum (e : α ≃ β) (x : R) :
    mapDomain e.permCongr (orbitCountSum α x) = orbitCountSum β x := by
  rw [orbitCountSum_def, orbitCountSum_def, ← e.permCongr.sum_comp, MonoidAlgebra.mapDomain,
    coeff_sum, Finsupp.mapDomain_finsetSum, ofCoeff_sum]
  simp [Equiv.orbitCount_permCongr]

/-- **Adjoining a point to the cycle-count element.** A permutation of `Option α` is `τ` extended by
the fixed point `none`, or this extension multiplied by one transposition `(none a)`. The first
adds a cycle and the second does not, so the cycle-count element acquires the factor
`x + ∑ a, (none a)`, a scalar plus a Jucys–Murphy element. -/
theorem orbitCountSum_option (x : R) :
    orbitCountSum (Option α) x =
      (single 1 x + ∑ a : α, single (swap none (some a)) 1) *
        mapDomain optionCongr (orbitCountSum α x) := by
  have h : mapDomain optionCongr (orbitCountSum α x) =
      ∑ τ : Perm α, single (optionCongr τ) (x ^ orbitCount τ) := by
    rw [orbitCountSum_def, MonoidAlgebra.mapDomain, coeff_sum, Finsupp.mapDomain_finsetSum,
      ofCoeff_sum]
    simp
  rw [h, orbitCountSum_def, ← (Perm.decomposeOption (α := α)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option, add_mul, Finset.mul_sum, Finset.sum_mul]
  simp [Perm.decomposeOption_symm_apply, ← Perm.one_def, Finset.mul_sum, single_mul_single,
    pow_succ', Equiv.Perm.orbitCount_optionCongr]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- The cycle-count element is central in the group algebra. -/
theorem commute_orbitCountSum (x : R) (y : MonoidAlgebra R (Perm α)) :
    Commute (orbitCountSum α x) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add y z hy hz => exact hy.add_right hz
  | single g r =>
    ext σ
    rw [coeff_mul_single_apply, coeff_single_mul_apply, coeff_orbitCountSum, coeff_orbitCountSum,
      mul_comm r, orbitCount_mul_comm]

/-- **The generating function of cycle counts**: the sum of `x ^ c(σ)` over the permutations of a
finite type `α` is the rising factorial `x (x + 1) ⋯ (x + |α| - 1)`. -/
theorem sum_pow_orbitCount (α : Type*) [Fintype α] [DecidableEq α] (x : R) :
    ∑ σ : Perm α, x ^ orbitCount σ = ∏ j ∈ Finset.range (Fintype.card α), (x + j) := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ _ : DecidableEq α,
    ∑ σ : Perm α, x ^ orbitCount σ = ∏ j ∈ Finset.range (Fintype.card α), (x + j))
    (fun α β _ e ih _ ↦ ?_) (fun _ ↦ ?_) (fun α _ ih _ ↦ ?_) α inferInstance
  · classical
    let := Fintype.ofEquiv β e.symm
    rw [← Fintype.card_congr e, ← ih inferInstance, ← e.permCongr.sum_comp]
    exact Finset.sum_congr (by congr!) fun σ _ ↦ by rw [Equiv.orbitCount_permCongr]
  · simp
  · classical
    rw [Fintype.card_option, Finset.prod_range_succ, ← ih inferInstance,
      ← (Perm.decomposeOption (α := α)).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
    simp [Perm.decomposeOption_symm_apply, ← Perm.one_def, pow_succ', ← Finset.mul_sum, ← add_mul,
      mul_comm (∑ _ : Perm α, _)]

end CommSemiring

end TauCeti
