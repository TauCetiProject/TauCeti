/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.CyclicQuotient

/-!
# The commutator submodule of a bimodule

For a bimodule `M` over a semiring `A`, the submodule `[A, M]` is the span of the commutators
`m a - a m`. The quotient `M / [A, M]` is the largest quotient of `M` in which `m a` and `a m` have
the same class; for a bimodule over an algebra it is the zeroth Hochschild homology with
coefficients in `M`. For `M = A` it is the cyclic quotient `A / [A, A]` of
`TauCeti.cyclicQuotient`.

## Main definitions

* `TauCeti.bimoduleCommutator`: the submodule `[A, M]`.

## Main results

* `TauCeti.bimoduleCommutator_le_iff`: `[A, M]` lies in a submodule exactly when all commutators do.
* `TauCeti.bimoduleCommutator_eq_bot`: `[A, M] = 0` for a symmetric bimodule.
* `TauCeti.bimoduleCommutator_self`: for `M = A`, the submodule `[A, M]` is
  `TauCeti.commutatorSubmodule`.

## References

* V. Ginzburg, *Lectures on Noncommutative Geometry*, arXiv:math/0506603, §5.1.
-/

public section

open MulOpposite

namespace TauCeti

variable (k A M : Type*) [Semiring k] [Semiring A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M]

/-- The submodule `[A, M]` of an `A`-bimodule spanned by the commutators `m a - a m`. -/
def bimoduleCommutator : Submodule k M :=
  Submodule.span k {x | ∃ (a : A) (m : M), x = op a • m - a • m}

/-- The submodule `[A, M]` is spanned by the commutators `m a - a m`. -/
theorem bimoduleCommutator_def :
    bimoduleCommutator k A M = Submodule.span k {x | ∃ (a : A) (m : M), x = op a • m - a • m} :=
  (rfl)

variable {A M}

/-- The commutators `m a - a m` belong to `[A, M]`. -/
@[simp]
theorem op_smul_sub_smul_mem_bimoduleCommutator (a : A) (m : M) :
    op a • m - a • m ∈ bimoduleCommutator k A M :=
  Submodule.subset_span ⟨a, m, rfl⟩

/-- In `M / [A, M]`, `[m a] = [a m]`. -/
theorem mk_op_smul_eq_mk_smul (k : Type*) [Ring k] [Module k M] (a : A) (m : M) :
    (Submodule.Quotient.mk (op a • m) : M ⧸ bimoduleCommutator k A M) =
      Submodule.Quotient.mk (a • m) :=
  (Submodule.Quotient.eq _).2 (op_smul_sub_smul_mem_bimoduleCommutator k a m)

/-- `[A, M]` is contained in a submodule as soon as all commutators are. -/
theorem bimoduleCommutator_le_iff {S : Submodule k M} :
    bimoduleCommutator k A M ≤ S ↔ ∀ (a : A) (m : M), op a • m - a • m ∈ S := by
  rw [bimoduleCommutator_def, Submodule.span_le]
  exact ⟨fun h a m ↦ h ⟨a, m, rfl⟩, by rintro h _ ⟨a, m, rfl⟩; exact h a m⟩

/-- For a symmetric bimodule (`IsCentralScalar A M`), such as a commutative algebra,
`[A, M] = 0`. -/
@[simp]
theorem bimoduleCommutator_eq_bot [IsCentralScalar A M] : bimoduleCommutator k A M = ⊥ :=
  le_bot_iff.1 <| (bimoduleCommutator_le_iff k).2 fun a m ↦ by simp [op_smul_eq_smul]

/-- For the regular bimodule, `[A, A]` is the span `TauCeti.commutatorSubmodule` of the additive
commutators, so `A / [A, A]` is the cyclic quotient `TauCeti.cyclicQuotient`. -/
@[simp]
theorem bimoduleCommutator_self (k A : Type*) [Semiring k] [Ring A] [Module k A] :
    bimoduleCommutator k A A = commutatorSubmodule k A :=
  le_antisymm ((bimoduleCommutator_le_iff k).2 fun a m ↦ by simp)
    (commutatorSubmodule_le_iff.2 fun m a ↦ by
      simpa using op_smul_sub_smul_mem_bimoduleCommutator k a m)

end TauCeti
