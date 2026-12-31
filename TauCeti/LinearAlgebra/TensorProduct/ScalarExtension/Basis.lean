/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Combinations with coefficients in the scalar extension of a submodule

Let `A` be an algebra over a commutative semiring `R` and let `P` be a submodule of an `R`-module
`M`. For a finite family `p` in `P` the combinations `∑ i, q i ⊗ p i` with coefficients `q i ∈ A`
lie in the scalar extension of `P` (`Submodule.sum_tmul_mem_baseChange`). If `A` is flat over `R`
and `p` is a basis of `P`, then the coefficients are determined by the combination
(`Module.Basis.sum_tmul_coe_injective`). Every element of the scalar extension of `P` is such a
combination by `Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange`.
-/

public section

open scoped TensorProduct

variable {R A M ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M] {P : Submodule R M} [Fintype ι]

/-- The combinations of a family in `P` with coefficients in `A` lie in the scalar extension
of `P`. -/
theorem Submodule.sum_tmul_mem_baseChange {p : ι → M} (hp : ∀ i, p i ∈ P) (q : ι → A) :
    ∑ i, q i ⊗ₜ[R] p i ∈ P.baseChange A :=
  sum_mem fun i _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (hp i)

/-- If `A` is flat over `R`, the coefficients in `A` of a combination of a basis of a submodule are
determined by the combination. -/
theorem Module.Basis.sum_tmul_coe_injective [Module.Flat R A] (p : Module.Basis ι R P) :
    Function.Injective fun q : ι → A ↦ ∑ i, q i ⊗ₜ[R] (p i : M) := fun q _ h ↦
  (Submodule.existsUnique_eq_sum_tmul_of_mem_baseChange p
    (Submodule.sum_tmul_mem_baseChange (fun i ↦ (p i).property) q)).unique rfl h
