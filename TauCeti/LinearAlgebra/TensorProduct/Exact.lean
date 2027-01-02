/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Exactness after extension of scalars in a tower

Let `A` be an `R`-algebra and `B` an `A`-module. Tensoring with `B` over `R` is extension of scalars
to `A` followed by tensoring with `B` over `A`. This file deduces that the two give the same test
for exactness of a sequence of `R`-modules. No flatness is assumed. The comparison for injectivity
is `LinearMap.injective_lTensor_baseChange_iff`.

## Main results

* `LinearMap.exact_lTensor_baseChange_iff`: a sequence of `R`-modules is exact after tensoring with
  `B` over `R` if and only if its extension of scalars to `A` is exact after tensoring with `B`.
-/

public section

open TensorProduct

/-- For an `A`-module `B` with compatible `R`-action, a sequence of `R`-modules becomes exact after
tensoring with `B` over `R` if and only if extending scalars to `A` and then tensoring with `B` over
`A` makes it exact. -/
theorem LinearMap.exact_lTensor_baseChange_iff {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (A B : Type*) [CommSemiring A] [Algebra R A]
    [AddCommMonoid B] [Module A B] [Module R B] [IsScalarTower R A B] :
    Function.Exact ((f.baseChange A).lTensor B) ((g.baseChange A).lTensor B) ↔
      Function.Exact (f.lTensor B) (g.lTensor B) := by
  simp_rw [← AlgebraTensorModule.lTensor_eq_baseChange, ← AlgebraTensorModule.coe_lTensor (A := A)]
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := AlgebraTensorModule.cancelBaseChange R A A B M)
    (e₂ := AlgebraTensorModule.cancelBaseChange R A A B N)
    (e₃ := AlgebraTensorModule.cancelBaseChange R A A B P)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R A A f)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R A A g)).symm
