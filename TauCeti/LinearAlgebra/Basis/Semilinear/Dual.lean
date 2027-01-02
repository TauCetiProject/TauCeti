/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear maps out of the dual of a module with a finite basis

A `σ`-semilinear map out of a module is determined by its values on a basis
(`Module.Basis.semilinearMapEquivFun`). For the basis dual to a finite basis `b` of `M`, the map
`M^∨ → M'` with the values `v i` is `ℓ ↦ ∑ i, σ (ℓ (b i)) • v i`.

## Main results

* `Module.Basis.dualBasis_semilinearMapEquivFun_symm_apply`: the formula above.
-/

public section

namespace Module.Basis

/-- For a finite basis `b`, the semilinear map on the dual module with value `v i` at the `i`-th
member of the dual basis sends a linear form `ℓ` to `∑ i, σ (ℓ (b i)) • v i`. -/
theorem dualBasis_semilinearMapEquivFun_symm_apply {ι R S M M' : Type*} [CommSemiring R]
    [Semiring S] (K : Type*) [Semiring K] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module S M'] [Module K M'] [SMulCommClass S K M'] [Fintype ι] [DecidableEq ι]
    (b : Basis ι R M) (σ : R →+* S) (v : ι → M') (ℓ : Module.Dual R M) :
    (b.dualBasis.semilinearMapEquivFun K σ).symm v ℓ = ∑ i, σ (ℓ (b i)) • v i := by
  rw [semilinearMapEquivFun_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [dualBasis_repr]

end Module.Basis
