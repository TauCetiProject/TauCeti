/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinate functionals of reindexed bases and of tensor products of bases

## Main results

* `Module.Basis.coord_reindex`: the coordinate functionals of a reindexed basis.
* `Module.Basis.coord_tensorProduct`: the coordinate functionals of the tensor product of two bases
  are the tensor products of the coordinate functionals.
-/

public section

open scoped TensorProduct

namespace Module.Basis

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The coordinate functional of a reindexed basis at `i` is the one of the basis at the preimage of
`i`. -/
theorem coord_reindex (b : Basis ι R M) (e : ι ≃ κ) (i : κ) :
    (b.reindex e).coord i = b.coord (e.symm i) := by
  ext m
  simp

/-- The coordinate functional of a tensor product of bases at `(i, j)` is the tensor product of the
coordinate functionals at `i` and at `j`. -/
theorem coord_tensorProduct (b : Basis ι R M) (c : Basis κ R N) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i, j) =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ[R] c.coord j) := by
  ext m n
  simp [mul_comm]

end Module.Basis
