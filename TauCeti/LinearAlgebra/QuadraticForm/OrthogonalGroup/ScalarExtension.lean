/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension

/-!
# The orthogonal group of a scalar extension

Let `Q` be a quadratic form on a module `M` over a commutative ring `R`, and `A` a commutative
`R`-algebra. An automorphism of `A ⊗[R] M` preserves the extension `Q_A` as soon as it preserves the
values at the vectors of `M` (`QuadraticForm.mem_orthogonalGroup_scalarExtension_iff`), because a
quadratic form on `A ⊗[R] M` is determined by these values.
-/

public section

open TensorProduct TauCeti

namespace QuadraticForm

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- **Orthogonality for a scalar extension can be tested on the original module.** -/
theorem mem_orthogonalGroup_scalarExtension_iff {Q : QuadraticForm R M}
    {f : (A ⊗[R] M) ≃ₗ[A] (A ⊗[R] M)} :
    f ∈ QuadraticMap.orthogonalGroup (Q.scalarExtension A) ↔
      ∀ m, Q.scalarExtension A (f (1 ⊗ₜ m)) = algebraMap R A (Q m) := by
  have h := eq_scalarExtension_iff (Q := Q) (P := (Q.scalarExtension A).comp f.toLinearMap)
  simp only [QuadraticMap.ext_iff, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  exact QuadraticMap.mem_orthogonalGroup_iff.trans h

end QuadraticForm
