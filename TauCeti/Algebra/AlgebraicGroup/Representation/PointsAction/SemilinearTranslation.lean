/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear

/-!
# The semilinear action of a point on functions

Let `G` be an affine group over `R` with coordinate ring `H`, let `σ` be an endomorphism of a
commutative `R`-algebra `A`, and let `b ∈ G(A)`. On functions, that is, on the regular comodule, the
semilinear action of `b` on `A ⊗[R] H` (`TauCeti.Comodule.semilinearEndOfPoint`) is `σ ⊗ id`
followed by right translation by `b`.

This is separate from `TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear` so
that the general theory of the semilinear action does not depend on translations.

## Main results

* `TauCeti.Comodule.semilinearEndOfPoint_regular_apply`: the formula for the action.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A]

/-- **The semilinear action on functions.** On the regular comodule the semilinear action of `b` is
`σ ⊗ id` followed by right translation by the point of `A ⊗[R] H` that `b` defines. -/
theorem semilinearEndOfPoint_regular_apply (σ : A →ₐ[R] A) (b : WithConv (H →ₐ[R] A))
    (x : A ⊗[R] H) :
    semilinearEndOfPoint H σ b x = HopfAlgebra.rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := A) b) (σ.toLinearMap.rTensor H x) := by
  rw [semilinearEndOfPoint_apply, HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv]

end TauCeti.Comodule
