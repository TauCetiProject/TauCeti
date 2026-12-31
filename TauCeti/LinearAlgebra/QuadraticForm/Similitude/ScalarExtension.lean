/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
public import TauCeti.LinearAlgebra.QuadraticForm.Similitude
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Similitudes of the scalar extensions of a quadratic form

For a nondegenerate quadratic form `q` on a nonzero module over a commutative ring `R`, a similitude
of the extension `q_A` of `q` to any commutative `R`-algebra `A` is determined by its automorphism
of `A ⊗[R] V`
(`QuadraticForm.IsDiscrNondegenerate.similitudeToLinearEquiv_scalarExtension_injective`).
Nondegeneracy is defined by the normalized discriminant, and `2` need not be invertible.
-/

public section

open TensorProduct

namespace QuadraticForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **The automorphism of a similitude of `q_A` determines its multiplier**, for a nondegenerate
form `q` on a nonzero module and every `R`-algebra `A`, including the zero algebra. -/
theorem IsDiscrNondegenerate.similitudeToLinearEquiv_scalarExtension_injective [Nontrivial V]
    {q : QuadraticForm R V} (hq : IsDiscrNondegenerate q) (A : Type*) [CommRing A] [Algebra R A] :
    Function.Injective (q.scalarExtension A).similitudeToLinearEquiv := by
  have := hq.free
  have := hq.finite
  exact (hq.scalarExtension A).similitudeToLinearEquiv_injective
    ((Module.Free.chooseBasis R V).baseChange A)

end QuadraticForm
