/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Finite tensor products of projective modules are projective

The tensor product `⨂[R] i, M i` of a finite family of projective `R`-modules is projective. This
follows from the projectivity of binary tensor products (`Module.Projective.tensorProduct`) by
splitting off one factor at a time (`PiTensorProduct.module_induction`). In particular every tensor
power `⨂[R]^n M` of a projective module is projective, which is what lets Hochschild cochains, the
linear maps out of `A^{⊗n}`, lift along surjections of coefficients when the algebra `A` is
projective over `k`.

## Main results

* `Module.Projective.piTensorProduct`: a finite tensor product of projective modules is projective.
-/

public section

open scoped TensorProduct

namespace Module.Projective

variable {R : Type*} [CommSemiring R]

/-- The tensor product of a finite family of projective modules is projective. -/
instance piTensorProduct {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, Projective R (M i)] : Projective R (⨂[R] i, M i) :=
  PiTensorProduct.module_induction (motive := fun N _ _ ↦ Projective R N) (fun e _ ↦ of_equiv' e)
    inferInstance (fun _ _ ↦ inferInstance) fun _ ↦ inferInstance

end Module.Projective
