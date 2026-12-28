/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Finite tensor products of flat modules are flat

The tensor product `⨂[R] i, M i` of a finite family of flat `R`-modules is flat. This follows from
the flatness of binary tensor products by splitting off one factor at a time
(`PiTensorProduct.module_induction`). In particular every tensor power `⨂[R]^n M` of a flat module
is flat, which is what keeps the Hochschild chains `M ⊗[k] A^{⊗n}` exact in the coefficients when
the algebra `A` is flat over `k`.

## Main results

* `Module.Flat.piTensorProduct`: a finite tensor product of flat modules is flat.
-/

public section

open scoped TensorProduct

namespace Module.Flat

variable {R : Type*} [CommSemiring R]

/-- An empty tensor product is flat since it is equivalent to the scalar ring. The factors are not
assumed flat, so the instance applies to `⨂[R]^0 M` for every module `M`. -/
instance piTensorProduct_of_isEmpty {ι : Type*} [IsEmpty ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] : Flat R (⨂[R] i, M i) :=
  of_linearEquiv (PiTensorProduct.isEmptyEquiv ι)

/-- The tensor product of a finite family of flat modules is flat. -/
instance piTensorProduct {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, Flat R (M i)] : Flat R (⨂[R] i, M i) :=
  PiTensorProduct.module_induction (motive := fun N _ _ ↦ Flat R N)
    (fun e _ ↦ of_linearEquiv e.symm) inferInstance (fun _ _ ↦ inferInstance) fun _ ↦ inferInstance

end Module.Flat
