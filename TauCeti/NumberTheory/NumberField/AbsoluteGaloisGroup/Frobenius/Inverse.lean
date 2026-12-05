/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.RingTheory.Frobenius

/-!
# Arithmetic Frobenius lifts are not geometric

Let `F` be a field, `O` the integral closure of `𝓞 F` in `F^alg` and `Q` a maximal ideal of `O`.
Two arithmetic Frobenius lifts `σ, τ ∈ G_F` at `Q` differ by an element of the inertia group:
`σ τ⁻¹ ∈ I_Q` is Mathlib's `IsArithFrobAt.mul_inv_mem_inertia`, applied as
`hσ.mul_inv_mem_inertia hτ` since `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` and
`TauCeti.GaloisRep.inertiaGroup` are abbreviations of Mathlib's notions.

The inverse of an arithmetic Frobenius lift is never itself an arithmetic Frobenius lift at `Q`.
This is the ring-level `IsArithFrobAt.not_inv`, applied to `O ⧸ Q`, which is algebraically
closed, hence infinite (`TauCeti.GaloisRep.isAlgClosure_quotient`). So the arithmetic and
geometric Frobenius conventions really differ.

## Main results

* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.not_inv`: `σ⁻¹` is not an arithmetic Frobenius
  at `Q`.
-/

public section

open NumberField

namespace TauCeti.GaloisRep.IsArithFrobAtIntegralPrime

variable {F : Type*} [Field F] {σ : Field.absoluteGaloisGroup F}
  {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- **The inverse of an arithmetic Frobenius is not an arithmetic Frobenius** at a maximal ideal
`Q` of `O`; equivalently, an arithmetic Frobenius lift is never a geometric one. -/
theorem not_inv [Q.IsMaximal] (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ¬IsArithFrobAtIntegralPrime σ⁻¹ Q :=
  letI := Ideal.Quotient.field Q
  haveI := (isAlgClosure_quotient (Q.under (𝓞 F)) Q).isAlgClosed
  IsArithFrobAt.not_inv hσ

end TauCeti.GaloisRep.IsArithFrobAtIntegralPrime
