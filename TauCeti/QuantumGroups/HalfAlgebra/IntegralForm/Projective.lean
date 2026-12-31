/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct.Integral

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Projective

/-!
# The integral half is projective in finite type

Let `D` be a Cartan datum of finite type, let `K` be a field that contains `ℤ[v, v⁻¹]`, and let `A`
be Lusztig's integral half inside the half algebra over `K` (`TauCeti.halfDividedForm`). It is
isomorphic to the positive part `U_A⁺` of Lusztig's integral form of the quantized enveloping
algebra, which is projective over `ℤ[v, v⁻¹]`. So `A` and its multidegree components are projective.

Consequently, if `K` is the field of fractions of `ℤ[v, v⁻¹]`, the braided coproduct
`TauCeti.specializedHalfDividedComul` of `R ⊗ A` exists for every commutative `ℤ[v, v⁻¹]`-algebra
`R`: for `R = ℤ[v, v⁻¹]`, and for fields of positive characteristic at every value of `v`.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.projective_halfDividedForm`,
  `TauCeti.CartanDatum.IsFiniteType.projective_halfDividedPiece`: the integral half and its
  multidegree components are projective.
* `TauCeti.CartanDatum.IsFiniteType.isHalfDividedFormTensorSeparated`: the condition under which the
  specialized half has its braided coproduct holds for every `R`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.4 and Chapter 41.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- **The integral half is projective over `ℤ[v, v⁻¹]`** for a Cartan datum of finite type, if
`ℤ[v, v⁻¹]` embeds in `K`. -/
theorem projective_halfDividedForm [FaithfulSMul ℤ[T;T⁻¹] K] (hD : D.IsFiniteType) :
    Module.Projective ℤ[T;T⁻¹] (halfDividedForm D K) :=
  have := hD.projective_integralFormPositive K
  .of_equiv (halfDividedFormEquiv D K).symm.toLinearEquiv

/-- The multidegree components of the integral half are projective over `ℤ[v, v⁻¹]` for a Cartan
datum of finite type, if `ℤ[v, v⁻¹]` embeds in `K`. -/
theorem projective_halfDividedPiece [FaithfulSMul ℤ[T;T⁻¹] K] (hD : D.IsFiniteType) (ν : ι →₀ ℕ) :
    Module.Projective ℤ[T;T⁻¹] (halfDividedPiece D K ν) :=
  have := hD.projective_halfDividedForm K
  Module.Projective.directSum_iff.1 (.of_equiv (decomposeLinearEquiv (halfDividedPiece D K))) ν

/-- **In finite type the braided coproduct of the specialized half exists over every base ring**:
for a Cartan datum of finite type and `K` the field of fractions of `ℤ[v, v⁻¹]`, every commutative
`ℤ[v, v⁻¹]`-algebra `R` satisfies the hypothesis of `TauCeti.specializedHalfDividedComul`. -/
theorem isHalfDividedFormTensorSeparated [IsFractionRing ℤ[T;T⁻¹] K] (hD : D.IsFiniteType)
    (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] : IsHalfDividedFormTensorSeparated D K R :=
  have := hD.projective_halfDividedForm K
  inferInstance

end TauCeti.CartanDatum.IsFiniteType
