/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Projective

/-!
# The specialized integral form is a Hopf algebra in finite type

Let `A = ℤ[v, v⁻¹]`, let `D` be a Cartan datum of finite type, and let `U_R = R ⊗_A U_A` for a
commutative `A`-algebra `R`. The Hopf algebra structure
`TauCeti.QuantizedEnvelopingAlgebra.instHopfAlgebraBaseChange` on `U_R` has the condition
`IsIntegralFormTensorSeparated D R`. In finite type `U_A` is flat over `A`, so the condition holds
for every `R`.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.isIntegralFormTensorSeparated`: the condition holds for every
  `R`.
-/

public section

open LaurentPolynomial TauCeti.QuantizedEnvelopingAlgebra

namespace TauCeti.CartanDatum.IsFiniteType

/-- For a Cartan datum of finite type, the condition under which `U_R = R ⊗_A U_A` is a Hopf algebra
over `R` holds for every commutative `ℤ[v, v⁻¹]`-algebra `R`. -/
theorem isIntegralFormTensorSeparated {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    [AddCommGroup Y] {D : CartanDatum ι X Y} (hD : D.IsFiniteType) (R : Type*) [CommRing R]
    [Algebra ℤ[T;T⁻¹] R] : IsIntegralFormTensorSeparated D R :=
  have := hD.flat_integralForm (FractionRing ℤ[T;T⁻¹])
  inferInstance

end TauCeti.CartanDatum.IsFiniteType
