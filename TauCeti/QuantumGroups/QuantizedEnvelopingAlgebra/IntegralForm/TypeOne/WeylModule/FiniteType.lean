/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.FiniteDimensional

/-!
# Weyl modules are finite-dimensional in finite type

Let `Δ(λ)` be the Weyl module over the specialized integral form `U_k` of a quantized enveloping
algebra, over a field `k` and at an arbitrary `q ∈ kˣ`. It is finite-dimensional if the module
`V(λ)` over `ℚ(v)` is, and this holds for every weight `λ` if the Cartan datum is of finite type.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.finite_weylModule`: in finite type, `Δ(λ)` is
  finite-dimensional.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104 (1991),
  1--59: §1.20 and Proposition 1.22.
-/

public section

open LaurentPolynomial _root_.Module

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

variable (k) in
/-- **`Δ(λ)` is finite-dimensional** for a Cartan datum of finite type, over every field and at
every `q ∈ kˣ`. Hence so is its quotient `L(λ)`. -/
theorem finite_weylModule [Fintype ι] (hD : D.IsFiniteType) (lam : X) :
    Module.Finite k (weylModule D k lam) :=
  have := finite_irreducibleIntegrable hD
    (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])) lam
  inferInstance

end QuantizedEnvelopingAlgebra

end TauCeti
