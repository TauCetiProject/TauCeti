/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.FiniteType
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.QuasiClassical

/-!
# Weyl modules of the modified datum at a root of unity

Let `k` be a field of characteristic zero over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` satisfies
`ζ^(2L) = 1`, `L ≥ 1`. Let `D*` be the modified datum of a Cartan datum `D` of finite type, on the
lattice `X*` of the weights `λ` with `ℓᵢ ∣ ⟨λ, hᵢ⟩` for all `i`, where `ℓᵢ = L / gcd(L, dᵢ)`. Its
parameters `ζᵢ* = ζ^(dᵢ ℓᵢ²)` are `1` or `-1`. So the Weyl modules of `U_k(D*)`, the target of the
quantum Frobenius map, are simple for dominant weights, although those of `U_k(D)` need not be.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSimpleModule_weylModule_modifiedDatum`: the Weyl modules
  of `U_k(D*)` are simple.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33 for the quasi-classical case and Chapter 35 for the modified datum.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

/-- **The Weyl modules of the modified datum are simple**: let `D` be of finite type, `k` of
characteristic zero and `ζ^(2L) = 1` for the image `ζ` of `v` in `k`, `L ≥ 1`. Then the Weyl module
of `U_k(D*)` of highest weight `λ ∈ X*` is simple if `λ` is dominant. -/
theorem isSimpleModule_weylModule_modifiedDatum {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype ι] [DecidableEq ι] {D : CartanDatum ι X Y} {k : Type*} [Field k] [CharZero k]
    [Algebra ℤ[T;T⁻¹] k] {L : ℕ} (hD : D.IsFiniteType) (hL : 0 < L)
    (hζ : laurentParameter k ^ (2 * L) = 1) {lam : D.modifiedWeightLattice L}
    (hlam : D.IsDominant (lam : X)) :
    IsSimpleModule (IntegralFormBaseChange (D.modifiedDatum L hL) k)
      (weylModule (D.modifiedDatum L hL) k lam) := by
  obtain ⟨σ, hσ⟩ := D.exists_pow_modifiedDatum_symmetrizer_eq hL hζ
  exact isSimpleModule_weylModule_of_sign ((D.isFiniteType_modifiedDatum_iff hL).2 hD) hσ
    ((D.isDominant_modifiedDatum_iff L hL).2 hlam)

end TauCeti.QuantizedEnvelopingAlgebra
