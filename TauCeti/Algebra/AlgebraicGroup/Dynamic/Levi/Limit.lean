/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Linear factorization of the dynamic limit

Let `p` be a linear map on functions with values in a semisimple module. If its kernel lies
in the ideal of the dynamic Levi `Z(λ)`, then the constant coefficient of universal conjugation,
restricted to the dynamic parabolic `P(λ)`, factors linearly through `p`
(`TauCeti.Cocharacter.exists_comp_eq_comp_conjugationCoeff_zero`).
-/

public section

namespace TauCeti.Cocharacter

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **Restricting limits to the dynamic parabolic factors through the dynamic Levi**, in terms of
linear maps. Let `p` be a linear map on functions with values in a semisimple module, for instance
any linear map over a field, whose kernel lies in the ideal of the dynamic Levi `Z(λ)`. Let `f` be a
linear map vanishing on the ideal of the dynamic parabolic `P(λ)`. Then `f ∘ c₀ = δ ∘ p` for a
linear map `δ`, where `c₀` is the constant coefficient of universal conjugation by `λ`. -/
theorem exists_comp_eq_comp_conjugationCoeff_zero {M N : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [AddCommGroup N] [Module R N] {l : H →ₐc[R] LaurentPolynomial R}
    {p : H →ₗ[R] M} {f : H →ₗ[R] N} (hp : ∀ h, p h = 0 → h ∈ leviDefiningHopfIdeal l)
    (hf : ∀ h ∈ parabolicDefiningHopfIdeal l, f h = 0) :
    ∃ δ : M →ₗ[R] N, δ ∘ₗ p = f ∘ₗ conjugationCoeff l 0 :=
  (LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule _ _).mpr
    (ker_le_ker_comp_conjugationCoeff_zero hp hf)

end TauCeti.Cocharacter
