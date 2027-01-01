/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# The character and cocharacter pairing on tangent spaces

A character differential takes the image of a Laurent tangent vector with
coordinate `v` to the integral pairing times `v`. The formula for an arbitrary
function restricting to a character is `BialgHom.algEquivSelf_derivationComp_cocharacter`.
-/

public section

open TauCeti
open scoped LaurentPolynomial

namespace BialgHom

/-- **The differential of a cocharacter is the pairing with characters.** Let `ψ` be a cocharacter
of `D(X)` and `π` the coordinate morphism of a homomorphism `D(X) → G`. If the function `h` on `G`
restricts to the character `x` of `D(X)`, then the derivative of `h` along the tangent vector `b`
of `𝔾ₘ` under `𝔾ₘ → D(X) → G` is `⟨x, ψ⟩ b`. The formula also applies to the monoid algebra of
an arbitrary exponent monoid over a commutative semiring. -/
theorem algEquivSelf_derivationComp_cocharacter {R H X B : Type*} [CommSemiring R]
    [CommSemiring H] [Bialgebra R H] [Monoid X] [Ring B] [Algebra R B]
    (π : H →ₐc[R] MonoidAlgebra R X) (ψ : X →* Multiplicative ℤ) (b : B) {h : H} {x : X}
    (hh : π h = MonoidAlgebra.single x 1) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B
        (derivationComp (B := B) (π.cocharacter ψ)
          (MultiplicativeGroup.tangentLinearEquiv.symm b) h) =
      DiagonalizableGroup.pairing x ψ • b := by
  have hc : π.cocharacter ψ h = LaurentPolynomial.T (DiagonalizableGroup.pairing x ψ) := by
    rw [← cocharacter_id_comp, comp_apply, hh, cocharacter_id_single,
      DiagonalizableGroup.pairing_def, LaurentPolynomial.T]
  rw [algEquivSelf_derivationComp_apply, coe_toAlgHom, hc,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]

end BialgHom

namespace TauCeti.DiagonalizableGroup

open TauCeti.Bialgebra

variable {R B : Type*}

section

variable {X : Type*} [CommMonoid X]

local notation "A" => MonoidAlgebra R X

variable (R B) in
/-- Pairing a character differential with a cocharacter differential gives the integral
pairing times the coordinate of the Laurent tangent vector. -/
@[simp↓]
theorem characterToTangentDual_cocharacter [CommSemiring R] [Ring B] [Algebra R B]
    (m : Additive X) (ψ : X →* Multiplicative ℤ) (v : B) :
    characterToTangentDual R B m (derivationComp
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm v)) =
        (ψ m.toMul).toAdd • v := by
  rw [characterToTangentDual_apply,
    BialgHom.algEquivSelf_derivationComp_cocharacter _ _ _ (BialgHom.id_apply R _ _), pairing_def]

variable (R B) in
/-- Pairing a character differential with the image of the Laurent tangent vector
under the Lie algebra homomorphism of a cocharacter gives the integral pairing
times its coordinate. -/
-- Apply before the simplifier expands the character differential.
@[simp↓]
theorem characterToTangentDual_derivationCompLieHom_cocharacter
    [CommRing R] [CommRing B] [Algebra R B]
    (m : Additive X) (ψ : X →* Multiplicative ℤ) (v : B) :
    characterToTangentDual R B m (derivationCompLieHom
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm v)) =
        (ψ m.toMul).toAdd • v := by
  rw [derivationCompLieHom_apply, characterToTangentDual_cocharacter]

end

end TauCeti.DiagonalizableGroup
