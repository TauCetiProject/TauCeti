/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# Twisted conjugacy on the points of `𝔾ₘ`

The points of the Laurent polynomial Hopf algebra `R[T;T⁻¹]` in a commutative `R`-algebra `A` are
the units of `A` (`TauCeti.MultiplicativeGroup.pointsMulEquiv`), naturally in `A`. So for an
`R`-algebra endomorphism `σ` of `A`, the `σ`-conjugacy classes of the points of `𝔾ₘ` are the
`σ`-conjugacy classes of `Aˣ`, the quotient of `Aˣ` by the units `x / σ x`; and the groupoids of
twisted conjugation agree too.

## Main definitions

* `TauCeti.MultiplicativeGroup.twistedConjClassesEquiv σ`: the bijection on classes.
* `TauCeti.MultiplicativeGroup.twistedConjGroupoidEquivalence σ`: the equivalence of groupoids.
-/

public section

open CategoryTheory
open scoped LaurentPolynomial

namespace TauCeti.MultiplicativeGroup

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- **Twisted conjugacy classes of `𝔾ₘ`.** The `σ`-conjugacy classes of the `A`-valued points of
`𝔾ₘ` are the `σ`-conjugacy classes of the units of `A`. -/
noncomputable def twistedConjClassesEquiv (σ : A →ₐ[R] A) :
    σ.TwistedConjClasses R[T;T⁻¹] ≃ (Units.map (σ : A →* A)).TwistedConjClasses :=
  MonoidHom.TwistedConjClasses.congr pointsMulEquiv (MonoidHom.ext (pointsMulEquiv_mapValue σ))

/-- The class of a point corresponds to the class of its unit. -/
@[simp]
theorem twistedConjClassesEquiv_mk (σ : A →ₐ[R] A) (b : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    twistedConjClassesEquiv σ (.mk _ b) = .mk _ (pointsMulEquiv b) :=
  MonoidHom.TwistedConjClasses.congr_mk _ (MonoidHom.ext (pointsMulEquiv_mapValue σ)) b

/-- The class of a unit corresponds to the class of its point. -/
@[simp]
theorem twistedConjClassesEquiv_symm_mk (σ : A →ₐ[R] A) (u : Aˣ) :
    (twistedConjClassesEquiv σ).symm (.mk _ u) =
      .mk (AlgHom.mapValue σ) ((pointsMulEquiv (R := R)).symm u) :=
  MonoidHom.TwistedConjClasses.congr_symm_mk _ (MonoidHom.ext (pointsMulEquiv_mapValue σ)) u

/-- The groupoid of `σ`-twisted conjugation on the points of `𝔾ₘ` is equivalent to that on the
units of `A`. -/
noncomputable def twistedConjGroupoidEquivalence (σ : A →ₐ[R] A) :
    σ.TwistedConjGroupoid R[T;T⁻¹] ≌ (Units.map (σ : A →* A)).TwistedConjGroupoid :=
  MonoidHom.TwistedConjGroupoid.congr pointsMulEquiv (MonoidHom.ext (pointsMulEquiv_mapValue σ))

/-- The equivalence of groupoids is the one induced by the points equivalence. -/
theorem twistedConjGroupoidEquivalence_eq_congr (σ : A →ₐ[R] A) :
    twistedConjGroupoidEquivalence (R := R) σ =
      MonoidHom.TwistedConjGroupoid.congr pointsMulEquiv
        (MonoidHom.ext (pointsMulEquiv_mapValue σ)) :=
  (rfl)

/-- The equivalence of groupoids is the functor induced by the points equivalence. -/
@[simp]
theorem twistedConjGroupoidEquivalence_functor (σ : A →ₐ[R] A) :
    (twistedConjGroupoidEquivalence σ).functor =
      MonoidHom.TwistedConjGroupoid.map
        (pointsMulEquiv (R := R) (A := A) : WithConv (R[T;T⁻¹] →ₐ[R] A) →* Aˣ)
        (MonoidHom.ext (pointsMulEquiv_mapValue σ)) :=
  MonoidHom.TwistedConjGroupoid.congr_functor _ _

/-- The inverse equivalence of groupoids is the functor induced by the inverse points
equivalence. -/
@[simp]
theorem twistedConjGroupoidEquivalence_inverse (σ : A →ₐ[R] A) :
    (twistedConjGroupoidEquivalence σ).inverse =
      MonoidHom.TwistedConjGroupoid.map _
        (pointsMulEquiv.symm_comp_eq_comp_symm_iff.2 (MonoidHom.ext (pointsMulEquiv_mapValue σ))) :=
  MonoidHom.TwistedConjGroupoid.congr_inverse _ _

end TauCeti.MultiplicativeGroup
