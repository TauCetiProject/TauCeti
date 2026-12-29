/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj

/-!
# Twisted conjugacy on the points of `GL_n`

The points of the coordinate Hopf algebra of `GL_n` over `R` in a commutative `R`-algebra `A` are
the invertible `n × n` matrices over `A` (`TauCeti.GeneralLinear.pointsMulEquiv`), naturally in
`A`. So for an `R`-algebra endomorphism `σ` of `A`, the `σ`-conjugacy classes of the points of
`GL_n` are the classes of invertible matrices under `b ∼ g * b * σ(g)⁻¹`, where `σ` acts on the
entries; and the groupoids of twisted conjugation agree too.

## Main definitions

* `TauCeti.GeneralLinear.twistedConjClassesEquiv n σ`: the bijection on classes.
* `TauCeti.GeneralLinear.twistedConjGroupoidEquivalence n σ`: the equivalence of groupoids.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

/-- **Twisted conjugacy classes of `GL_n`.** The `σ`-conjugacy classes of the `A`-valued points of
`GL_n` are the `σ`-conjugacy classes of invertible matrices over `A`. -/
noncomputable def twistedConjClassesEquiv (σ : A →ₐ[R] A) :
    σ.TwistedConjClasses (coordinateHopfAlgebra R n) ≃
      (Matrix.GeneralLinearGroup.map (n := Fin n) (σ : A →+* A)).TwistedConjClasses :=
  MonoidHom.TwistedConjClasses.congr (pointsMulEquiv n)
    (MonoidHom.ext (pointsMulEquiv_mapValue n σ))

/-- The class of a point corresponds to the class of its matrix. -/
@[simp]
theorem twistedConjClassesEquiv_mk (σ : A →ₐ[R] A)
    (b : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    twistedConjClassesEquiv n σ (.mk _ b) = .mk _ (pointsMulEquiv n b) :=
  MonoidHom.TwistedConjClasses.congr_mk _ (MonoidHom.ext (pointsMulEquiv_mapValue n σ)) b

/-- The class of an invertible matrix corresponds to the class of its point. -/
@[simp]
theorem twistedConjClassesEquiv_symm_mk (σ : A →ₐ[R] A) (g : Matrix.GeneralLinearGroup (Fin n) A) :
    (twistedConjClassesEquiv n σ).symm (.mk _ g) =
      .mk (AlgHom.mapValue σ) ((pointsMulEquiv n).symm g) :=
  MonoidHom.TwistedConjClasses.congr_symm_mk _ (MonoidHom.ext (pointsMulEquiv_mapValue n σ)) g

/-- The groupoid of `σ`-twisted conjugation on the points of `GL_n` is equivalent to that on
invertible matrices. -/
noncomputable def twistedConjGroupoidEquivalence (σ : A →ₐ[R] A) :
    σ.TwistedConjGroupoid (coordinateHopfAlgebra R n) ≌
      (Matrix.GeneralLinearGroup.map (n := Fin n) (σ : A →+* A)).TwistedConjGroupoid :=
  MonoidHom.TwistedConjGroupoid.congr (pointsMulEquiv n)
    (MonoidHom.ext (pointsMulEquiv_mapValue n σ))

/-- The equivalence of groupoids is the one induced by the points equivalence. -/
theorem twistedConjGroupoidEquivalence_eq_congr (σ : A →ₐ[R] A) :
    twistedConjGroupoidEquivalence n σ =
      MonoidHom.TwistedConjGroupoid.congr (pointsMulEquiv n)
        (MonoidHom.ext (pointsMulEquiv_mapValue n σ)) :=
  (rfl)

/-- The equivalence of groupoids is the functor induced by the points equivalence. -/
@[simp]
theorem twistedConjGroupoidEquivalence_functor (σ : A →ₐ[R] A) :
    (twistedConjGroupoidEquivalence n σ).functor =
      MonoidHom.TwistedConjGroupoid.map
        (pointsMulEquiv (R := R) (A := A) n :
          WithConv (coordinateHopfAlgebra R n →ₐ[R] A) →* Matrix.GeneralLinearGroup (Fin n) A)
        (MonoidHom.ext (pointsMulEquiv_mapValue n σ)) :=
  MonoidHom.TwistedConjGroupoid.congr_functor _ _

/-- The inverse equivalence of groupoids is the functor induced by the inverse points
equivalence. -/
@[simp]
theorem twistedConjGroupoidEquivalence_inverse (σ : A →ₐ[R] A) :
    (twistedConjGroupoidEquivalence n σ).inverse =
      MonoidHom.TwistedConjGroupoid.map _
        ((pointsMulEquiv n).symm_comp_eq_comp_symm_iff.2
          (MonoidHom.ext (pointsMulEquiv_mapValue n σ))) :=
  MonoidHom.TwistedConjGroupoid.congr_inverse _ _

end TauCeti.GeneralLinear
