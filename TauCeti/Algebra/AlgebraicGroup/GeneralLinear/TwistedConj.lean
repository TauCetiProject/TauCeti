/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Twisted conjugacy on the points of `GL_n`

The points of the coordinate Hopf algebra of `GL_n` over `R` in a commutative `R`-algebra `A` are
the invertible `n × n` matrices over `A` (`TauCeti.GeneralLinear.pointsMulEquiv`), naturally in
`A`. So for an `R`-algebra endomorphism `σ` of `A`, the `σ`-conjugacy classes of the points of
`GL_n` are the classes of invertible matrices under `b ∼ g * b * σ(g)⁻¹`, where `σ` acts on the
entries; and the groupoids of twisted conjugation agree too.

Such a class describes a `σ`-semilinear map up to isomorphism: on the scalar extension of the
standard representation, a point `b` followed by `σ` on the scalars is the map `x ↦ b σ(x)` of the
matrix `b`.

## Main definitions

* `TauCeti.GeneralLinear.twistedConjClassesEquiv n σ`: the bijection on classes.
* `TauCeti.GeneralLinear.twistedConjGroupoidEquivalence n σ`: the equivalence of groupoids.

## Main results

* `TauCeti.GeneralLinear.piScalarRight_semilinearEndOfPoint`: the semilinear action of a point on
  the standard representation in terms of its matrix.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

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

attribute [local instance] standardComodule in
/-- **The semilinear action on the standard representation.** Under `A ⊗[R] Rⁿ ≃ Aⁿ`, the
`σ`-semilinear endomorphism attached to a point `b` of `GL_n` and the standard representation is the
map `x ↦ b σ(x)` of the matrix of `b`. -/
theorem piScalarRight_semilinearEndOfPoint {R : Type u} [CommRing R] [Algebra R A] (σ : A →ₐ[R] A)
    (b : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (x : A ⊗[R] (Fin n → R)) :
    TensorProduct.piScalarRight R A A (Fin n) (Comodule.semilinearEndOfPoint (Fin n → R) σ b x) =
      Matrix.mulVecSemilinear (σ : A →+* A) (pointToGeneralLinear n b)
        (TensorProduct.piScalarRight R A A (Fin n) x) := by
  rw [Comodule.semilinearEndOfPoint_apply]
  refine (LinearMap.congr_fun (piScalarRight_comp_endOfPoint R n b) _).trans ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.piScalarRight_rTensor A, Matrix.mulVecSemilinear_apply,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
    AlgHom.coe_toLinearMap, RingHom.coe_coe]

end TauCeti.GeneralLinear
