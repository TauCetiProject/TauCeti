/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# The adjoint action of the special linear group

The tangent Lie algebra of `SLₙ` is the Lie algebra of trace-zero matrices. Its adjoint
action is conjugation by the corresponding determinant-one matrix over every commutative
coefficient algebra, including nonreduced ones. This comparison supports the calculation
of adjoint weights for `SLₙ`. Over a `ℚ`-algebra, a point whose matrix is the exponential of a
nilpotent trace-zero matrix `N` acts by the exponential of `ad N`.

## Main declarations

* `TauCeti.SpecialLinear.tangentMatrix_adDerivation_coe`: identifies the adjoint action
  on `Lie(SLₙ)` with conjugation by its image in `GLₙ`.
* `TauCeti.SpecialLinear.adDerivation_eq_smul_iff`: eigenvectors of the adjoint action are
  eigenvectors of matrix conjugation.
* `TauCeti.SpecialLinear.adDerivation_eq_exp_ad`: the adjoint action of the exponential of a
  nilpotent matrix is the exponential of its adjoint action.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.d (the adjoint representation), cf. 10.24.
-/

public section

namespace TauCeti.SpecialLinear

open WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
variable (n : ℕ)

/-- The adjoint action of `SLₙ` on its tangent Lie algebra is conjugation on trace-zero
matrices by the ambient `GLₙ` point. This holds for every commutative coefficient algebra. -/
@[simp]
theorem tangentMatrix_adDerivation_coe
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R]
      Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B))
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentMatrix n (Derivation.adDerivation B g d) : Matrix (Fin n) (Fin n) B) =
      (counitPointsMulEquiv n g : Matrix (Fin n) (Fin n) B) *
      (tangentMatrix n d : Matrix (Fin n) (Fin n) B) *
      ((counitPointsMulEquiv n g)⁻¹ : Matrix.SpecialLinearGroup (Fin n) B) := by
  rw [tangentMatrix_apply_coe, HopfIdeal.quotientLieHom_adDerivation,
    GeneralLinear.tangentMatrix_adDerivation, ← tangentMatrix_apply_coe n d]
  have hgl := (toGL_counitPointsMulEquiv n g).symm
  simp only [coordinateMap, CommHopfAlgCat.hom_mkQuotient] at hgl
  rw [hgl]
  rw [← map_inv Matrix.SpecialLinearGroup.toGL,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- A tangent vector to `SLₙ` is an eigenvector of the adjoint action of a point exactly when its
trace-zero matrix is an eigenvector, with the same eigenvalue, of conjugation by the matrix of
the point. -/
theorem adDerivation_eq_smul_iff
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R]
      Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B))
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) (c : B) :
    Derivation.adDerivation B g d = c • d ↔
      (counitPointsMulEquiv n g : Matrix (Fin n) (Fin n) B) *
        (tangentMatrix n d : Matrix (Fin n) (Fin n) B) *
        ((counitPointsMulEquiv n g)⁻¹ : Matrix.SpecialLinearGroup (Fin n) B) =
      c • (tangentMatrix n d : Matrix (Fin n) (Fin n) B) := by
  rw [← tangentMatrix_adDerivation_coe, ← SetLike.val_smul, Subtype.coe_inj, ← map_smul,
    ← tangentLieEquivSl_apply n (Derivation.adDerivation B g d),
    ← tangentLieEquivSl_apply n (c • d)]
  exact (tangentLieEquivSl (R := R) (B := B) n).injective.eq_iff.symm

/-- A tangent vector to `SLₙ` with nilpotent matrix is ad-nilpotent. -/
theorem isNilpotent_ad_of_isNilpotent_tangentMatrix
    {e : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)}
    (he : IsNilpotent (tangentMatrix n e : Matrix (Fin n) (Fin n) B)) :
    IsNilpotent (LieAlgebra.ad B (Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) e) := by
  rw [← LieEquiv.isNilpotent_ad_apply_iff (tangentLieEquivSl (R := R) (B := B) n),
    tangentLieEquivSl_apply]
  exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := B) he)

/-- **The adjoint action of an exponential.** If the matrix of a point `g` of `SLₙ` is the
exponential of the matrix of a tangent vector `e`, then the adjoint action of `g` is the exponential
of `ad e`. The matrix of `e` is then nilpotent, as `IsNilpotent.exp` is invertible only at nilpotent
elements. -/
theorem adDerivation_eq_exp_ad [Algebra ℚ B]
    [Module ℚ (Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B))]
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R]
      Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B))
    {e : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)}
    (hg : (counitPointsMulEquiv n g : Matrix (Fin n) (Fin n) B) =
      IsNilpotent.exp (tangentMatrix n e : Matrix (Fin n) (Fin n) B))
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    Derivation.adDerivation B g d = IsNilpotent.exp (LieAlgebra.ad B _ e) d := by
  have he : IsNilpotent (tangentMatrix n e : Matrix (Fin n) (Fin n) B) := by
    rw [← IsNilpotent.isUnit_exp_iff, ← hg]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp)
  let f : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B) →ₗ⁅B⁆ Matrix (Fin n) (Fin n) B :=
    (LieAlgebra.SpecialLinear.sl (Fin n) B).incl.comp
      (tangentLieEquivSl (R := R) (B := B) n).toLieHom
  have hf (d) : f d = tangentMatrix n d := by
    simp only [f, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieSubalgebra.coe_incl]
    rw [tangentLieEquivSl_apply]
  have hinj : Function.Injective f :=
    Subtype.val_injective.comp (tangentLieEquivSl (R := R) (B := B) n).injective
  have hinv : ((counitPointsMulEquiv n g)⁻¹ : Matrix.SpecialLinearGroup (Fin n) B).val =
      IsNilpotent.exp (-(tangentMatrix n e : Matrix (Fin n) (Fin n) B)) :=
    left_inv_eq_right_inv
      (by rw [← hg, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one])
      (IsNilpotent.exp_mul_exp_neg_self he)
  have had := LieAlgebra.ad_nilpotent_of_nilpotent (R := B) he
  apply hinj
  rw [Module.End.map_exp _ (isNilpotent_ad_of_isNilpotent_tangentMatrix n he) (hf e ▸ had) f
    (fun z ↦ by simp only [LieAlgebra.ad_apply, LieHom.map_lie]) d, hf, hf, hf,
    tangentMatrix_adDerivation_coe, hinv, hg, ← expAd_apply _ had,
    expAd_apply_eq_exp_mul_exp_neg he]

end TauCeti.SpecialLinear
