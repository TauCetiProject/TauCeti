/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Transpose
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft

/-!
# Left translation of polynomial matrix coordinates

The inclusion of polynomials in matrix entries into the coordinate algebra of `GLₙ`
intertwines row substitution by a matrix `g` with pullback along left translation by `g`.
This identifies polynomial row actions with the regular action on coordinate functions,
over arbitrary commutative rings.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 1.
-/

public section

open WithConv MvPolynomial
open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Left translation by a rational point multiplies the generic matrix on the left by
that point's matrix. -/
theorem leftTranslationAlgEquiv_genericMatrix
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (i j : Fin n) :
    HopfAlgebra.leftTranslationAlgEquiv g (genericMatrix R n i j) =
      ((pointToGeneralLinear n g).val.map (algebraMap R (coordinateHopfAlgebra R n)) *
        genericMatrix R n) i j := by
  rw [genericMatrix_apply, HopfAlgebra.leftTranslationAlgEquiv_apply,
    coordinateHopfAlgebra_comul_X]
  simp [Matrix.mul_apply, pointToGeneralLinear_apply, Algebra.smul_def]

/-- Restricting the row substitution `p(X) ↦ p(gX)` to `GLₙ` is pullback by left
translation by `g`. -/
theorem leftTranslationAlgEquiv_coordinateRingMap
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R))
    (p : MvPolynomial (Fin n × Fin n) R) :
    HopfAlgebra.leftTranslationAlgEquiv g
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) =
      coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (Matrix.mvPolynomialMulLeft (pointToGeneralLinear n g).val p)) := by
  rw [← aeval_genericMatrix, ← aeval_genericMatrix, Matrix.aeval_mvPolynomialMulLeft]
  rw [← AlgEquiv.toAlgHom_apply, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin n × Fin n → coordinateHopfAlgebra R n ↦ aeval f p)
  exact funext fun ij ↦ leftTranslationAlgEquiv_genericMatrix g ij.1 ij.2

/-- Right translation by a rational point multiplies the generic matrix on the right by that
point's matrix. -/
theorem rightTranslationAlgHom_genericMatrix
    (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (i j : Fin n) :
    HopfAlgebra.rightTranslationAlgHom a (genericMatrix R n i j) =
      (genericMatrix R n *
        (pointToGeneralLinear n a).val.map (algebraMap R (coordinateHopfAlgebra R n))) i j := by
  rw [genericMatrix_apply, HopfAlgebra.rightTranslationAlgHom_apply,
    coordinateHopfAlgebra_comul_X]
  simp [Matrix.mul_apply, pointToGeneralLinear_apply, Algebra.smul_def, mul_comm]

/-- **Transposition exchanges right and left translations.** For a rational point `a` of `GLₙ`,
right translation by `a` after the coordinate map of transposition `τ` is `τ` after left
translation by the point `a ∘ τ`, whose matrix is `aᵀ`: `F(gᵀ)` translated to `F((g a)ᵀ)` is
`F(aᵀ gᵀ)`. -/
theorem rightTranslationAlgHom_transposeCoordinateAlgEquiv
    (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (F : coordinateHopfAlgebra R n) :
    HopfAlgebra.rightTranslationAlgHom a (transposeCoordinateAlgEquiv R n F) =
      transposeCoordinateAlgEquiv R n
        (HopfAlgebra.leftTranslationAlgEquiv (toConv (a.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _))) F) := by
  have h := toConv_mul_comp_transposeCoordinateAlgEquiv
    (toConv (AlgHom.id R (coordinateHopfAlgebra R n)))
    (AlgHom.mapValue (Algebra.ofId R (coordinateHopfAlgebra R n)) a)
  rw [← HopfAlgebra.toConv_rightTranslationAlgHom] at h
  have hleft := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv
    (toConv (a.ofConv.comp (transposeCoordinateAlgEquiv R n).toAlgHom))
    (toConv (transposeCoordinateAlgEquiv R n).toAlgHom)
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.id_comp,
    AlgHom.comp_assoc] at h hleft
  rw [← hleft] at h
  exact congrArg (fun f ↦ f.ofConv F) h

end TauCeti.GeneralLinear
