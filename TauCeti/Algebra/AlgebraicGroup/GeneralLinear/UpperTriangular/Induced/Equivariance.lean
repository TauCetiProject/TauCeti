/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Translation

/-!
# Equivariance of the polynomial model of induced modules

The comparison from dual Weyl polynomials to right-weight functions sends `p` to
`p * det ^ (-m)`. This file proves that it intertwines the determinant-twisted row
substitution with left translation. For the point action of the left regular comodule,
the row substitution uses the inverse matrix, as required by `(g • f)(x) = f(g⁻¹x)`.

All statements hold over arbitrary commutative rings. In particular, applying them
with a polynomial or a coordinate algebra as base ring also detects universal points;
no assumption that rational points separate functions is used.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and II.2.1.
* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 4.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear.UpperTriangular

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The polynomial comparison intertwines pullback by left translation with row
substitution, twisted by the value of the determinant character `det ^ (-m)`.
The degree shift `e = d + m` allows arbitrary integer weights. -/
theorem leftTranslationAlgEquiv_dualWeylModuleEquiv
    {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m)
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] R))
    (p : dualWeylModule R n e) :
    HopfAlgebra.leftTranslationAlgEquiv g
        (dualWeylModuleEquiv h p : GeneralLinear.coordinateHopfAlgebra R n) =
      g.ofConv ((determinantGroupLike R n ^ (-m) :
        GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
          GeneralLinear.coordinateHopfAlgebra R n) •
        (dualWeylModuleEquiv h
          ⟨Matrix.mvPolynomialMulLeft (pointToGeneralLinear n g).val p,
            DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule _ p.property⟩ :
              GeneralLinear.coordinateHopfAlgebra R n) := by
  let χ := determinantGroupLike R n ^ (-m)
  have hχ : HopfAlgebra.leftTranslationAlgEquiv g
      (χ : GeneralLinear.coordinateHopfAlgebra R n) =
      g.ofConv (χ : GeneralLinear.coordinateHopfAlgebra R n) •
        (χ : GeneralLinear.coordinateHopfAlgebra R n) := by
    rw [HopfAlgebra.leftTranslationAlgEquiv_apply,
      (GroupLike.isGroupLikeElem_val χ).comul_eq_tmul_self]
    simp
  rw [coe_dualWeylModuleEquiv_apply h p, coe_dualWeylModuleEquiv_apply h]
  rw [map_mul, GeneralLinear.leftTranslationAlgEquiv_coordinateRingMap]
  rw [hχ, mul_smul_comm]

/-- On the left regular comodule, the induced-module comparison carries the action of
`g` to row substitution by `g⁻¹`, with the determinant twist evaluated at `g⁻¹`. -/
theorem lid_endOfPoint_dualWeylModuleEquiv
    {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m)
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] R))
    (p : dualWeylModule R n e) :
    letI := Comodule.leftRegular R (GeneralLinear.coordinateHopfAlgebra R n)
    TensorProduct.lid R (GeneralLinear.coordinateHopfAlgebra R n)
        (Comodule.endOfPoint (GeneralLinear.coordinateHopfAlgebra R n) g.ofConv
          (1 ⊗ₜ[R] (dualWeylModuleEquiv h p : GeneralLinear.coordinateHopfAlgebra R n))) =
      (g⁻¹).ofConv ((determinantGroupLike R n ^ (-m) :
        GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
          GeneralLinear.coordinateHopfAlgebra R n) •
        (dualWeylModuleEquiv h
          ⟨Matrix.mvPolynomialMulLeft (pointToGeneralLinear n g⁻¹).val p,
            DualWeylModule.mvPolynomialMulLeft_mem_dualWeylModule _ p.property⟩ :
              GeneralLinear.coordinateHopfAlgebra R n) := by
  rw [Comodule.lid_endOfPoint_leftRegular, leftTranslationAlgEquiv_dualWeylModuleEquiv]

end TauCeti.GeneralLinear.UpperTriangular
