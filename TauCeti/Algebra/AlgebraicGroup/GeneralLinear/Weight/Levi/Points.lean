/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso

/-!
# The generic matrix and the points of a weight Levi

Let `w : Fin N → ℤ` be a weight and let `M ⊆ GL_N` be its weight Levi, the group scheme of the
invertible matrices whose entry `(i, j)` vanishes when `w i ≠ w j`. This file defines the generic
matrix of `M`, with entries in the coordinate ring of `M`, and identifies the points of `M` with the
block-diagonal invertible matrices. Evaluating the generic matrix at a point gives the matrix of
that point.

## Main declarations

* `TauCeti.GeneralLinear.weightLeviGenericMatrix`: the generic matrix of `M`, with
  `TauCeti.GeneralLinear.weightLeviGenericMatrix_apply` for its entries.
* `TauCeti.GeneralLinear.weightLeviPointsMulEquiv`: the points of `M` are the block-diagonal
  invertible matrices.
* `TauCeti.GeneralLinear.map_weightLeviGenericMatrix`: the generic matrix at a point.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] {N : ℕ} (w : Fin N → ℤ)

/-- The generic matrix of the weight Levi of `w`: the image of the generic matrix of `GL_N` in the
coordinate ring of the Levi. -/
noncomputable def weightLeviGenericMatrix :
    Matrix (Fin N) (Fin N) (weightLeviCoordinateHopfAlgebra R w) :=
  (genericMatrix R N).map (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
    (weightLeviDefiningHopfIdeal R w)).hom

/-- The generic matrix of a weight Levi is the image of the generic matrix of `GL_N`. -/
theorem weightLeviGenericMatrix_def :
    weightLeviGenericMatrix R w = (genericMatrix R N).map (CommHopfAlgCat.mkQuotient
      (coordinateHopfAlgebra R N) (weightLeviDefiningHopfIdeal R w)).hom := by
  rw [weightLeviGenericMatrix]

/-- An entry of the generic matrix of a weight Levi is the class of the entry of the generic matrix
of `GL_N`. It vanishes between different blocks, by
`TauCeti.GeneralLinear.weightLeviQuotient_mk_genericMatrix_apply_of_ne`. -/
@[simp]
theorem weightLeviGenericMatrix_apply (i j : Fin N) :
    weightLeviGenericMatrix R w i j =
      Ideal.Quotient.mk (weightLeviDefiningHopfIdeal R w).toIdeal (genericMatrix R N i j) := by
  rw [weightLeviGenericMatrix, Matrix.map_apply, CommHopfAlgCat.mkQuotient_apply,
    Ideal.Quotient.mkₐ_eq_mk]

variable {R} {A : Type v} [CommRing A] [Algebra R A]

/-- **The points of the weight Levi of `w` are the block-diagonal invertible matrices**: the
`g ∈ GL_N(A)` with `g i j = 0` whenever `w i ≠ w j`. -/
noncomputable def weightLeviPointsMulEquiv :
    WithConv (weightLeviCoordinateHopfAlgebra R w →ₐ[R] A) ≃* leviSubgroup w A :=
  CommHopfAlgCat.quotientPointsMulEquivOfMemIff (A := CommAlgCat.of R A) _ _ (pointsMulEquiv N) _
    fun g ↦ (mem_weightLeviDefiningPointsSubgroup_iff_apply_eq_zero R w g).trans
      (mem_leviSubgroup w).symm

/-- The matrix of a point of the weight Levi is the matrix of its image in `GL_N`. -/
@[simp]
theorem coe_weightLeviPointsMulEquiv
    (x : WithConv (weightLeviCoordinateHopfAlgebra R w →ₐ[R] A)) :
    (weightLeviPointsMulEquiv w x : GL (Fin N) A) =
      pointsMulEquiv N ((CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w)).hom.mapDomain x) := by
  rw [← CommHopfAlgCat.coe_quotientPointsHom _ _ (CommAlgCat.of R A)]
  exact CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff (A := CommAlgCat.of R A) ..

/-- The image in `GL_N` of the point of the weight Levi given by a block-diagonal invertible matrix
is the point given by that matrix. -/
@[simp↓]
theorem mapDomain_mkQuotient_weightLeviPointsMulEquiv_symm_apply (g : leviSubgroup w A) :
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R N)
        (weightLeviDefiningHopfIdeal R w)).hom.mapDomain ((weightLeviPointsMulEquiv w).symm g) =
      (pointsMulEquiv N).symm (g : GL (Fin N) A) := by
  rw [MulEquiv.eq_symm_apply, ← coe_weightLeviPointsMulEquiv, MulEquiv.apply_symm_apply]

/-- Evaluating the generic matrix of the weight Levi at a point gives the matrix of that point. -/
theorem map_weightLeviGenericMatrix (x : WithConv (weightLeviCoordinateHopfAlgebra R w →ₐ[R] A)) :
    (weightLeviGenericMatrix R w).map x.ofConv = (weightLeviPointsMulEquiv w x : GL (Fin N) A) := by
  ext i j
  rw [coe_weightLeviPointsMulEquiv, pointsMulEquiv_apply, pointToGeneralLinear_apply,
    ← genericMatrix_apply, weightLeviGenericMatrix, Matrix.map_apply, Matrix.map_apply]
  exact (BialgHom.mapDomain_apply_apply _ _ _).symm

end TauCeti.GeneralLinear
