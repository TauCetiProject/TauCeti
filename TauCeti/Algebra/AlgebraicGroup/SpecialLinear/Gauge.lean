/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Basic

/-!
# The gauge action of the special linear group on trace-zero connection matrices

For `G = SLₙ` the tangent space at the identity is the Lie algebra of trace-zero matrices
(`TauCeti.SpecialLinear.tangentMatrix`). Along a derivation `D` of `B`, the logarithmic derivative
`Derivation.pointRightLogDeriv` of `g ∈ SLₙ(B)` is the matrix `(Dg) g⁻¹`, and the gauge action
`Derivation.pointGauge` is `M ↦ g M g⁻¹ - (Dg) g⁻¹`. Both follow from the case of `GLₙ` in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge`, by naturality along the inclusion.

## Main results

* `TauCeti.SpecialLinear.tangentMatrix_pointRightLogDeriv`: `dlog g = (Dg) g⁻¹`.
* `TauCeti.SpecialLinear.tangentMatrix_pointGauge`: the gauge action of `SLₙ` is
  `g M g⁻¹ - (Dg) g⁻¹`.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (n : ℕ) (D : Derivation R B B)

/-- **The logarithmic derivative of a point of `SLₙ` is the matrix `(Dg) g⁻¹`.** -/
@[simp]
theorem tangentMatrix_pointRightLogDeriv (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    (tangentMatrix n (D.pointRightLogDeriv g) : Matrix (Fin n) (Fin n) B) =
      D.matrixRightLogDeriv (pointsToGL R n B g) := by
  have h : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (definingHopfIdeal R n).toIdeal) g =
      toConv (g.ofConv.comp (coordinateMap R n).hom) := by
    ext x
    simp [coordinateMap]
  rw [tangentMatrix_apply_coe, HopfIdeal.quotientLieHom_apply,
    Derivation.derivationComp_pointRightLogDeriv, GeneralLinear.tangentMatrix_pointRightLogDeriv,
    pointsToGL_apply, toGL_pointsMulEquiv, h]

/-- **The gauge action of `SLₙ` on tangent matrices is `g M g⁻¹ - (Dg) g⁻¹`.** -/
@[simp]
theorem tangentMatrix_pointGauge (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B))
    (A : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentMatrix n (D.pointGauge g A) : Matrix (Fin n) (Fin n) B) =
      D.matrixGauge (pointsToGL R n B g) (tangentMatrix n A : Matrix (Fin n) (Fin n) B) := by
  rw [Derivation.pointGauge_def, map_sub, AddSubgroupClass.coe_sub,
    tangentMatrix_pointRightLogDeriv, tangentMatrix_adDerivation_coe,
    counitPointsMulEquiv_eq_pointsMulEquiv, MulEquiv.apply_symm_apply,
    Derivation.matrixGauge_eq_conj_sub_matrixRightLogDeriv,
    ← map_inv (pointsToGL R n B), coe_pointsToGL, coe_pointsToGL, map_inv]

end TauCeti.SpecialLinear
