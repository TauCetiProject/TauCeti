/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.UpperTriangular

/-!
# Examples of the adelic modulus

Examples of the modulus `δ_P(x) = ‖det Ad(x)‖` (`TauCeti.AdelicPoints.adjointModulus`).

* The trivial group and the multiplicative group are commutative, so their modulus is `1`. For the
  multiplicative group the modulus is therefore not the idele norm of the tautological character.
* For the upper triangular subgroup of `GL₂` over `ℚ`, the adelic matrices `diag(2, 1)` and
  `diag(1, 2)`, with `2` at the real place and `1` at the finite places, have moduli `2` and `1/2`.
  Their determinants both have idele norm `2`, so the modulus of a parabolic subgroup is not a
  function of the determinant of the ambient `GL₂`.

## Main declarations

* `TauCeti.AdelicModulus.adjointModulus_trivialGroup`,
  `TauCeti.AdelicModulus.adjointModulus_multiplicativeGroup`: the commutative examples.
* `TauCeti.AdelicModulus.adjointModulus_diagonal_two_one`,
  `TauCeti.AdelicModulus.adjointModulus_diagonal_one_two`: the moduli `2` and `1/2`.
* `TauCeti.AdelicModulus.ideleNorm_det_diagonal_two_one`,
  `TauCeti.AdelicModulus.ideleNorm_det_diagonal_one_two`: the determinants.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §5, p. 25.
-/

public section

open NumberField
open scoped LaurentPolynomial NNReal

namespace TauCeti.AdelicModulus

open AdelicPoints GlobalNumberFields GeneralLinear

section Commutative

variable (K : Type*) [Field K] [NumberField K]

/-- The modulus of the trivial group is trivial. -/
theorem adjointModulus_trivialGroup : adjointModulus K K = 1 :=
  adjointModulus_eq_one_of_isCocomm K K

/-- The modulus of the multiplicative group is `1` at every idele. -/
theorem adjointModulus_multiplicativeGroup : adjointModulus K K[T;T⁻¹] = 1 :=
  adjointModulus_eq_one_of_isCocomm K K[T;T⁻¹]

end Commutative

private theorem coe_ideleNorm_twoInf_rat : ((ideleNorm (twoInf ℚ) : ℝ≥0) : ℝ) = 2 := by
  rw [coe_ideleNorm_twoInf, Module.finrank_self, pow_one]

/-- The adelic matrix `diag(2, 1)`, with `2` at the real place, has modulus `2` for the upper
triangular subgroup of `GL₂`. -/
theorem adjointModulus_diagonal_two_one :
    ((adjointModulus ℚ (UpperTriangular.coordinateHopfAlgebra ℚ 2)
      ((UpperTriangular.pointsMulEquiv ℚ 2 (A := AdeleRing (𝓞 ℚ) ℚ)).symm
        (UpperTriangularGroup.diagonalHom ![twoInf ℚ, 1])) : ℝ≥0) : ℝ) = 2 := by
  rw [adjointModulus_upperTriangular_eq_prod_zpow]
  simp [coe_ideleNorm_twoInf_rat]

/-- The adelic matrix `diag(1, 2)`, with `2` at the real place, has modulus `1/2` for the upper
triangular subgroup of `GL₂`. -/
theorem adjointModulus_diagonal_one_two :
    ((adjointModulus ℚ (UpperTriangular.coordinateHopfAlgebra ℚ 2)
      ((UpperTriangular.pointsMulEquiv ℚ 2 (A := AdeleRing (𝓞 ℚ) ℚ)).symm
        (UpperTriangularGroup.diagonalHom ![1, twoInf ℚ])) : ℝ≥0) : ℝ) = 1 / 2 := by
  rw [adjointModulus_upperTriangular_eq_prod_zpow]
  simp [coe_ideleNorm_twoInf_rat]

/-- The determinant of the adelic matrix `diag(2, 1)` has idele norm `2`. -/
theorem ideleNorm_det_diagonal_two_one :
    ((ideleNorm (Matrix.GeneralLinearGroup.det
      (UpperTriangularGroup.diagonalHom ![twoInf ℚ, 1] : GL (Fin 2) (AdeleRing (𝓞 ℚ) ℚ))) :
        ℝ≥0) : ℝ) = 2 := by
  rw [UpperTriangularGroup.det_coe_eq_prod_diag]
  simp [coe_ideleNorm_twoInf_rat]

/-- The determinant of the adelic matrix `diag(1, 2)` has idele norm `2`. -/
theorem ideleNorm_det_diagonal_one_two :
    ((ideleNorm (Matrix.GeneralLinearGroup.det
      (UpperTriangularGroup.diagonalHom ![1, twoInf ℚ] : GL (Fin 2) (AdeleRing (𝓞 ℚ) ℚ))) :
        ℝ≥0) : ℝ) = 2 := by
  rw [UpperTriangularGroup.det_coe_eq_prod_diag]
  simp [coe_ideleNorm_twoInf_rat]

end TauCeti.AdelicModulus
