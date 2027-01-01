/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Adjoint

/-!
# The adelic modulus of the upper triangular subgroup of `GLₙ`

Let `Bₙ` be the group of invertible upper triangular matrices over a number field `K`. At an adelic
matrix `b ∈ Bₙ(𝔸_K)` its modulus is

`δ_B(b) = ∏_{i < j} ‖bᵢᵢ‖ / ‖bⱼⱼ‖ = ∏ᵢ ‖bᵢᵢ‖ ^ (n - 1 - 2 i)`,

with the indices `i` running from `0` to `n - 1`.

## Main results

* `TauCeti.AdelicPoints.adjointModulus_upperTriangular`: the modulus of `Bₙ` is
  `TauCeti.borelModulusChar` for the idele norm, evaluated at the diagonal.
* `TauCeti.AdelicPoints.adjointModulus_upperTriangular_eq_prod_zpow`: the second formula.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §5, p. 25.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GeneralLinear

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- **The modulus of the upper triangular subgroup of `GLₙ`** is `∏_{i < j} ‖bᵢᵢ‖ / ‖bⱼⱼ‖`. -/
theorem adjointModulus_upperTriangular
    (x : AdelicPoints (𝓞 K) K (UpperTriangular.coordinateHopfAlgebra K n)) :
    adjointModulus K (UpperTriangular.coordinateHopfAlgebra K n) x =
      borelModulusChar ideleNorm (UpperTriangularGroup.diag
        (UpperTriangular.pointsMulEquiv K n (A := AdeleRing (𝓞 K) K) x)) := by
  rw [adjointModulus_eq_ideleNorm_detChar, UpperTriangular.detChar_adjointRepresentation,
    map_borelModulusChar, MonoidHom.comp_id]

/-- The modulus of the upper triangular subgroup of `GLₙ` is `∏ᵢ ‖bᵢᵢ‖ ^ (n - 1 - 2 i)`. -/
theorem adjointModulus_upperTriangular_eq_prod_zpow
    (x : AdelicPoints (𝓞 K) K (UpperTriangular.coordinateHopfAlgebra K n)) :
    adjointModulus K (UpperTriangular.coordinateHopfAlgebra K n) x =
      ∏ i, ideleNorm (UpperTriangularGroup.diag
        (UpperTriangular.pointsMulEquiv K n (A := AdeleRing (𝓞 K) K) x) i) ^
          ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [adjointModulus_upperTriangular, borelModulusChar_eq_prod_zpow_fin]

end TauCeti.AdelicPoints
