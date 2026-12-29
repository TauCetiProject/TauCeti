/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.PrincipalLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup

/-!
# Principal levels of `GLₙ`

Let `R` be a Dedekind domain with fraction field `K`. The principal level
`TauCeti.IntegralModel.principalLevel` of the standard model of `GLₙ` over `R` is the group `K(N)`
of matrices of `GLₙ(Ô)` congruent to `1` modulo `N Ô`, which is
`IsDedekindDomain.FiniteAdeleRing.principalLevel`, read in the finite adelic points of the affine
group `GLₙ` through `TauCeti.GeneralLinear.pointsMulEquiv`.

## Main results

* `TauCeti.IntegralModel.pointsMulEquiv_pointsMap_generalLinear`: the matrix of an integral point.
* `TauCeti.IntegralModel.principalLevel_generalLinear`: the comparison of principal levels.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.IntegralModel

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (n : ℕ)

/-- The matrix of a point of `GLₙ` over `Ô`, read as a finite adelic point of `GLₙ`, is the matrix
of the point, read over the finite adeles. -/
theorem pointsMulEquiv_pointsMap_generalLinear
    (x : WithConv (coordinateHopfAlgebra R n →ₐ[R] integralAdeles R K)) :
    pointsMulEquiv n (pointsMap (coordinateHopfAlgebraBaseChangeBialgEquiv R K n)
        (integralAdeles R K) x) =
      integralGL K (Fin n) (pointsMulEquiv n x) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  have h := pointsMap_apply_one_tmul (coordinateHopfAlgebraBaseChangeBialgEquiv R K n)
    (integralAdeles R K) x
    (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j))))
  rw [coordinateHopfAlgebraBaseChangeBialgEquiv_tmul_coordinateRingMap, one_smul,
    MvPolynomial.map_X] at h
  rw [integralGL_apply, pointsMulEquiv_apply, pointsMulEquiv_apply, pointToGeneralLinear_apply,
    pointToGeneralLinear_apply]
  exact h

/-- **The principal levels of `GLₙ`**: for the standard model of `GLₙ` over `R`, the principal level
`K(N)` is the group of matrices in `GLₙ(Ô)` congruent to `1` modulo `N Ô`. -/
theorem principalLevel_generalLinear (N : Ideal R) :
    principalLevel (coordinateHopfAlgebraBaseChangeBialgEquiv R K n) N =
      (FiniteAdeleRing.principalLevel K (Fin n) N).comap
        (pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n).toMonoidHom := by
  have h : ((pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n).toMonoidHom.comp
      (pointsMap (coordinateHopfAlgebraBaseChangeBialgEquiv R K n) (integralAdeles R K))) =
      (integralGL K (Fin n)).comp
        (pointsMulEquiv (R := R) (A := integralAdeles R K) n).toMonoidHom :=
    MonoidHom.ext (pointsMulEquiv_pointsMap_generalLinear n)
  rw [principalLevel_eq_map_ker, ← map_congruenceSubgroup (R := R), Subgroup.map_map, ← h,
    ← Subgroup.map_map, ← principalLevel_def]
  exact (Subgroup.comap_map_eq_self_of_injective (MulEquiv.injective _) _).symm

end TauCeti.IntegralModel
