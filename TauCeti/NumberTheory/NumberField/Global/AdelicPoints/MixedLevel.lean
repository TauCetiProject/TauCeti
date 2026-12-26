/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Mixed
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CongruenceLevel

/-!
# Mixed GL₂ levels on finite adelic points

The matrix description of a mixed K₀ and K₁ level agrees with the product level on GL₂-points.
This lets the restricted-product comparison for adelic points apply to the matrix subgroup.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix TauCeti.GeneralLinear

namespace TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R))

/-- Under the identification of GL₂-points with matrices, the mixed level pulls back to
the product of the prescribed local subgroups. This is the product level identified with
the subgroup of the restricted product by
`TauCeti.IntegralModel.SIntegerModel.comap_integralSubgroupOf_level`. -/
theorem comap_pointsMulEquiv_mixedLevel :
    (mixedLevel K n T).comap (pointsMulEquiv (R := K) 2).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K 2) fun v ↦
        ((mixedLevelFactor K n T v).map
          (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
            (pointsMulEquiv (R := K) 2).toMonoidHom := by
  rw [mixedLevel_eq_iInf, comap_pointsMulEquiv_iInf]

end TauCeti.AdelicPoints
