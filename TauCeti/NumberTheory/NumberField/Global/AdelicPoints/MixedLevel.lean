/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Mixed
import TauCeti.Topology.Algebra.Algebra.Basic

/-!
# Mixed GL₂ levels on finite adelic points

The matrix description of a mixed K₀ and K₁ level agrees with the product level on GL₂-points.
This lets the restricted-product comparison for adelic points apply to the matrix subgroup.
In every rank, extending a local matrix by identity corresponds to placing its point in
one factor of the restricted product.
-/

public section

open IsDedekindDomain Matrix TauCeti.GeneralLinear TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

namespace TauCeti.IntegralModel.SIntegerModel

open FiniteAdeleRing

variable {K} {d : ℕ} {S : Set (HeightOneSpectrum R)}

open scoped Classical in
/-- Extension by identity of a local matrix gives the single-place element of the restricted
product of GLₙ-points, for any integral model away from finitely many places.
Here `generalLinearToPoint` is the simp normal form of `pointsMulEquiv.symm`. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_ofAdicCompletionGL
    (M : SIntegerModel R K (coordinateHopfAlgebra K d) S) (hS : S.Finite)
    (v : HeightOneSpectrum R) (g : GL (Fin d) (v.adicCompletion K)) :
    M.restrictedProductContinuousMulEquiv hS
        (generalLinearToPoint (R := K) d (ofAdicCompletionGL K v g)) =
      RestrictedProduct.mulSingle M.level v (generalLinearToPoint (R := K) d g) := by
  ext w : 1
  simp only [restrictedProductContinuousMulEquiv_apply, finiteLocalProjection_def,
    AlgHom.mapValue_apply, toConv_comp_generalLinearToPoint_ofConv,
    ContinuousAlgHom.toAlgHom_toRingHom]
  by_cases hw : w = v
  · subst w
    rw [map_proj_ofAdicCompletionGL_self, RestrictedProduct.mulSingle_eq_same]
  · rw [map_proj_ofAdicCompletionGL_of_ne hw, generalLinearToPoint_one,
      RestrictedProduct.mulSingle_eq_of_ne _ _ hw]

end TauCeti.IntegralModel.SIntegerModel

namespace IsDedekindDomain.FiniteAdeleRing

variable (S₀ S₁ : Finset (HeightOneSpectrum R)) (n : HeightOneSpectrum R → ℕ)

/-- Under the identification of GL₂-points with matrices, the mixed level pulls back to
the product of the prescribed local subgroups. This is the product level identified with
the subgroup of the restricted product by
`TauCeti.IntegralModel.SIntegerModel.comap_integralSubgroupOf_level`. -/
theorem comap_mixedLevel_pointsMulEquiv :
    (mixedLevel K S₀ S₁ n).comap (pointsMulEquiv (R := K) 2).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K 2) fun v ↦
        ((mixedLevelFactor K S₀ S₁ n v).map
          (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
            (pointsMulEquiv (R := K) 2).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    mem_mixedLevel_iff, mem_productLevel, finiteLocalProjection_def, pointsMulEquiv_mapValue,
    ContinuousAlgHom.toAlgHom_toRingHom]

end IsDedekindDomain.FiniteAdeleRing
