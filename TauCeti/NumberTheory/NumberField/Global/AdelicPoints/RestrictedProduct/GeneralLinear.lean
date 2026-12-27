/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.Topology.Algebra.Algebra.Basic

/-!
# Single-place embeddings of GLₙ in the restricted product

Under the restricted-product identification of finite adelic points of GLₙ, extending a
local matrix by the identity agrees with `RestrictedProduct.mulSingle`. This lets one
compute with a single local factor for any integral model away from finitely many places.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix TauCeti.GeneralLinear

namespace TauCeti.IntegralModel.SIntegerModel

open TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {d : ℕ} {S : Set (HeightOneSpectrum R)}

/-- Extension by identity of a local matrix gives the single-place element of the restricted
product of GLₙ-points, for any integral model away from finitely many places.
Here `generalLinearToPoint` is the simp normal form of `pointsMulEquiv.symm`. -/
@[simp]
theorem restrictedProductContinuousMulEquiv_ofAdicCompletionGL
    [DecidableEq (HeightOneSpectrum R)]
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
