/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Factor
import TauCeti.Topology.Algebra.Algebra.Basic

/-!
# Congruence levels as product levels in the finite adelic points of `GL_n`

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a
number field. The finite adelic points of the affine group `GL_n` over `K` are the matrix group
`GL_n(𝔸_f)`, through `TauCeti.GeneralLinear.pointsMulEquiv`, and likewise at each finite place.
Under these identifications the congruence levels `K₀(N)`, `K₁(N)` and `K(N)` of matrices are the
product levels `∏_v U_v` of `TauCeti.AdelicPoints.productLevel`, with `U_v` the local factor of the
level at `v`.

For `N ≠ ⊥` the local factors are `K₀(𝔭_vᵉ)`, `K₁(𝔭_vᵉ)` and `K(𝔭_vᵉ)`, with `e` the exponent of
`v` in `N`, by `IsDedekindDomain.FiniteAdeleRing.comap_ofAdicCompletionGL_level0_eq_localLevel0`
and its analogues.

## Main results

* `TauCeti.AdelicPoints.comap_pointsMulEquiv_iInf`: a product of subgroups of the groups
  `GL_n(K_v)`, read in the points of `GL_n`, is a product level.
* `TauCeti.AdelicPoints.comap_pointsMulEquiv_level0`, `comap_pointsMulEquiv_level1`,
  `comap_pointsMulEquiv_principalLevel`: the congruence levels are product levels.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductContinuousMulEquiv_ofAdicCompletionGL`
  identifies extension by identity with the single-place embedding into the restricted product.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.7, p. 8.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix TauCeti.GeneralLinear

namespace TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Products of matrix groups are product levels.** For subgroups `U_v ≤ GL_n(K_v)`, one at each
finite place, the finite adelic points of `GL_n` whose matrix lies in `∏_v U_v` form the product
level of the subgroups of points of `GL_n` over `K_v` whose matrix lies in `U_v`. -/
theorem comap_pointsMulEquiv_iInf (n : ℕ)
    (U : ∀ v : HeightOneSpectrum R, Subgroup (GL (Fin n) (v.adicCompletion K))) :
    (⨅ v, (U v).comap
        (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))).comap
          (pointsMulEquiv (R := K) n).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K n) fun v ↦
        (U v).comap (pointsMulEquiv (R := K) n).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_iInf, MulEquiv.coe_toMonoidHom, mem_productLevel,
    finiteLocalProjection_def, pointsMulEquiv_mapValue]
  -- Both sides now ask, for every `v`, that the image of the matrix of `x` under the projection to
  -- `K_v` lies in `U v`; they differ only in how that projection is written, as a ring homomorphism
  -- or as an algebra homomorphism.
  exact Iff.rfl

variable (K)

/-- **`K₀(N)` is a product level**: read in the finite adelic points of `GL₂`, it is the product
over the finite places of its local factors. -/
theorem comap_pointsMulEquiv_level0 (N : Ideal R) :
    (level0 K N).comap (pointsMulEquiv (R := K) 2).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K 2) fun v ↦
        ((level0 K N).comap (ofAdicCompletionGL K v)).comap
          (pointsMulEquiv (R := K) 2).toMonoidHom := by
  rw [← comap_pointsMulEquiv_iInf, ← level0_eq_iInf_comap]

/-- **`K₁(N)` is a product level**: read in the finite adelic points of `GL₂`, it is the product
over the finite places of its local factors. -/
theorem comap_pointsMulEquiv_level1 (N : Ideal R) :
    (level1 K N).comap (pointsMulEquiv (R := K) 2).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K 2) fun v ↦
        ((level1 K N).comap (ofAdicCompletionGL K v)).comap
          (pointsMulEquiv (R := K) 2).toMonoidHom := by
  rw [← comap_pointsMulEquiv_iInf, ← level1_eq_iInf_comap]

/-- **`K(N)` is a product level**: read in the finite adelic points of `GL_n`, it is the product
over the finite places of its local factors. -/
theorem comap_pointsMulEquiv_principalLevel (n : ℕ) (N : Ideal R) :
    (principalLevel K (Fin n) N).comap (pointsMulEquiv (R := K) n).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K n) fun v ↦
        ((principalLevel K (Fin n) N).comap (ofAdicCompletionGL K v)).comap
          (pointsMulEquiv (R := K) n).toMonoidHom := by
  rw [← comap_pointsMulEquiv_iInf, ← principalLevel_eq_iInf_comap]

end TauCeti.AdelicPoints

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
