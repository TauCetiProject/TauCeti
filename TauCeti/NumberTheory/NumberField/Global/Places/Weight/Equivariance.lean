/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Action
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Extension

/-!
# Equivariance of the transition maps of global weights

Let `F ⊆ K ⊆ L` be a tower with `L` a number field and `K/F` normal. The transition maps from the
places of `K` to the places of `L` multiply by local degrees. This file shows that they commute
with the Galois actions along the restriction `Gal(L/F) → Gal(K/F)`, for families with values in any
semiring, and so for integral families of degree zero and for global weights.

## Main definitions

* `TauCeti.GlobalNumberFields.Place.degreeZeroPullbackIntertwiningMap`: under the hypotheses above,
  the transition map as an intertwining map.

## Main results

* `TauCeti.GlobalNumberFields.Place.weightedPullback_localDegree_restrictNormalHom_smul`
* `TauCeti.GlobalNumberFields.Place.degreeZeroPullback_restrictNormalHom_smul`
* `TauCeti.GlobalNumberFields.globalWeightPullback_restrictNormalHom_smul`

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §8.3 and §10.3.
-/

public section

open Filter.TendstoCofinite NumberField
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

variable (F K L : Type*) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L]

namespace Place

variable {F} [NumberField L] [Normal F K]

section

-- The action on families is Mathlib's domain action, as in `Weight/Action.lean`.
attribute [local instance] Finsupp.comapSMul

/-- The pullback with local degrees commutes with field automorphisms along restriction, over any
semiring. -/
@[simp]
theorem weightedPullback_localDegree_restrictNormalHom_smul {R : Type*} [Semiring R]
    (σ : L ≃ₐ[F] L) (x : Place K →₀ R) :
    weightedPullback R (under K : Place L → Place K) (localDegree K)
        (AlgEquiv.restrictNormalHom K σ • x) =
      σ • weightedPullback R (under K : Place L → Place K) (localDegree K) x := by
  ext w
  simp only [Finsupp.comapSMul_apply, weightedPullback_apply, localDegree_smul, ← map_inv]
  exact congrArg (fun v ↦ (localDegree K w : R) * x v)
    (AlgEquiv.restrictNormal_smul_placeUnder σ⁻¹ w)

end

/-- The pullback with local degrees of families of degree zero commutes with field automorphisms
along restriction. -/
@[simp]
theorem degreeZeroPullback_restrictNormalHom_smul (σ : L ≃ₐ[F] L)
    (x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    degreeZeroPullback K L (AlgEquiv.restrictNormalHom K σ • x) =
      σ • degreeZeroPullback K L x := by
  apply Subtype.ext
  ext w
  simpa only [degreeZeroPullback_apply, AlgEquiv.smul_degreeZero_apply, weightedPullback_apply,
    Finsupp.comapSMul_apply] using
    DFunLike.congr_fun (weightedPullback_localDegree_restrictNormalHom_smul K L (R := ℤ) σ x.val) w

variable (F)

/-- The pullback with local degrees of families of degree zero, as an intertwining map along the
restriction `Gal(L/F) → Gal(K/F)` between the representations given by the Galois actions. -/
noncomputable def degreeZeroPullbackIntertwiningMap :
    Representation.IntertwiningMap
      ((Representation.ofDistribMulAction ℤ (K ≃ₐ[F] K)
        (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker).comp (AlgEquiv.restrictNormalHom K) :
          Representation ℤ (L ≃ₐ[F] L) _)
      (Representation.ofDistribMulAction ℤ (L ≃ₐ[F] L)
        (Finsupp.degree : (Place L →₀ ℤ) →+ ℤ).ker) where
  toLinearMap := (degreeZeroPullback K L).toIntLinearMap
  isIntertwining' σ := LinearMap.ext fun x ↦ by simp

/-- The intertwining map is the pullback with local degrees. -/
@[simp]
theorem degreeZeroPullbackIntertwiningMap_apply
    (x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    degreeZeroPullbackIntertwiningMap F K L x = degreeZeroPullback K L x :=
  (rfl)

/-- The additive map under the intertwining map is the pullback with local degrees. -/
@[simp]
theorem toAddMonoidHom_degreeZeroPullbackIntertwiningMap :
    (degreeZeroPullbackIntertwiningMap F K L).toLinearMap.toAddMonoidHom =
      degreeZeroPullback K L :=
  (rfl)

end Place

open Place

variable {F} [NumberField L] [Normal F K]

/-- Extension of global weights commutes with field automorphisms along restriction. -/
@[simp]
theorem globalWeightPullback_restrictNormalHom_smul (σ : L ≃ₐ[F] L) (x : globalWeight K) :
    globalWeightPullback K L (AlgEquiv.restrictNormalHom K σ • x) =
      σ • globalWeightPullback K L x := by
  apply Subtype.ext
  ext w
  simpa only [globalWeightPullback_apply, AlgEquiv.smul_globalWeight_apply, weightedPullback_apply,
    Finsupp.comapSMul_apply] using
    DFunLike.congr_fun (weightedPullback_localDegree_restrictNormalHom_smul K L (R := ℚ) σ x.val) w

end TauCeti.GlobalNumberFields
