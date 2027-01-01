/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Realization

import TauCeti.Algebra.Lie.BaseChange.Weight

/-!
# Homomorphisms out of the Kac--Moody algebra of a Cartan datum

Let `D` be a Cartan datum whose coweight lattice `Y` has a finite `ℤ`-basis `b`, indexed by `κ`. Its
rational realization `D.realization b` has the Cartan space `ℚ^κ`, which is the base change of `Y`
along the coordinate map `b.coordinateMap ℚ`. A homomorphism from the Lie algebra which this
realization presents to a Lie algebra `L` over `ℚ` is given by a `ℤ`-linear map `θ : Y → L` and
elements `Eᵢ`, `Fᵢ` of `L`, where the relations have to be checked on `Y` only: the values of `θ`
commute, `Eᵢ` and `Fᵢ` have weights `αᵢ` and `-αᵢ` for `θ`, and `θ hᵢ`, `Eᵢ`, `Fᵢ` satisfy Serre's
relations.

## Main definitions

* `TauCeti.CartanDatum.coweightElement`: the Cartan element of a coweight in the presented algebra.

## Main results

* `TauCeti.CartanDatum.satisfiesRelations_lift`: the criterion above.
* `TauCeti.CartanDatum.presented_hom_ext`: a homomorphism is determined by its values on the Cartan
  elements of the coweights and on the raising and lowering generators.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§1.1--1.3.
-/

public section

open Module

namespace TauCeti.CartanDatum

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite κ] (D : CartanDatum ι X Y)
  (b : Basis κ ℤ Y)

/-- The Cartan element of a coweight in the Lie algebra presented by the rational realization of a
Cartan datum. -/
noncomputable def coweightElement : Y →+ KacMoody.PresentedLieAlgebra (D.realization b) :=
  (KacMoody.cartanElement (D.realization b)).toAddMonoidHom.comp
    (b.coordinateMap ℚ).toAddMonoidHom

/-- The Cartan element of the image of a coweight in the Cartan space. -/
@[simp]
theorem cartanElement_coordinateMap (y : Y) :
    KacMoody.cartanElement (D.realization b) (b.coordinateMap ℚ y) = D.coweightElement b y := (rfl)

/-- The Cartan element of the coordinate vector of a coweight. -/
@[simp]
theorem cartanElement_repr (y : Y) :
    KacMoody.cartanElement (D.realization b) (fun k ↦ (b.repr y k : ℚ)) =
      D.coweightElement b y := by
  rw [← b.coordinateMap_int, cartanElement_coordinateMap]

/-- The Cartan elements of two coweights commute. -/
@[simp]
theorem lie_coweightElement_coweightElement (y z : Y) :
    ⁅D.coweightElement b y, D.coweightElement b z⁆ = 0 := by
  rw [← cartanElement_coordinateMap, ← cartanElement_coordinateMap,
    KacMoody.lie_cartanElement_cartanElement]

/-- The raising generator `eᵢ` has weight `αᵢ`. -/
@[simp]
theorem lie_coweightElement_positiveGenerator (y : Y) (i : ι) :
    ⁅D.coweightElement b y, KacMoody.positiveGenerator (D.realization b) i⁆ =
      D.pairing (D.root i) y • KacMoody.positiveGenerator (D.realization b) i := by
  rw [← cartanElement_coordinateMap, KacMoody.lie_cartanElement_positiveGenerator,
    realization_root_coordinateMap, Int.cast_smul_eq_zsmul]

/-- The lowering generator `fᵢ` has weight `-αᵢ`. -/
@[simp]
theorem lie_coweightElement_negativeGenerator (y : Y) (i : ι) :
    ⁅D.coweightElement b y, KacMoody.negativeGenerator (D.realization b) i⁆ =
      -(D.pairing (D.root i) y • KacMoody.negativeGenerator (D.realization b) i) := by
  rw [← cartanElement_coordinateMap, KacMoody.lie_cartanElement_negativeGenerator,
    realization_root_coordinateMap, Int.cast_smul_eq_zsmul]

/-- The bracket of `eᵢ` and `fᵢ` is the Cartan element of the simple coroot `hᵢ`. -/
theorem lie_positiveGenerator_negativeGenerator_self (i : ι) :
    ⁅KacMoody.positiveGenerator (D.realization b) i,
      KacMoody.negativeGenerator (D.realization b) i⁆ = D.coweightElement b (D.coroot i) := by
  rw [KacMoody.lie_positiveGenerator_negativeGenerator_self, realization_coroot,
    cartanElement_repr]

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- A homomorphism out of the Lie algebra presented by the realization of a Cartan datum is
determined by its values on the Cartan elements of the coweights and on the raising and lowering
generators. -/
theorem presented_hom_ext {f g : KacMoody.PresentedLieAlgebra (D.realization b) →ₗ⁅ℚ⁆ L}
    (hH : ∀ y, f (D.coweightElement b y) = g (D.coweightElement b y))
    (hE : ∀ i, f (KacMoody.positiveGenerator (D.realization b) i) =
      g (KacMoody.positiveGenerator (D.realization b) i))
    (hF : ∀ i, f (KacMoody.negativeGenerator (D.realization b) i) =
      g (KacMoody.negativeGenerator (D.realization b) i)) : f = g := by
  refine KacMoody.hom_ext (fun x ↦ ?_) hE hF
  have h := (b.isBaseChange_coordinateMap ℚ).algHom_ext
    ((f : _ →ₗ[ℚ] L) ∘ₗ KacMoody.cartanElement (D.realization b))
    ((g : _ →ₗ[ℚ] L) ∘ₗ KacMoody.cartanElement (D.realization b)) fun y ↦ by
      simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap, cartanElement_coordinateMap]
        using hH y
  simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap] using LinearMap.congr_fun h x

/-- **Relations for the realization of a Cartan datum, checked on the coweight lattice.** Let the
values of a `ℤ`-linear map `θ` on the coweights commute, let `Eᵢ` and `Fᵢ` have weights `αᵢ` and
`-αᵢ` for `θ`, and let `θ hᵢ`, `Eᵢ`, `Fᵢ` satisfy Serre's relations. Then the `ℚ`-linear extension
of `θ` and the `Eᵢ`, `Fᵢ` satisfy the relations of the realization. -/
theorem satisfiesRelations_lift {θ : Y →ₗ[ℤ] L} {E F : ι → L} (hθ : ∀ y z, ⁅θ y, θ z⁆ = 0)
    (hS : IsSerreSystem ℚ D.cartan (fun i ↦ θ (D.coroot i)) E F)
    (hE : ∀ y i, ⁅θ y, E i⁆ = D.pairing (D.root i) y • E i)
    (hF : ∀ y i, ⁅θ y, F i⁆ = -(D.pairing (D.root i) y • F i)) :
    KacMoody.SatisfiesRelations (D.realization b) ((b.isBaseChange_coordinateMap ℚ).lift θ)
      E F where
  lie_cartan_cartan x z :=
    (b.isBaseChange_coordinateMap ℚ).lift_lie_eq_zero θ (fun y ↦ by
      rw [← lie_skew, (b.isBaseChange_coordinateMap ℚ).lift_lie_eq_zero θ (hθ · y), neg_zero]) x
  lie_cartan_positive x j :=
    (b.isBaseChange_coordinateMap ℚ).lift_lie_eq_smul θ ((D.realization b).root j) (fun y ↦ by
      rw [hE, realization_root_coordinateMap, Int.cast_smul_eq_zsmul]) x
  lie_cartan_negative x j := by
    simpa using (b.isBaseChange_coordinateMap ℚ).lift_lie_eq_smul θ (-(D.realization b).root j)
      (fun y ↦ by rw [hF, LinearMap.neg_apply, realization_root_coordinateMap, neg_smul,
        Int.cast_smul_eq_zsmul]) x
  lie_positive_negative_self i := by
    rw [hS.lie_E_F_self, realization_coroot, ← b.coordinateMap_int, IsBaseChange.lift_eq]
  lie_positive_negative_of_ne := hS.lie_E_F_of_ne
  serre_positive := hS.ad_pow_lie_E_E
  serre_negative := hS.ad_pow_lie_F_F

end TauCeti.CartanDatum
