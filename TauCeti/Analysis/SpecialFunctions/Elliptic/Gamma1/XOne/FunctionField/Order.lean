/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.XOne.FunctionField.Scheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-!
# Algebraic and analytic orders on `Y₁(N)`

Let `N ≥ 4`. The rational functions on the complex curve `Y₁(N)_ℂ` are the meromorphic functions on
the compact Riemann surface `X₁(N)` (`TauCeti.complexYOneFunctionFieldEquiv`). A rational function
has an algebraic order at the closed point `u₁(z) = (E_z, 1 / N)`, for `z ∈ ℍ`, in the discrete
valuation ring `𝒪_{Y₁(N)_ℂ, u₁(z)}`, and the corresponding meromorphic function has an analytic
order at the image of `z`. The two orders are equal. In particular a rational function is regular at
`u₁(z)` exactly when the meromorphic function has no pole at the image of `z`, and it is regular on
an open subset `U` exactly when there is no pole at the image of any `z` with `u₁(z) ∈ U`.

The function `t(u₁(z))` attached to a germ `t ∈ 𝒪_{Y₁(N)_ℂ, u₁(z)}` has no pole at the image of `z`,
so the local ring is contained in the valuation ring of the analytic order. A discrete valuation
ring is maximal among the proper subrings of its fraction field, so the two valuation rings agree.

## Main results

* `TauCeti.exists_complexYOnePoint_apply_eq`: the closed points of `Y₁(N)_ℂ` are the `u₁(z)`.
* `TauCeti.map_place_complexYOneFunctionFieldEquiv`: the places of `Y₁(N)_ℂ` at `u₁(z)` and of
  `X₁(N)` at the image of `z` correspond.
* `TauCeti.order_complexYOneFunctionFieldEquiv`: **the algebraic and analytic orders are equal**.
* `TauCeti.exists_germToFunctionField_eq_iff_forall_ne_infty`: a rational function is regular on an
  open subset `U` exactly when it has no poles at the points of `U`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, I.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry CongruenceSubgroup OnePoint UpperHalfPlane IsLocalRing
open Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-! ### The closed points of `Y₁(N)_ℂ` -/

/-- The point `u₁(z)` of `Y₁(N)_ℂ` is closed. -/
theorem isClosed_singleton_complexYOnePoint (hN : 4 ≤ N) (z : ℍ) :
    IsClosed {complexYOnePoint hN z (closedPoint ℂ)} := by
  refine Scheme.Hom.isClosed_singleton_apply_closedPoint (L := ℂ) (complexYOne N ↘ Spec (.of ℂ)) ?_
  simp [Spec.algebraMap]

/-- Every closed point of `Y₁(N)_ℂ` is `u₁(z)` for some `z ∈ ℍ`. -/
theorem exists_complexYOnePoint_apply_eq (hN : 4 ≤ N) {x : complexYOne N} (hx : IsClosed {x}) :
    ∃ z, complexYOnePoint hN z (closedPoint ℂ) = x := by
  let f : complexYOne N ⟶ Spec (.of ℂ) := complexYOne N ↘ Spec (.of ℂ)
  obtain ⟨z, hz⟩ := exists_complexYOnePoint_eq hN (pointOfClosedPoint_comp f x hx)
  exact ⟨z, hz ▸ pointOfClosedPoint_apply f x hx _⟩

/-- The local ring of `Y₁(N)_ℂ` at `u₁(z)` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_complexYOnePoint (hN : 4 ≤ N) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    IsDiscreteValuationRing
      ((complexYOne N).presheaf.stalk (complexYOnePoint hN z (closedPoint ℂ))) := by
  have := isIntegral_complexYOne hN
  have := smoothOfRelativeDimension_one_complexYOne_over (N := N) (by omega)
  exact AlgebraicGeometry.isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension
    (complexYOne N ↘ Spec (.of ℂ)) (isClosed_singleton_complexYOnePoint hN z)

/-! ### Comparison of places and orders -/

/-- Under the identification of the rational functions on `Y₁(N)_ℂ` with the meromorphic functions
on `X₁(N)`, the place at the image of `z` corresponds to the place at the closed point `u₁(z)`. -/
theorem map_place_complexYOneFunctionFieldEquiv (hN : 4 ≤ N) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    haveI := isDiscreteValuationRing_stalk_complexYOnePoint hN z
    haveI : NeZero N := ⟨by omega⟩
    (place (ofQuotient (Quotient.mk _ z))).map (complexYOneFunctionFieldEquiv hN).symm =
      (complexYOne N).toPlace (k := ℂ) (complexYOnePoint hN z (closedPoint ℂ)) := by
  have := isIntegral_complexYOne hN
  have := isDiscreteValuationRing_stalk_complexYOnePoint hN z
  have : NeZero N := ⟨by omega⟩
  refine (Place.eq_of_integers_le fun f hf ↦ ?_).symm
  obtain ⟨a, rfl⟩ := ((complexYOne N).mem_toPlace_integers_iff_exists_stalk (k := ℂ) _ f).1 hf
  obtain ⟨U, hU, t, rfl⟩ := (complexYOne N).presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [Place.mem_integers_map_iff, AlgEquiv.symm_symm, mem_integers_place_iff,
    (complexYOne N).algebraMap_germ_eq_germToFunctionField hU,
    complexYOneFunctionFieldEquiv_germToFunctionField_apply hN t hU]
  exact OnePoint.coe_ne_infty _

/-- **The algebraic and analytic orders are equal.** The order at the image of `z` in `X₁(N)` of the
meromorphic function corresponding to a nonzero rational function `f` on `Y₁(N)_ℂ` is the order of
vanishing of `f` at the closed point `u₁(z) = (E_z, 1 / N)`. -/
theorem order_complexYOneFunctionFieldEquiv (hN : 4 ≤ N) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    ∀ {f : (complexYOne N).functionField}, f ≠ 0 →
      order (ofQuotient (Quotient.mk _ z)) (complexYOneFunctionFieldEquiv hN f) =
        ((complexYOne N).ord f (complexYOnePoint hN z (closedPoint ℂ)) : WithTop ℤ) := by
  have := isIntegral_complexYOne hN
  intro f hf
  have := isDiscreteValuationRing_stalk_complexYOnePoint hN z
  have : NeZero N := ⟨by omega⟩
  rw [← coe_ord_place _ ((map_ne_zero _).2 hf),
    ← AlgebraicGeometry.CodimensionOnePoint.toPlace_ord (k := ℂ)
      ⟨_, Scheme.coheight_eq_one_of_isDiscreteValuationRing⟩ f,
    ← map_place_complexYOneFunctionFieldEquiv, Place.ord_map, AlgEquiv.symm_symm]

/-! ### Regularity -/

/-- A rational function on `Y₁(N)_ℂ` lies in the local ring at `u₁(z)` exactly when the
corresponding meromorphic function on `X₁(N)` has no pole at the image of `z`. -/
theorem exists_algebraMap_stalk_complexYOnePoint_eq_iff (hN : 4 ≤ N) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    ∀ {f : (complexYOne N).functionField},
      (∃ a : (complexYOne N).presheaf.stalk (complexYOnePoint hN z (closedPoint ℂ)),
        algebraMap _ (complexYOne N).functionField a = f) ↔
        complexYOneFunctionFieldEquiv hN f (ofQuotient (Quotient.mk _ z)) ≠ ∞ := by
  have := isIntegral_complexYOne hN
  intro f
  have := isDiscreteValuationRing_stalk_complexYOnePoint hN z
  have : NeZero N := ⟨by omega⟩
  rw [← (complexYOne N).mem_toPlace_integers_iff_exists_stalk (k := ℂ),
    ← map_place_complexYOneFunctionFieldEquiv, Place.mem_integers_map_iff, AlgEquiv.symm_symm,
    mem_integers_place_iff]

/-- A rational function on `Y₁(N)_ℂ` is regular on a nonempty open subset `U` exactly when the
corresponding meromorphic function on `X₁(N)` has no pole at the image of any `z ∈ ℍ` with
`u₁(z) ∈ U`. -/
theorem exists_germToFunctionField_eq_iff_forall_ne_infty (hN : 4 ≤ N) (U : (complexYOne N).Opens)
    [Nonempty U] :
    haveI := isIntegral_complexYOne hN
    ∀ {f : (complexYOne N).functionField},
      (∃ t : Γ(complexYOne N, U), (complexYOne N).germToFunctionField U t = f) ↔
        ∀ z, complexYOnePoint hN z (closedPoint ℂ) ∈ U →
          complexYOneFunctionFieldEquiv hN f (ofQuotient (Quotient.mk _ z)) ≠ ∞ := by
  have := isIntegral_complexYOne hN
  intro f
  constructor
  · rintro ⟨t, rfl⟩ z hz
    rw [complexYOneFunctionFieldEquiv_germToFunctionField_apply hN t hz]
    exact OnePoint.coe_ne_infty _
  · intro h
    have := LocallyOfFiniteType.jacobsonSpace (complexYOne N ↘ Spec (.of ℂ))
    refine AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_isClosed_singleton
      fun x hxU hx ↦ ?_
    obtain ⟨z, rfl⟩ := exists_complexYOnePoint_apply_eq hN hx
    exact (exists_algebraMap_stalk_complexYOnePoint_eq_iff hN z).2 (h z hxU)

end TauCeti
