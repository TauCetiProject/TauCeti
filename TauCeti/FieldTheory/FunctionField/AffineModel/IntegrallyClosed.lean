/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure.Basic
public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrally closed models finite over `k[x]`

Let `F / k` be an algebraic function field and `A` an integrally closed domain with fraction field
`F`, given abstractly as a `k`-algebra with an algebra map to `F`, such as the coordinate ring of a
normal affine curve with function field `F`. If `A` is integral over `k[x]` for some `x ∈ A`, then
`A` is the integral closure of `k[x]` in `F`, so its image in `F` is the holomorphy ring
`R_x` of the places at which `x` is regular
(`TauCeti.restrictScalars_integralClosure_adjoin_eq_holomorphyRing`).

This identifies `A` with the finite chart of the projective model of `F` built from `x`, and so
places the affine curve `Spec A` inside the projective model of its function field. When `A` is
given as an algebra integral over `k[X]`, the integrality hypothesis for the image of `X` is found
by instance search (`TauCeti.isIntegral_adjoin_algebraMap_X`).

## Main results

* `TauCeti.range_toAlgHom_eq_holomorphyRing`: the image of `A` in `F` is the holomorphy ring of the
  places at which `x` is regular.
* `TauCeti.algEquivHolomorphyRing`: the resulting `k`-algebra isomorphism of `A` with that
  holomorphy ring.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.2.
-/

public section

namespace TauCeti

variable {k F A : Type*} [Field k] [Field F] [Algebra k F] [CommRing A] [Algebra k A]
  [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] [IsIntegrallyClosed A]

/-- **An integrally closed model integral over `k[x]` is `R_x`**: if `A` is an integrally closed
domain with fraction field `F` and `A` is integral over `k[x]` for some `x ∈ A`, then the image of
`A` in `F` is the holomorphy ring of the places at which `x` is regular. Both rings are the
integral closure of `k[x]` in `F`. -/
theorem range_toAlgHom_eq_holomorphyRing (hF : IsFunctionField k F) (x : A)
    [Algebra.IsIntegral (Algebra.adjoin k {x}) A] :
    (IsScalarTower.toAlgHom k A F).range =
      holomorphyRing {P : Place k F | algebraMap A F x ∈ P.integers} := by
  let R := Algebra.adjoin k {x}
  let f := IsScalarTower.toAlgHom k A F
  have : IsIntegralClosure A R F := .of_isIntegrallyClosed A R F
  have hR : R.map f = Algebra.adjoin k {algebraMap A F x} := AlgHom.map_adjoin_singleton f x
  ext z
  -- Integrality over `k[x] ⊆ A` and over its image `k[x] ⊆ F` agree, and the elements of `F`
  -- integral over `k[x]` are exactly those of `A`. The two algebra maps from `k[x]` to `F` agree
  -- since `Subalgebra.equivMapOfInjective` and `Subalgebra.equivOfEq` act as `f` on elements.
  rw [AlgHom.mem_range, ← restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF,
    Subalgebra.mem_restrictScalars, mem_integralClosure_iff,
    ← RingEquiv.isIntegral_iff ((Subalgebra.equivMapOfInjective R f
      (IsFractionRing.injective A F)).trans (Subalgebra.equivOfEq _ _ hR)).toRingEquiv
      (by ext; rfl) z,
    IsIntegralClosure.isIntegral_iff (A := A), IsScalarTower.coe_toAlgHom']

/-- **An integrally closed model integral over `k[x]` is isomorphic to `R_x`**: the isomorphism of
`A` with the holomorphy ring of the places at which `x` is regular, given by the inclusion of `A`
in its fraction field `F` (`TauCeti.range_toAlgHom_eq_holomorphyRing`). -/
noncomputable def algEquivHolomorphyRing (hF : IsFunctionField k F) (x : A)
    [Algebra.IsIntegral (Algebra.adjoin k {x}) A] :
    A ≃ₐ[k] holomorphyRing {P : Place k F | algebraMap A F x ∈ P.integers} :=
  (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k A F) (IsFractionRing.injective A F)).trans
    (Subalgebra.equivOfEq _ _ (range_toAlgHom_eq_holomorphyRing hF x))

/-- The isomorphism `TauCeti.algEquivHolomorphyRing` sends `a` to its image in `F`. -/
@[simp]
theorem coe_algEquivHolomorphyRing_apply (hF : IsFunctionField k F) (x : A)
    [Algebra.IsIntegral (Algebra.adjoin k {x}) A] (a : A) :
    (algEquivHolomorphyRing hF x a : F) = algebraMap A F a :=
  (rfl)

/-- The inverse of `TauCeti.algEquivHolomorphyRing` sends a function regular wherever `x` is to the
element of `A` with that image in `F`. -/
@[simp]
theorem algebraMap_algEquivHolomorphyRing_symm_apply (hF : IsFunctionField k F) (x : A)
    [Algebra.IsIntegral (Algebra.adjoin k {x}) A]
    (z : holomorphyRing {P : Place k F | algebraMap A F x ∈ P.integers}) :
    algebraMap A F ((algEquivHolomorphyRing hF x).symm z) = z := by
  rw [← coe_algEquivHolomorphyRing_apply hF x, AlgEquiv.apply_symm_apply]

end TauCeti
