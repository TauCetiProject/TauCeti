/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm.WeakForm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.XOne.FunctionField.Order
public import TauCeti.NumberTheory.ModularForms.MeromorphicForm.FunctionField
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One

/-!
# Meromorphic modular forms for `Γ₁(N)` and rational functions on `Y₁(N)_ℂ`

Let `N ≥ 4`. The universal elliptic curve over `Y₁(N)_ℂ` has the Tate normal form
`Y² + aXY + bY = X³ + bX²`, whose differential `ω = dX / (2Y + aX + b)` trivialises the line bundle
of invariant differentials. So a rational section of its `k`-th power is `φ ω ^ k` for a unique
rational function `φ` on `Y₁(N)_ℂ`. On the curve `E_z = ℂ / (ℤ z + ℤ)` with the point `1 / N`, the
differential `ω` is `u(z) dv`, for `v` the coordinate on `ℂ` and `u(z)` the scale of the change of
variables to the Tate normal form. This `u` is a weak form of weight `1` for `Γ₁(N)` without zeros
on `ℍ`.

This file shows that `φ ↦ φ(u₁(z)) u(z) ^ k`, where `u₁(z) = (E_z, 1 / N)`, is an isomorphism from
the rational functions on `Y₁(N)_ℂ` to the meromorphic modular forms of weight `k` for `Γ₁(N)`. The
order of the form at `z` equals the order of vanishing of `φ` at the closed point `u₁(z)`, and the
form is holomorphic on `ℍ` exactly when `φ` is a regular function. The statements are about the
function `φ`; the line bundle itself does not appear in them.

## Main definitions

* `TauCeti.complexYOneMeromorphicFormsEquiv`: the isomorphism `φ ↦ φ(u₁(z)) u(z) ^ k`.

## Main results

* `TauCeti.complexYOneFunctionFieldEquiv_complexYOneMeromorphicFormsEquiv_symm`: its inverse, in
  terms of meromorphic functions on `X₁(N)`.
* `TauCeti.finitePart_complexYOneMeromorphicFormsEquiv_germToFunctionField`: its values on the
  functions which are regular at `u₁(z)`.
* `TauCeti.order_complexYOneMeromorphicFormsEquiv`: **the analytic order at `z` is the algebraic
  order at `u₁(z)`**.
* `TauCeti.isWeakForm_finitePart_complexYOneMeromorphicFormsEquiv_iff`: the form is a weak form
  exactly when the rational function is regular.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in Modular Functions of One
  Variable III, Lecture Notes in Mathematics 350, Springer, 1973, 69–190, Chapter 1 and Appendix 1.
-/

public section

open AlgebraicGeometry CongruenceSubgroup OnePoint UpperHalfPlane IsLocalRing
open Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-- **Meromorphic modular forms for `Γ₁(N)` are algebraic.** For `N ≥ 4`, the isomorphism from the
rational functions on `Y₁(N)_ℂ` to the meromorphic modular forms of weight `k` for `Γ₁(N)` sending
`φ` to `z ↦ φ(u₁(z)) u(z) ^ k`. Here `u₁(z) = (E_z, 1 / N)`, and `u(z)` is the scale of the change
of variables from `E_z` to its Tate normal form. -/
noncomputable def complexYOneMeromorphicFormsEquiv (hN : 4 ≤ N) (k : ℤ) :
    haveI := isIntegral_complexYOne hN
    (complexYOne N).functionField ≃ₗ[ℂ] meromorphicForms (Gamma1 N) k :=
  haveI := isIntegral_complexYOne hN
  haveI : NeZero N := ⟨by omega⟩
  (complexYOneFunctionFieldEquiv hN).toLinearEquiv.trans
    (meromorphicFormsEquiv
      (isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow
        k).ofMDifferentiable_mem_meromorphicForms
      (ofMDifferentiable_ne_zero _
        (zpow_ne_zero k (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN UpperHalfPlane.I))))

/-- The form attached to a rational function `φ` is the product of `u ^ k` and the meromorphic
function on `X₁(N)` corresponding to `φ`. -/
theorem complexYOneMeromorphicFormsEquiv_apply (hN : 4 ≤ N) (k : ℤ) :
    haveI := isIntegral_complexYOne hN
    haveI : NeZero N := ⟨by omega⟩
    ∀ φ : (complexYOne N).functionField, complexYOneMeromorphicFormsEquiv hN k φ =
      meromorphicFormsEquiv
        (isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow
          k).ofMDifferentiable_mem_meromorphicForms
        (ofMDifferentiable_ne_zero _ (zpow_ne_zero k
          (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN UpperHalfPlane.I)))
        (complexYOneFunctionFieldEquiv hN φ) :=
  fun _ ↦ (rfl)

/-- For `N ≥ 4` the scale `u` has no zeros on `ℍ`, so `u ^ k` has order `0` everywhere. -/
private theorem order_tateNormalFormScale_zpow (hN : 4 ≤ N) (k : ℤ) (z : ℍ) :
    order z (ofMDifferentiable (isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow
      (N := N) k).mdifferentiable) = 0 :=
  (order_ofMDifferentiable_eq_zero_iff _).2
    (zpow_ne_zero k (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN z))

/-- The meromorphic function on `X₁(N)` corresponding to the rational function attached to a form
`F` is the one attached to `F` by dividing by `u ^ k`. By
`TauCeti.comap_meromorphicFormsEquiv_symm`, its pullback to `ℍ` is `F / u ^ k`. -/
theorem complexYOneFunctionFieldEquiv_complexYOneMeromorphicFormsEquiv_symm (hN : 4 ≤ N) (k : ℤ) :
    haveI := isIntegral_complexYOne hN
    haveI : NeZero N := ⟨by omega⟩
    ∀ F : meromorphicForms (Gamma1 N) k,
      complexYOneFunctionFieldEquiv hN ((complexYOneMeromorphicFormsEquiv hN k).symm F) =
        (meromorphicFormsEquiv
          (isWeakForm_tateNormalFormScale_pointedWeierstrassCurve_zpow
            k).ofMDifferentiable_mem_meromorphicForms
          (ofMDifferentiable_ne_zero _ (zpow_ne_zero k
            (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN UpperHalfPlane.I)))).symm
          F := by
  have := isIntegral_complexYOne hN
  have : NeZero N := ⟨by omega⟩
  intro F
  rw [LinearEquiv.eq_symm_apply, ← complexYOneMeromorphicFormsEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- The finite part at `z` of the form attached to a rational function `φ` is the finite part at the
image of `z` of the meromorphic function on `X₁(N)` corresponding to `φ`, times `u(z) ^ k`. -/
@[simp]
theorem finitePart_complexYOneMeromorphicFormsEquiv (hN : 4 ≤ N) (k : ℤ) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    ∀ φ : (complexYOne N).functionField,
      (complexYOneMeromorphicFormsEquiv hN k φ : MeromorphicFunction ℍ).finitePart z =
        (complexYOneFunctionFieldEquiv hN φ).finitePart (ofQuotient (Quotient.mk _ z)) *
          (z.pointedWeierstrassCurve N).tateNormalFormScale ^ k := by
  have := isIntegral_complexYOne hN
  intro φ
  have : NeZero N := ⟨by omega⟩
  rw [complexYOneMeromorphicFormsEquiv_apply, finitePart_meromorphicFormsEquiv _ _ _
    (order_tateNormalFormScale_zpow hN k z), finitePart_ofMDifferentiable]

/-- **Values.** Let `t` be a regular function on an open subset `U` of `Y₁(N)_ℂ` and `z ∈ ℍ` with
`u₁(z) ∈ U`. The form of weight `k` attached to `t` takes the value `t(u₁(z)) u(z) ^ k` at `z`. -/
theorem finitePart_complexYOneMeromorphicFormsEquiv_germToFunctionField (hN : 4 ≤ N) (k : ℤ)
    {U : (complexYOne N).Opens} [Nonempty U] (t : Γ(complexYOne N, U)) {z : ℍ}
    (hz : complexYOnePoint hN z (closedPoint ℂ) ∈ U) :
    haveI := isIntegral_complexYOne hN
    (complexYOneMeromorphicFormsEquiv hN k ((complexYOne N).germToFunctionField U t) :
      MeromorphicFunction ℍ).finitePart z =
        (complexYOnePoint hN z).sectionValue t *
          (z.pointedWeierstrassCurve N).tateNormalFormScale ^ k := by
  have := isIntegral_complexYOne hN
  rw [finitePart_complexYOneMeromorphicFormsEquiv,
    finitePart_of_eq_coe (complexYOneFunctionFieldEquiv_germToFunctionField_apply hN t hz)]

/-- The form attached to `φ` has a pole at `z` exactly when the meromorphic function on `X₁(N)`
corresponding to `φ` has one at the image of `z`. -/
@[simp]
theorem complexYOneMeromorphicFormsEquiv_apply_eq_infty_iff (hN : 4 ≤ N) (k : ℤ) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    ∀ {φ : (complexYOne N).functionField},
      (complexYOneMeromorphicFormsEquiv hN k φ : MeromorphicFunction ℍ) z = ∞ ↔
        complexYOneFunctionFieldEquiv hN φ (ofQuotient (Quotient.mk _ z)) = ∞ := by
  have := isIntegral_complexYOne hN
  intro φ
  have : NeZero N := ⟨by omega⟩
  rw [complexYOneMeromorphicFormsEquiv_apply, meromorphicFormsEquiv_apply_eq_infty_iff _ _
    (order_tateNormalFormScale_zpow hN k z)]

/-- **The analytic order equals the algebraic order.** For a nonzero rational function `φ` on
`Y₁(N)_ℂ`, the order at `z ∈ ℍ` of the meromorphic modular form `φ(u₁(z)) u(z) ^ k` is the order of
vanishing of `φ` at the closed point `u₁(z) = (E_z, 1 / N)`. -/
theorem order_complexYOneMeromorphicFormsEquiv (hN : 4 ≤ N) (k : ℤ) (z : ℍ) :
    haveI := isIntegral_complexYOne hN
    ∀ {φ : (complexYOne N).functionField}, φ ≠ 0 →
      order z (complexYOneMeromorphicFormsEquiv hN k φ : MeromorphicFunction ℍ) =
        ((complexYOne N).ord φ (complexYOnePoint hN z (closedPoint ℂ)) : WithTop ℤ) := by
  have := isIntegral_complexYOne hN
  intro φ hφ
  have : NeZero N := ⟨by omega⟩
  rw [complexYOneMeromorphicFormsEquiv_apply, order_meromorphicFormsEquiv,
    order_tateNormalFormScale_zpow hN, add_zero, stabilizer_Gamma1_map_eq_bot hN,
    Subgroup.card_bot, Nat.cast_one, one_mul,
    order_complexYOneFunctionFieldEquiv hN z hφ]

/-- The meromorphic modular form of weight `k` attached to a rational function `φ` on `Y₁(N)_ℂ` is
a weak form, that is, it has no poles on `ℍ`, exactly when `φ` is a regular function. -/
theorem isWeakForm_finitePart_complexYOneMeromorphicFormsEquiv_iff (hN : 4 ≤ N) (k : ℤ) :
    haveI := isIntegral_complexYOne hN
    haveI : Nonempty (⊤ : (complexYOne N).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    ∀ {φ : (complexYOne N).functionField},
      IsWeakForm (Gamma1 N) k
          (complexYOneMeromorphicFormsEquiv hN k φ : MeromorphicFunction ℍ).finitePart ↔
        ∃ t : Γ(complexYOne N, ⊤), (complexYOne N).germToFunctionField ⊤ t = φ := by
  have := isIntegral_complexYOne hN
  have : Nonempty (⊤ : (complexYOne N).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  intro φ
  rw [isWeakForm_finitePart_iff_of_mem_meromorphicForms (Subtype.property _),
    exists_germToFunctionField_complexYOne_eq_iff_forall_ne_infty hN]
  simp

end TauCeti
