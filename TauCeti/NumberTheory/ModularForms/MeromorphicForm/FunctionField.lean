/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Compactified
public import TauCeti.NumberTheory.ModularForms.MeromorphicForm.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic

/-!
# Meromorphic modular forms and the function field of `X_H`

Let `H` be a finite-index subgroup of `SL₂(ℤ)` and `X_H` its compactified modular curve. The
meromorphic modular forms of weight `0` for `H` are the pullbacks to `ℍ` of the meromorphic
functions on `X_H`. If moreover `u` is a weak form of weight `k` for `H` without zeros on `ℍ`, then
the meromorphic modular forms of weight `k` are the functions `z ↦ Ψ (H z) u z` for a unique
meromorphic function `Ψ` on `X_H`. The order of this form at `z` is the order of `Ψ` at the orbit
of `z` times the number of elements of the image of `H` in `PSL₂(ℝ)` fixing `z`.

## Main definitions

* `TauCeti.IsWeakForm.meromorphicFormsEquiv`: the isomorphism `Ψ ↦ Ψ u` from the meromorphic
  functions on `X_H` to the meromorphic modular forms of weight `k`.

## Main results

* `TauCeti.mem_meromorphicForms_zero_iff`: the forms of weight `0` are the modular functions.
* `TauCeti.IsWeakForm.comap_meromorphicFormsEquiv_symm`: the inverse isomorphism is `F ↦ F u⁻¹`.
* `TauCeti.IsWeakForm.order_meromorphicFormsEquiv`: the order of `Ψ u` at a point of `ℍ`.
-/

public noncomputable section

open Filter OnePoint UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {k : ℤ} {F : MeromorphicFunction ℍ} {u : ℍ → ℂ}

local notation "X_H" => Subgroup.CompactifiedQuotient (Subgroup.map sl2zToPSL2R H)
local notation "PullH" =>
  Subgroup.compactifiedQuotientUpperHalfPlaneComap (Subgroup.map sl2zToPSL2R H)

private theorem comap_mem_meromorphicForms_zero (Ψ : MeromorphicFunction X_H) :
    PullH Ψ ∈ meromorphicForms H 0 := by
  rw [mem_meromorphicForms_iff, Subgroup.finitePart_compactifiedQuotientUpperHalfPlaneComap]
  simp only [ModularForm.SL_slash_zero]
  exact ⟨fun γ hγ ↦ funext (finitePart_ofQuotient_mk_smul Ψ hγ),
    exists_isBigO_exp_finitePart_ofQuotient_mk_smul Ψ⟩

/-- **Meromorphic modular forms of weight zero are modular functions.** For `H` of finite index,
they are the pullbacks to `ℍ` of the meromorphic functions on the compactified modular curve
`X_H`. -/
theorem mem_meromorphicForms_zero_iff :
    F ∈ meromorphicForms H 0 ↔ F ∈ H.upperHalfPlaneModularFunctionField := by
  rw [Subgroup.mem_upperHalfPlaneModularFunctionField_iff]
  refine ⟨fun hF ↦ ?_, fun ⟨Ψ, hΨ⟩ ↦ hΨ ▸ comap_mem_meromorphicForms_zero Ψ⟩
  have hinv : ∀ γ ∈ H, ∀ τ : ℍ, F.finitePart (γ • τ) = F.finitePart τ := fun γ hγ τ ↦ by
    simpa using finitePart_smul_of_mem_meromorphicForms hF hγ τ
  have hm := H.meromorphicAt_descend F.meromorphicAt_finitePart hinv
    (fun γ ↦ (eventually_smul_ne_infty_of_mem_meromorphicForms hF γ).mono
      fun _ ↦ F.mdifferentiableAt_finitePart)
    (fun γ ↦ by simpa only [ModularForm.SL_slash_zero] using (mem_meromorphicForms_iff.1 hF).2 γ)
  have hinv' := H.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 hinv
  refine ⟨ofMeromorphic hm, eq_of_forall_apply_eq F.eventually_ne_infty fun τ hτ ↦ ?_⟩
  rw [Subgroup.compactifiedQuotientUpperHalfPlaneComap_apply, ofMeromorphic_apply_of_continuousAt _
    (continuousAt_descend hinv' (F.continuousAt_finitePart hτ)), descend_ofQuotient_mk hinv',
    coe_finitePart hτ]

/-- For a weak form `u` of weight `k` on `H` without zeros on `ℍ`, multiplication by `u` is an
isomorphism from the meromorphic functions on `X_H` to the meromorphic modular forms of weight `k`
for `H`. -/
def IsWeakForm.meromorphicFormsEquiv (hu : IsWeakForm H k u) (hu₀ : ∀ z, u z ≠ 0) :
    MeromorphicFunction X_H ≃ₗ[ℂ] meromorphicForms H k :=
  LinearEquiv.ofBijective
    (((LinearMap.mulRight ℂ (ofMDifferentiable hu.mdifferentiable)).comp
      (PullH).toLinearMap).codRestrict _ fun Ψ ↦ by
        simpa using mul_mem_meromorphicForms (comap_mem_meromorphicForms_zero Ψ)
          hu.ofMDifferentiable_mem_meromorphicForms)
    ⟨fun Ψ Ψ' h ↦ (PullH).injective <| mul_right_cancel₀
        (ofMDifferentiable_ne_zero hu.mdifferentiable (hu₀ UpperHalfPlane.I))
        (congrArg Subtype.val h),
      fun ⟨F, hF⟩ ↦ by
        have hF' := mul_mem_meromorphicForms hF (hu.inv hu₀).ofMDifferentiable_mem_meromorphicForms
        rw [add_neg_cancel, mem_meromorphicForms_zero_iff,
          Subgroup.mem_upperHalfPlaneModularFunctionField_iff] at hF'
        obtain ⟨Ψ, hΨ⟩ := hF'
        refine ⟨Ψ, Subtype.ext ?_⟩
        simp [hΨ, ofMDifferentiable_inv hu.mdifferentiable hu₀,
          ofMDifferentiable_ne_zero hu.mdifferentiable (hu₀ UpperHalfPlane.I)]⟩

variable (hu : IsWeakForm H k u) (hu₀ : ∀ z, u z ≠ 0)

/-- The form attached to `Ψ` is the product of the pullback of `Ψ` to `ℍ` and `u`. -/
theorem IsWeakForm.coe_meromorphicFormsEquiv (Ψ : MeromorphicFunction X_H) :
    (hu.meromorphicFormsEquiv hu₀ Ψ : MeromorphicFunction ℍ) =
      PullH Ψ * ofMDifferentiable hu.mdifferentiable :=
  (rfl)

/-- The meromorphic function on `X_H` attached to a form `F` pulls back to `F u⁻¹` on `ℍ`. -/
theorem IsWeakForm.comap_meromorphicFormsEquiv_symm (F : meromorphicForms H k) :
    PullH ((hu.meromorphicFormsEquiv hu₀).symm F) =
      F * ofMDifferentiable (hu.inv hu₀).mdifferentiable := by
  rw [ofMDifferentiable_inv hu.mdifferentiable hu₀, ← div_eq_mul_inv,
    eq_div_iff (ofMDifferentiable_ne_zero hu.mdifferentiable (hu₀ UpperHalfPlane.I)),
    ← hu.coe_meromorphicFormsEquiv hu₀, LinearEquiv.apply_symm_apply]

/-- The order at `z` of the form attached to `Ψ` is the order of `Ψ` at the orbit of `z` times the
order of the stabilizer of `z`. -/
theorem IsWeakForm.order_meromorphicFormsEquiv (Ψ : MeromorphicFunction X_H) (z : ℍ) :
    order z (hu.meromorphicFormsEquiv hu₀ Ψ : MeromorphicFunction ℍ) =
      Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) *
        order (ofQuotient (Quotient.mk _ z)) Ψ := by
  rw [coe_meromorphicFormsEquiv, AddValuation.map_mul,
    (order_ofMDifferentiable_eq_zero_iff hu.mdifferentiable).2 (hu₀ z), add_zero,
    Subgroup.order_compactifiedQuotientUpperHalfPlaneComap]

/-- The form attached to `Ψ` has a pole at `z` exactly when `Ψ` has one at the orbit of `z`. -/
@[simp]
theorem IsWeakForm.meromorphicFormsEquiv_apply_eq_infty_iff {Ψ : MeromorphicFunction X_H} {z : ℍ} :
    (hu.meromorphicFormsEquiv hu₀ Ψ : MeromorphicFunction ℍ) z = ∞ ↔
      Ψ (ofQuotient (Quotient.mk _ z)) = ∞ := by
  rw [← order_neg_iff, coe_meromorphicFormsEquiv, AddValuation.map_mul,
    (order_ofMDifferentiable_eq_zero_iff hu.mdifferentiable).2 (hu₀ z), add_zero, order_neg_iff,
    Subgroup.compactifiedQuotientUpperHalfPlaneComap_apply]

/-- The finite part at `z` of the form attached to `Ψ` is the finite part of `Ψ` at the orbit of `z`
times `u z`. -/
@[simp]
theorem IsWeakForm.finitePart_meromorphicFormsEquiv (Ψ : MeromorphicFunction X_H) (z : ℍ) :
    (hu.meromorphicFormsEquiv hu₀ Ψ : MeromorphicFunction ℍ).finitePart z =
      Ψ.finitePart (ofQuotient (Quotient.mk _ z)) * u z := by
  by_cases h : Ψ (ofQuotient (Quotient.mk _ z)) = ∞
  · rw [finitePart_of_eq_infty h, zero_mul,
      finitePart_of_eq_infty ((hu.meromorphicFormsEquiv_apply_eq_infty_iff hu₀).2 h)]
  · refine finitePart_of_eq_coe ?_
    rw [coe_meromorphicFormsEquiv]
    exact mul_apply_of_eq_coe (((H.map sl2zToPSL2R).compactifiedQuotientUpperHalfPlaneComap_apply
      Ψ z).trans (coe_finitePart h).symm) (ofMDifferentiable_apply hu.mdifferentiable z)

end TauCeti
