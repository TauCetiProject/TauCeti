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
functions on `X_H`. If moreover `F₀` is a nonzero meromorphic modular form of weight `k` for `H`,
then the meromorphic modular forms of weight `k` are the functions `z ↦ Ψ (H z) F₀ z` for a unique
meromorphic function `Ψ` on `X_H`. The order of this form at `z` is the sum of the order of `F₀` at
`z` and of the order of `Ψ` at the orbit of `z` times the number of elements of the image of `H` in
`PSL₂(ℝ)` fixing `z`.

## Main definitions

* `TauCeti.meromorphicFormsEquiv`: the isomorphism `Ψ ↦ Ψ F₀` from the meromorphic
  functions on `X_H` to the meromorphic modular forms of weight `k`.

## Main results

* `TauCeti.mem_meromorphicForms_zero_iff`: the forms of weight `0` are the modular functions.
* `TauCeti.inv_mem_meromorphicForms`: the inverse of a form of weight `k` has weight `-k`.
* `TauCeti.comap_meromorphicFormsEquiv_symm`: the inverse isomorphism is `F ↦ F / F₀`.
* `TauCeti.order_meromorphicFormsEquiv`: the order of `Ψ F₀` at a point of `ℍ`.
-/

public noncomputable section

open Filter OnePoint UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {k : ℤ} {F F₀ : MeromorphicFunction ℍ}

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
    (fun γ ↦ (eventually_apply_smul_ne_infty_of_mem_meromorphicForms hF γ).mono
      fun _ ↦ F.mdifferentiableAt_finitePart)
    (fun γ ↦ by simpa only [ModularForm.SL_slash_zero] using (mem_meromorphicForms_iff.1 hF).2 γ)
  have hinv' := H.forall_mem_map_sl2zToPSL2R_apply_smul_eq_iff.2 hinv
  refine ⟨ofMeromorphic hm, eq_of_forall_apply_eq F.eventually_ne_infty fun τ hτ ↦ ?_⟩
  rw [Subgroup.compactifiedQuotientUpperHalfPlaneComap_apply, ofMeromorphic_apply_of_continuousAt _
    (continuousAt_descend hinv' (F.continuousAt_finitePart hτ)), descend_ofQuotient_mk hinv',
    coe_finitePart hτ]

/-- For `H` of finite index, the inverse of a meromorphic modular form of weight `k` is one of
weight `-k`. -/
theorem inv_mem_meromorphicForms (hF : F ∈ meromorphicForms H k) :
    F⁻¹ ∈ meromorphicForms H (-k) := by
  obtain rfl | hF₀ := eq_or_ne F 0
  · rw [inv_zero]
    exact zero_mem _
  -- `G = F ^ 12 D` has weight `0` for `D = Δ⁻ᵏ`, hence so does `G⁻¹`, and `F⁻¹ = F ^ 11 D G⁻¹`
  have hΔ := (isWeakForm_discriminant_zpow (-k)).mono (le_top : H ≤ ⊤)
  have hD := hΔ.ofMDifferentiable_mem_meromorphicForms
  have hD₀ : ofMDifferentiable hΔ.mdifferentiable ≠ 0 := ofMDifferentiable_ne_zero _
    (zpow_ne_zero (-k) (ModularForm.discriminant_ne_zero UpperHalfPlane.I))
  generalize ofMDifferentiable hΔ.mdifferentiable = D at hD hD₀
  have hG : F ^ 12 * D ∈ meromorphicForms H 0 := by
    have hw : (12 : ℕ) * k + 12 * -k = 0 := by push_cast; ring
    simpa only [hw] using mul_mem_meromorphicForms (pow_mem_meromorphicForms hF 12) hD
  have hG' : (F ^ 12 * D)⁻¹ ∈ meromorphicForms H 0 :=
    mem_meromorphicForms_zero_iff.2 (inv_mem (mem_meromorphicForms_zero_iff.1 hG))
  have hw : (11 : ℕ) * k + 12 * -k + 0 = -k := by push_cast; ring
  have hFD : F ^ 11 * D * (F ^ 12 * D)⁻¹ = F⁻¹ := by field_simp
  simpa only [hw, hFD] using
    mul_mem_meromorphicForms (mul_mem_meromorphicForms (pow_mem_meromorphicForms hF 11) hD) hG'

/-! ### Forms of weight `k` as multiples of one form -/

/-- For a nonzero meromorphic modular form `F₀` of weight `k` for `H`, multiplication by `F₀` is an
isomorphism from the meromorphic functions on `X_H` to the meromorphic modular forms of weight `k`
for `H`. -/
def meromorphicFormsEquiv (hF₀ : F₀ ∈ meromorphicForms H k) (h₀ : F₀ ≠ 0) :
    MeromorphicFunction X_H ≃ₗ[ℂ] meromorphicForms H k :=
  LinearEquiv.ofBijective
    (((LinearMap.mulRight ℂ F₀).comp (PullH).toLinearMap).codRestrict _ fun Ψ ↦ by
      simpa using mul_mem_meromorphicForms (comap_mem_meromorphicForms_zero Ψ) hF₀)
    ⟨fun Ψ Ψ' h ↦ (PullH).injective <| mul_right_cancel₀ h₀ (congrArg Subtype.val h),
      fun ⟨F, hF⟩ ↦ by
        have hF' := mul_mem_meromorphicForms hF (inv_mem_meromorphicForms hF₀)
        rw [add_neg_cancel, mem_meromorphicForms_zero_iff,
          Subgroup.mem_upperHalfPlaneModularFunctionField_iff] at hF'
        obtain ⟨Ψ, hΨ⟩ := hF'
        exact ⟨Ψ, Subtype.ext (by simp [hΨ, h₀])⟩⟩

variable (hF₀ : F₀ ∈ meromorphicForms H k) (h₀ : F₀ ≠ 0)

/-- The form attached to `Ψ` is the product of the pullback of `Ψ` to `ℍ` and `F₀`. -/
theorem coe_meromorphicFormsEquiv (Ψ : MeromorphicFunction X_H) :
    (meromorphicFormsEquiv hF₀ h₀ Ψ : MeromorphicFunction ℍ) = PullH Ψ * F₀ :=
  (rfl)

/-- The meromorphic function on `X_H` attached to a form `F` pulls back to `F / F₀` on `ℍ`. -/
theorem comap_meromorphicFormsEquiv_symm (F : meromorphicForms H k) :
    PullH ((meromorphicFormsEquiv hF₀ h₀).symm F) = F / F₀ := by
  rw [eq_div_iff h₀, ← coe_meromorphicFormsEquiv hF₀ h₀, LinearEquiv.apply_symm_apply]

/-- The order at `z` of the form attached to `Ψ` is the order of `Ψ` at the orbit of `z` times the
order of the stabilizer of `z`, plus the order of `F₀` at `z`. -/
theorem order_meromorphicFormsEquiv (Ψ : MeromorphicFunction X_H) (z : ℍ) :
    order z (meromorphicFormsEquiv hF₀ h₀ Ψ : MeromorphicFunction ℍ) =
      Nat.card (MulAction.stabilizer (H.map sl2zToPSL2R) z) *
        order (ofQuotient (Quotient.mk _ z)) Ψ + order z F₀ := by
  rw [coe_meromorphicFormsEquiv, AddValuation.map_mul,
    Subgroup.order_compactifiedQuotientUpperHalfPlaneComap]

/-- Where `F₀` has no zero and no pole, the form attached to `Ψ` has a pole at `z` exactly when `Ψ`
has one at the orbit of `z`. -/
@[simp]
theorem meromorphicFormsEquiv_apply_eq_infty_iff {Ψ : MeromorphicFunction X_H} {z : ℍ}
    (hz : order z F₀ = 0) :
    (meromorphicFormsEquiv hF₀ h₀ Ψ : MeromorphicFunction ℍ) z = ∞ ↔
      Ψ (ofQuotient (Quotient.mk _ z)) = ∞ := by
  rw [← order_neg_iff, coe_meromorphicFormsEquiv, AddValuation.map_mul, hz, add_zero, order_neg_iff,
    Subgroup.compactifiedQuotientUpperHalfPlaneComap_apply]

/-- Where `F₀` has no zero and no pole, the finite part at `z` of the form attached to `Ψ` is the
finite part of `Ψ` at the orbit of `z` times that of `F₀` at `z`. -/
@[simp]
theorem finitePart_meromorphicFormsEquiv (Ψ : MeromorphicFunction X_H) {z : ℍ}
    (hz : order z F₀ = 0) :
    (meromorphicFormsEquiv hF₀ h₀ Ψ : MeromorphicFunction ℍ).finitePart z =
      Ψ.finitePart (ofQuotient (Quotient.mk _ z)) * F₀.finitePart z := by
  by_cases h : Ψ (ofQuotient (Quotient.mk _ z)) = ∞
  · rw [finitePart_of_eq_infty h, zero_mul,
      finitePart_of_eq_infty ((meromorphicFormsEquiv_apply_eq_infty_iff hF₀ h₀ hz).2 h)]
  · rw [coe_meromorphicFormsEquiv, finitePart_of_eq_coe (mul_apply (f := PullH Ψ)
      (by rwa [Subgroup.compactifiedQuotientUpperHalfPlaneComap_apply])
      (order_eq_zero_iff.1 hz).2), Subgroup.finitePart_compactifiedQuotientUpperHalfPlaneComap,
      Function.comp_apply, Function.comp_apply]

end TauCeti
