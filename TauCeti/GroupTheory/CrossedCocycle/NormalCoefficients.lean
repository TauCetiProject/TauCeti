/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.GroupTheory.CrossedCocycle.Basic

import Mathlib.Tactic.Group

/-!
# Homomorphisms with the same image modulo a normal subgroup

Let `E` be a group, `K` a normal subgroup of `E` and `φ : Γ →* E` a homomorphism from a monoid.
The homomorphisms `ψ : Γ →* E` with the same composite with `E → E ⧸ K` as `φ` are exactly the
homomorphisms with `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`. Such a `ψ` is the same as a crossed cocycle
`γ ↦ ψ γ * (φ γ)⁻¹` of `Γ` with values in `K`, for the action of `Γ` on `K` by conjugation through
`φ`. This describes the lifts of a fixed map `Γ → E ⧸ K` to homomorphisms into `E` in terms of
crossed cocycles. For `Γ` a quotient of a bigger group, `E` an extension and `φ` a section, it
separates the sections of the extension that give the same map to `E ⧸ K`.

## Main definitions

* `TauCeti.CrossedCocycle.ratioEquiv`: crossed cocycles for conjugation through `φ` with values
  in `K` are the homomorphisms `ψ : Γ →* E` that agree with `φ` modulo `K`.

## Main results

* `TauCeti.comp_mk'_eq_comp_mk'_iff`: two homomorphisms agree modulo a normal subgroup `K` exactly
  when `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`.
* `TauCeti.CrossedCocycle.coe_ratioEquiv_apply` and
  `TauCeti.CrossedCocycle.coe_ratioEquiv_symm_apply`: the two directions of `ratioEquiv`.
* `TauCeti.CrossedCocycle.ratioEquiv_one`: the unit crossed cocycle corresponds to `φ` itself.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, §I.5.
-/

public section

namespace TauCeti

variable {Γ E : Type*} [Monoid Γ] [Group E] (K : Subgroup E) [K.Normal]

/-- Two homomorphisms `ψ, φ : Γ →* E` have the same composite with the quotient map `E → E ⧸ K`
exactly when `ψ γ * (φ γ)⁻¹ ∈ K` for all `γ`. -/
theorem comp_mk'_eq_comp_mk'_iff {φ ψ : Γ →* E} :
    (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ ↔ ∀ γ, ψ γ * (φ γ)⁻¹ ∈ K := by
  simp only [DFunLike.ext_iff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

namespace CrossedCocycle

variable (φ : Γ →* E)

/-- The homomorphisms `ψ : Γ →* E` that agree with `φ` modulo the normal subgroup `K` are
equivalent to the crossed cocycles of `Γ` with values in `K` for the action by conjugation through
`φ`. A crossed cocycle `c` gives `γ ↦ c γ * φ γ`, and `ψ` gives `γ ↦ ψ γ * (φ γ)⁻¹`. -/
def ratioEquiv :
    CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ) ≃
      {ψ : Γ →* E // (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ} where
  toFun c :=
    ⟨MonoidHom.mk' (fun γ ↦ ((c γ : K) : E) * φ γ) fun γ δ ↦ by
        simp only [c.apply_mul, Subgroup.coe_mul, map_mul, MonoidHom.comp_apply,
          MulAut.conjNormal_apply]
        group,
      (comp_mk'_eq_comp_mk'_iff K).2 fun γ ↦ by simp⟩
  invFun s :=
    ⟨fun γ ↦ ⟨s.val γ * (φ γ)⁻¹, (comp_mk'_eq_comp_mk'_iff K).1 s.property γ⟩, fun γ δ ↦
      Subtype.ext <| by
        simp only [Subgroup.coe_mul, map_mul, MonoidHom.comp_apply,
          MulAut.conjNormal_apply, mul_inv_rev]
        group⟩
  left_inv c := ext fun γ ↦ Subtype.ext (mul_inv_cancel_right _ _)
  right_inv s := Subtype.ext (MonoidHom.ext fun γ ↦ inv_mul_cancel_right _ _)

/-- The homomorphism attached to a crossed cocycle `c` is `γ ↦ c γ * φ γ`. -/
@[simp]
theorem coe_ratioEquiv_apply
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ)) (γ : Γ) :
    (ratioEquiv K φ c).val γ = ((c γ : K) : E) * φ γ :=
  (rfl)

/-- The crossed cocycle attached to a homomorphism `ψ` that agrees with `φ` modulo `K` is
`γ ↦ ψ γ * (φ γ)⁻¹`. -/
@[simp]
theorem coe_ratioEquiv_symm_apply
    (ψ : {ψ : Γ →* E // (QuotientGroup.mk' K).comp ψ = (QuotientGroup.mk' K).comp φ}) (γ : Γ) :
    ((((ratioEquiv K φ).symm ψ) γ : K) : E) = ψ.val γ * (φ γ)⁻¹ :=
  (rfl)

/-- The unit crossed cocycle corresponds to `φ` itself. -/
@[simp]
theorem ratioEquiv_one : (ratioEquiv K φ 1).val = φ :=
  MonoidHom.ext fun γ ↦ by
    rw [coe_ratioEquiv_apply, one_apply, Subgroup.coe_one, one_mul]

end CrossedCocycle

end TauCeti
