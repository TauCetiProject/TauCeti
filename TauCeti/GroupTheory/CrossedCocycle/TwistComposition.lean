/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# Composition of twists of a semidirect product

The inverse of `divEquiv` combines a crossed cocycle `c` and a crossed cocycle `c'` for the
twisted action. Twisting the action twice is twisting by this combined cocycle. The corresponding
isomorphisms compose by `TauCeti.CrossedCocycle.semidirectProductTwistEquiv_divEquiv_symm`.
-/

public section

namespace TauCeti.CrossedCocycle

open SemidirectProduct

variable {Γ H : Type*} [Group H]

/-! ### The twisted action -/

section Monoid

variable [Monoid Γ] {α : Γ →* MulAut H}

/-- Twisting by the unit crossed cocycle of the twisted action gives back `c`. -/
@[simp]
theorem divEquiv_symm_one (c : CrossedCocycle α) : c.divEquiv.symm 1 = c :=
  ext fun γ ↦ by simp

/-- Twisting by `c` and then by `c'` is twisting once by the product `c.divEquiv.symm c'`. -/
@[simp]
theorem twistAction_divEquiv_symm (c : CrossedCocycle α) (c' : CrossedCocycle c.twistAction) :
    (c.divEquiv.symm c').twistAction = c'.twistAction :=
  MonoidHom.ext fun γ ↦ MulEquiv.ext fun x ↦ by simp [mul_assoc]

end Monoid

section Group

variable [Group Γ] {α : Γ →* MulAut H}

/-- Twisting the semidirect product by `c` and then by `c'` is the same as twisting it once by
the product `c.divEquiv.symm c'`. -/
theorem semidirectProductTwistEquiv_divEquiv_symm (c : CrossedCocycle α)
    (c' : CrossedCocycle c.twistAction) {ψ : Γ →* MulAut H} (hψ : ∀ γ, ψ γ = c'.twistAction γ) :
    (c.divEquiv.symm c').semidirectProductTwistEquiv (ψ := ψ)
        (fun γ ↦ (hψ γ).trans (DFunLike.congr_fun (twistAction_divEquiv_symm c c').symm γ)) =
      (c.semidirectProductTwistEquiv (ψ := c.twistAction) fun _ ↦ rfl).trans
        (c'.semidirectProductTwistEquiv hψ) := by
  refine MulEquiv.ext fun x ↦ ?_
  ext <;> simp [mul_assoc]

end Group

end TauCeti.CrossedCocycle
