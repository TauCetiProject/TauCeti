/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Normed.Group.Submodule

/-!
# Codomain restriction for functions at infinity

Restricting the codomain to a submodule preserves and reflects boundedness and vanishing
at infinity on the upper half-plane.
-/

public section

namespace Submodule

open scoped UpperHalfPlane

variable {R E : Type*}

section Boundedness

variable [Ring R] [SeminormedAddCommGroup E] [Module R E]

/-- Codomain restriction to a submodule preserves and reflects boundedness at infinity. -/
@[simp↓]
theorem isBoundedAtImInfty_codRestrict_iff (p : Submodule R E)
    {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    UpperHalfPlane.IsBoundedAtImInfty (Set.codRestrict F p hF) ↔
      UpperHalfPlane.IsBoundedAtImInfty F := by
  simp only [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  rw [← Asymptotics.isBigO_norm_left, ← Asymptotics.isBigO_norm_left (f' := F)]
  have hnorm : (fun τ ↦ ‖Set.codRestrict F p hF τ‖) = (fun τ ↦ ‖F τ‖) := by
    funext τ
    exact (Submodule.norm_coe (Set.codRestrict F p hF τ)).symm.trans
      (congrArg norm (Set.val_codRestrict_apply F p hF τ))
  rw [hnorm]

end Boundedness

section Vanishing

variable [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]

/-- Codomain restriction to a submodule preserves and reflects vanishing at infinity. -/
@[simp↓]
theorem isZeroAtImInfty_codRestrict_iff (p : Submodule R E)
    {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    UpperHalfPlane.IsZeroAtImInfty (Set.codRestrict F p hF) ↔
      UpperHalfPlane.IsZeroAtImInfty F := by
  simp only [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter]
  rw [tendsto_subtype_rng]
  simp only [Set.val_codRestrict_apply, Submodule.coe_zero]

end Vanishing

end Submodule
