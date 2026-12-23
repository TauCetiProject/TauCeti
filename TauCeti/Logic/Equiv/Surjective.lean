/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Defs

/-!
# The equivalence between the targets of two surjections with the same fibres

Two surjections `f : α → β` and `g : α → γ` that identify the same pairs of points of `α` have
the same target up to the bijection `Function.Surjective.equivOfEqIffEq`, which carries `f x` to
`g x`. It compares two quotients of one type, given by their projections, without unfolding them.
-/

public section

namespace Function.Surjective

variable {α β γ : Sort*} {f : α → β} {g : α → γ}

/-- The equivalence between the targets of two surjections that identify the same pairs of
points. It sends `f x` to `g x`. -/
noncomputable def equivOfEqIffEq (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : β ≃ γ where
  toFun b := g (surjInv hf b)
  invFun c := f (surjInv hg c)
  left_inv b := ((h _ _).2 (surjInv_eq hg _)).trans (surjInv_eq hf b)
  right_inv c := ((h _ _).1 (surjInv_eq hf _)).trans (surjInv_eq hg c)

variable (hf : Surjective f) (hg : Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y)

/-- The equivalence between the targets of `f` and `g` sends `f x` to `g x`. -/
@[simp]
theorem equivOfEqIffEq_apply (x : α) : hf.equivOfEqIffEq hg h (f x) = g x :=
  (h _ _).1 (surjInv_eq hf (f x))

/-- The inverse equivalence is the one with the two surjections exchanged. -/
@[simp]
theorem equivOfEqIffEq_symm :
    (hf.equivOfEqIffEq hg h).symm = hg.equivOfEqIffEq hf fun x y ↦ (h x y).symm := by
  ext z
  obtain ⟨x, rfl⟩ := hg z
  rw [Equiv.symm_apply_eq, equivOfEqIffEq_apply, equivOfEqIffEq_apply]

end Function.Surjective
