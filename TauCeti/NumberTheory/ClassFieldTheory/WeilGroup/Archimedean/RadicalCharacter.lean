/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Conj
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Real characters obtained from a Weil parameter

For a real Levi subgroup, a real cocharacter of the connected centre
gives an invariant character of the dual group. Extend this character
trivially across the acting group, compose with the parameter and pass
to the abelianization of the real Weil group.

We use the norm identification of this abelianization with the real
units. It sends `j` to `-1`. Inverting the reciprocity convention therefore
leaves the sign test unchanged.

## References

J. Adams and D. A. Vogan, Jr., *Contragredient representations and characterizing the
local Langlands correspondence*, [arXiv:1201.0496](https://arxiv.org/abs/1201.0496),
Proposition 4.6 and Definition 6.6. The pushforward here evaluates the radical character
in a single cocharacter direction.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

variable {N Γ A : Type*} [Group N] [Group Γ] [CommGroup A] {φ : Γ →* MulAut N}
  (r : WeilGroupReal →* N ⋊[φ] Γ) (χ : N →* A)
  (hχ : ∀ c x, χ (φ c x) = χ x)

private def extendInvariantCharacter : N ⋊[φ] Γ →* A :=
  SemidirectProduct.lift χ 1 fun c ↦
    MonoidHom.ext fun x ↦ by simpa using hχ c x

private theorem extendInvariantCharacter_apply (x : N ⋊[φ] Γ) :
    extendInvariantCharacter χ hχ x = χ x.left := by
  simp [extendInvariantCharacter]

/-- Push the parameter along an invariant character of the normal factor.
In the application to a real Levi, this computes the radical character
along the corresponding cocharacter of its connected centre. -/
def radicalCharacter : ℝˣ →* A :=
  (Group.Abelianization.lift ((extendInvariantCharacter χ hχ).comp r)).comp
    abelianizationEquiv.symm.toMonoidHom

/-- The value at the norm of `w` is `χ` of the normal component of `r w`. -/
@[simp]
theorem radicalCharacter_norm (w : WeilGroupReal) :
    radicalCharacter r χ hχ (norm w) = χ (r w).left := by
  simp [radicalCharacter, extendInvariantCharacter_apply]

/-- Since `j` has norm `-1`, the value at `-1` is `χ` of the normal component of `r j`. -/
@[simp]
theorem radicalCharacter_neg_one :
    radicalCharacter r χ hχ (-1) = χ (r j).left := by
  simpa only [norm_j] using radicalCharacter_norm r χ hχ j

/-- Continuity can be tested before passing to the abelianization. -/
theorem continuous_radicalCharacter_iff [TopologicalSpace A] :
    Continuous (radicalCharacter r χ hχ) ↔ Continuous fun w ↦ χ (r w).left := by
  rw [isQuotientMap_normHom.continuous_iff]
  simp only [Function.comp_def, normHom_apply, radicalCharacter_norm]

variable {r} {s : WeilGroupReal →* N ⋊[φ] Γ}

/-- For a single norm value only the conjugacy class of the corresponding
Weil element matters. -/
theorem radicalCharacter_norm_eq_of_isConj {w : WeilGroupReal} (h : IsConj (r w) (s w)) :
    radicalCharacter r χ hχ (norm w) = radicalCharacter s χ hχ (norm w) := by
  rw [radicalCharacter_norm, radicalCharacter_norm]
  simpa only [extendInvariantCharacter_apply] using
    isConj_iff_eq.mp ((extendInvariantCharacter χ hχ).map_isConj h)

/-- Pointwise conjugate parameters give the same real character. -/
theorem radicalCharacter_eq_of_isConj (h : ∀ w, IsConj (r w) (s w)) :
    radicalCharacter r χ hχ = radicalCharacter s χ hχ := by
  ext x
  obtain ⟨w, rfl⟩ := norm_surjective x
  exact radicalCharacter_norm_eq_of_isConj χ hχ (h w)

end TauCeti.ClassFieldTheory.WeilGroupReal
