/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Weight spaces of character twists

A vector transforms by a unit-valued character precisely when it is fixed
after twisting by the inverse character. We compare the submodules directly
because a character twist keeps the same underlying module.
-/

public section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The χ-weight space is the weight space for the trivial character, that is, the
fixed vectors, after twisting by the inverse character χ⁻¹. -/
theorem weightSpace_coe_eq_weightSpace_charTwist_inv (ρ : Representation k G V) (χ : G →* kˣ) :
    ρ.weightSpace ((Units.coeHom k).comp χ) = (ρ.charTwist χ⁻¹).weightSpace 1 := by
  ext x
  rw [mem_weightSpace, mem_weightSpace]
  refine forall_congr' fun g ↦ ?_
  rw [charTwist_apply_apply, inv_apply, one_apply, one_smul, MonoidHom.comp_apply,
    Units.coeHom_apply, ← Units.smul_def, ← Units.smul_def, inv_smul_eq_iff]

end Representation
