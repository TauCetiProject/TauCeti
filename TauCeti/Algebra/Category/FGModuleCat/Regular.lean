/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.End

/-!
# The regular left module

The endomorphism ring is the opposite ring, with multiplication acting on the right.
-/

public section

open CategoryTheory MulOpposite

universe u

namespace FGModuleCat

/-- Right multiplication on the regular left module. -/
noncomputable def regularEnd (D : Type u) [Ring D] : Dᵐᵒᵖ ≃+* End (of D D) :=
  (RingEquiv.moduleEndSelf D).trans (FGModuleCat.endRingEquiv (of D D)).symm

@[simp]
theorem regularEnd_apply {D : Type u} [Ring D] (a x : D) :
    (regularEnd D (op a)).asHom.hom.hom x = x * a := by
  rw [regularEnd, RingEquiv.trans_apply, FGModuleCat.endRingEquiv_symm_apply]
  rfl

end FGModuleCat
