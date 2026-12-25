/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction

/-!
# The dual action on a based root pairing

The action on the root datum of a pinned dual group preserves the dual
base. Given a monoid action preserving the original base, `dualAction`
constructs the corresponding action on the dual base. Forgetting the
base recovers `RootPairing.dualGaloisAction` by `subtype_comp_dualAction`.

Dualization commutes with restriction along a homomorphism. Applying it
twice recovers the original action, so the dual action is trivial exactly
when the original one is.

See K. Buzzard and T. Gee, *The conjectural connections between automorphic
representations and Galois representations*, §2.1 (arXiv:1009.0785).
-/

public section

noncomputable section

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base) [Monoid Γ] (a : Γ →* b.basedAut)

/-- The action on the dual based root pairing. -/
def dualAction : Γ →* b.flip.basedAut :=
  b.basedAutFlip.toMonoidHom.comp a

@[simp]
theorem dualAction_apply (g : Γ) : b.dualAction a g = b.basedAutFlip (a g) :=
  (rfl)

/-- Forgetting the base gives the dual action on the underlying root pairing. -/
theorem subtype_comp_dualAction :
    b.flip.basedAut.subtype.comp (b.dualAction a) =
      dualGaloisAction (b.basedAut.subtype.comp a) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, dualAction_apply,
    coe_basedAutFlip_apply, dualGaloisAction_apply]

/-- Dualization commutes with restriction or inflation of the acting monoid. -/
@[simp]
theorem dualAction_comp {Δ : Type*} [Monoid Δ] (f : Δ →* Γ) :
    b.dualAction (a.comp f) = (b.dualAction a).comp f := (rfl)

/-- Dualizing the trivial based action gives the trivial action on the dual base. -/
@[simp]
theorem dualAction_one : b.dualAction (1 : Γ →* b.basedAut) = 1 :=
  MonoidHom.comp_one _

/-- Dualizing twice recovers the original based action. -/
@[simp]
theorem dualAction_dualAction : b.flip.dualAction (b.dualAction a) = a := by
  refine MonoidHom.ext fun g ↦ Subtype.ext ?_
  have h := DFunLike.congr_fun (dualGaloisAction_dualGaloisAction (b.basedAut.subtype.comp a)) g
  rw [← subtype_comp_dualAction, ← subtype_comp_dualAction] at h
  exact h

/-- The dual based action is trivial if and only if the original based action is trivial. -/
@[simp]
theorem dualAction_eq_one_iff : b.dualAction a = 1 ↔ a = 1 := by
  constructor
  · intro h
    exact (b.dualAction_dualAction a).symm.trans
      ((congrArg b.flip.dualAction h).trans b.flip.dualAction_one)
  · rintro rfl
    exact dualAction_one b

end RootPairing.Base
