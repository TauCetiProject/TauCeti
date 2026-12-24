/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction

/-!
# The dual action on a based root pairing

For the pinned dual group the action on the root datum must take
values in automorphisms of the based root datum. An action on a based
root pairing gives such an action on the dual base. Forgetting the
bases recovers the dual Galois action and its representation on
coweights. In particular the two weight representations preserve
the evaluation pairing.

See GaloisParametersForLAlgebraicRepresentations §§1.1 and 1.3.
-/

public section

noncomputable section

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  (b : P.Base) [Monoid Γ] (a : Γ →* b.basedAut)

/-- The action on the dual based root pairing. -/
@[expose] def dualAction : Γ →* b.flip.basedAut :=
  b.basedAutFlip.toMonoidHom.comp a

/-- Forgetting the base gives the dual action on the underlying root pairing. -/
theorem subtype_comp_dualAction :
    b.flip.basedAut.subtype.comp (b.dualAction a) =
      dualGaloisAction (b.basedAut.subtype.comp a) := by
  refine MonoidHom.ext fun g ↦ ?_
  rw [dualGaloisAction_apply]
  exact coe_basedAutFlip_apply (a g)

/-- The weight representation of an action preserving the base. -/
@[expose] def weightRepresentation : Representation R Γ M :=
  (Representation.ofDistribMulAction R P.Aut M).comp (b.basedAut.subtype.comp a)

/-- The weights of the dual action carry the usual coweight representation. -/
theorem weightRepresentation_dualAction :
    b.flip.weightRepresentation (b.dualAction a) =
      P.dualGaloisRepresentation (b.basedAut.subtype.comp a) := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun y ↦ ?_
  rw [dualGaloisRepresentation_apply, ← subtype_comp_dualAction]
  rfl

/-- Simultaneous transport of weights and coweights preserves the pairing. -/
theorem toLinearMap_weightRepresentation_dualAction (g : Γ) (x : M) (y : N) :
    P.toLinearMap (b.weightRepresentation a g x)
      (b.flip.weightRepresentation (b.dualAction a) g y) = P.toLinearMap x y := by
  rw [weightRepresentation_dualAction, dualGaloisRepresentation_apply, dualGaloisAction_apply]
  exact Equiv.toLinearMap_weightEquiv_autFlip (a g).val x y

/-- Dualization commutes with restriction or inflation of the acting monoid. -/
theorem dualAction_comp {Δ : Type*} [Monoid Δ] (f : Δ →* Γ) :
    b.dualAction (a.comp f) = (b.dualAction a).comp f := rfl

@[simp]
theorem dualAction_one : b.dualAction (1 : Γ →* b.basedAut) = 1 := by
  apply MonoidHom.ext
  intro _
  exact map_one b.basedAutFlip

end RootPairing.Base
