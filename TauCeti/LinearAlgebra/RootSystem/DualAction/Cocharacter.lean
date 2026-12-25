/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.End
public import TauCeti.LinearAlgebra.RootSystem.Cocharacter
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.RepresentationTheory.ToMultiplicative

/-!
# Cocharacters on points and the dual Galois action

Applied to the dual root pairing, a weight gives a cocharacter of the dual torus.
The inverse in the action on torus points cancels the inverse in the dual Galois
action. Transporting a weight therefore transports its dual cocharacter.

## References

K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
and Galois representations*, arXiv:1009.0785v3. See §2.1 for the dual action, and
§2.4 and the corrected Remark 3.2.3 for the weight viewed as a dual cocharacter.
-/

public section

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) {A : Type*} [CommGroup A]

/-- A weight viewed as a cocharacter of the dual torus transforms by the original action. -/
@[simp]
theorem dualAction_cocharacterHom {Γ : Type*} [Group Γ] (μ : Γ →* P.Aut)
    (γ : Γ) (x : X) (u : A) :
    (P.dualGaloisRepresentation μ).toMulAut.dualAction A γ (P.flip.cocharacterHom x u) =
      P.flip.cocharacterHom (μ γ • x) u := by
  refine MonoidHom.ext fun y ↦ ?_
  -- Inversion in the automorphism group of Y is the inverse linear equivalence.
  have h : ((μ γ).coweightEquiv⁻¹).symm = (μ γ).coweightEquiv := rfl
  rw [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
    dualGaloisRepresentation_apply, dualGaloisAction_apply, map_inv, Equiv.autFlip_smul_coweight,
    Equiv.coweightEquiv_inv, cocharacterHom_apply, cocharacterHom_apply,
    RootPairing.flip_toLinearMap, LinearMap.flip_apply, LinearMap.flip_apply,
    toAdd_ofAdd, h]
  rw [← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply, Equiv.toLinearMap_weightEquiv]

end RootPairing
