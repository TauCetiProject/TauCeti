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
On the points of the torus with the weights as characters, the inverse of an
automorphism is composition with its weight map.

## Main results

* `RootPairing.dualAction_weightRepresentation_apply`: the action on torus points, evaluated at a
  weight.
* `RootPairing.dualAction_cocharacterHom`: the action on the cocharacters of the dual torus.

## References

K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
and Galois representations*, arXiv:1009.0785v3. See §2.1 for the dual action, and
§2.4 and the corrected Remark 3.2.3 for the weight viewed as a dual cocharacter.
-/

public section

namespace RootPairing

/-- The action on torus points that is dual to an action on weights: the value of `γ • t` at a
weight `x` is the value of `t` at `γ⁻¹ • x`. -/
theorem dualAction_weightRepresentation_apply {ι R M N A Γ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [CommMonoid A] [Group Γ]
    (μ : Γ →* P.Aut) (γ : Γ) (t : Multiplicative M →* A) (x : Multiplicative M) :
    (P.weightRepresentation μ).toMulAut.dualAction A γ t x = t (.ofAdd ((μ γ)⁻¹ • x.toAdd)) := by
  rw [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply, weightRepresentation_apply,
    map_inv]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) {A : Type*} [CommGroup A]

/-- A weight viewed as a cocharacter of the dual torus transforms by the original action. -/
@[simp]
theorem dualAction_cocharacterHom {Γ : Type*} [Group Γ] (μ : Γ →* P.Aut)
    (γ : Γ) (x : X) (u : A) :
    (P.dualGaloisRepresentation μ).toMulAut.dualAction A γ (P.flip.cocharacterHom x u) =
      P.flip.cocharacterHom (μ γ • x) u := by
  refine MonoidHom.ext fun y ↦ ?_
  have h (f : P.Aut) (z : Y) :
      P.toLinearMap (f • x) (Equiv.autFlip P f • z) = P.toLinearMap x z :=
    Equiv.toLinearMap_weightEquiv_autFlip f x z
  simp only [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
    dualGaloisRepresentation_apply, dualGaloisAction_apply, map_inv, cocharacterHom_apply,
    RootPairing.flip_toLinearMap, LinearMap.flip_apply, toAdd_ofAdd]
  rw [← h (μ γ), smul_inv_smul]

/-- For the action on homomorphisms out of the weights, the inverse of `γ` is composition with the
weight map of `γ`. -/
@[simp]
theorem dualAction_weightRepresentation_symm_apply {Γ B : Type*} [Group Γ] [CommMonoid B]
    (μ : Γ →* P.Aut) (γ : Γ) (t : Multiplicative X →* B) :
    ((P.weightRepresentation μ).toMulAut.dualAction B γ).symm t =
      t.comp (μ γ).weightEquiv.toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [← MulAut.inv_def, ← map_inv, MonoidHom.dualAction_apply]
  simp [← Equiv.weightHom_apply_eq_smul]

end RootPairing
