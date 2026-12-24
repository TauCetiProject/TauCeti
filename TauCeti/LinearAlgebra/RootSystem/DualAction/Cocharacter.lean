/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.End
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.RepresentationTheory.ToMultiplicative

/-!
# Cocharacters on points and the dual Galois action

For an integral root pairing with character lattice X and cocharacter lattice Y,
an element of Y gives a cocharacter of the torus with character lattice X.
For points with values in a commutative group A the formula sends u to the
character x ↦ u ^ ⟨x, y⟩. It is natural in A and in the root pairing.

Applied to the dual root pairing, a weight gives a cocharacter of the dual torus.
The inverse in the action on torus points cancels the inverse in the dual Galois
action. Thus transporting a weight and then forming its dual cocharacter agrees
with transporting the cocharacter. See Buzzard–Gee, §2.4 and Remark 3.2.3.
-/

public section

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) {A : Type*} [CommGroup A]

/-- A cocharacter evaluated on points. Take A to be the group of units of a
coefficient algebra to get the points of the corresponding split torus. -/
@[expose] def cocharacterHom (y : Y) : A →* (Multiplicative X →* A) :=
  (MonoidHom.compHom' (P.toLinearMap.flip y).toAddMonoidHom.toMultiplicative).comp
    (zpowersMulHom A).toMonoidHom

/-- Evaluation at an individual weight is the power given by the pairing. -/
@[simp]
theorem cocharacterHom_apply (y : Y) (u : A) (x : Multiplicative X) :
    P.cocharacterHom y u x = u ^ P.toLinearMap x.toAdd y :=
  rfl

/-- Cocharacter evaluation commutes with changing the value group. -/
theorem map_cocharacterHom {B : Type*} [CommGroup B] (f : A →* B) (y : Y) (u : A) :
    f.comp (P.cocharacterHom y u) = P.cocharacterHom y (f u) :=
  MonoidHom.ext fun x ↦ map_zpow f u (P.toLinearMap x.toAdd y)

/-- Pulling a torus point back along the map on weights amounts to applying
the contravariant coweight map to the cocharacter. -/
theorem Hom.cocharacterHom_comp {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {P : RootPairing ι ℤ X Y} {Q : RootPairing ι' ℤ X' Y'} (f : P.Hom Q) (y : Y') (u : A) :
    (Q.cocharacterHom y u).comp f.weightMap.toAddMonoidHom.toMultiplicative =
      P.cocharacterHom (f.coweightMap y) u := by
  refine MonoidHom.ext fun x ↦ ?_
  exact congrArg (fun n : ℤ ↦ u ^ n)
    (DFunLike.congr_fun (f.weight_coweight_transpose_apply P Q y) x.toAdd)

/-- A weight viewed as a cocharacter of the dual torus transforms by the original action. -/
theorem dualAction_cocharacterHom {Γ : Type*} [Group Γ] (μ : Γ →* P.Aut)
    (γ : Γ) (x : X) (u : A) :
    (P.dualGaloisRepresentation μ).toMulAut.dualAction A γ (P.flip.cocharacterHom x u) =
      P.flip.cocharacterHom (μ γ • x) u := by
  refine MonoidHom.ext fun y ↦ ?_
  rw [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
    dualGaloisRepresentation_apply, dualGaloisAction_apply, map_inv, Equiv.autFlip_smul_coweight,
    Equiv.coweightEquiv_inv]
  exact congrArg (fun n : ℤ ↦ u ^ n) ((μ γ).toLinearMap_weightEquiv x y.toAdd).symm

end RootPairing
