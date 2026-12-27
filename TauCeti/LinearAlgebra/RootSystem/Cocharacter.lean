/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.LinearAlgebra.RootSystem.Hom

/-!
# Cocharacters of a root pairing on points

For an integral root pairing with character lattice X and cocharacter lattice Y,
an element of Y gives a cocharacter of the torus with character lattice X.
For points with values in a commutative group A the formula sends u to the
character x ↦ u ^ ⟨x, y⟩. It is natural in A and in the root pairing.
-/

public section

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) {A : Type*} [CommGroup A]

/-- A cocharacter evaluated on points. Take A to be the group of units of a
coefficient algebra to get the points of the corresponding split torus. -/
def cocharacterHom (y : Y) : A →* (Multiplicative X →* A) :=
  (MonoidHom.compHom' (P.toLinearMap.flip y).toAddMonoidHom.toMultiplicative).comp
    (zpowersMulHom A).toMonoidHom

/-- Evaluation at an individual weight is the power given by the pairing. -/
@[simp]
theorem cocharacterHom_apply (y : Y) (u : A) (x : Multiplicative X) :
    P.cocharacterHom y u x = u ^ P.toLinearMap x.toAdd y :=
  (rfl)

@[simp]
theorem cocharacterHom_zero : (P.cocharacterHom 0 : A →* (Multiplicative X →* A)) = 1 := by
  ext u x
  simp

@[simp]
theorem cocharacterHom_add (y z : Y) :
    (P.cocharacterHom (y + z) : A →* (Multiplicative X →* A)) =
      P.cocharacterHom y * P.cocharacterHom z := by
  ext u x
  simp [zpow_add]

@[simp]
theorem cocharacterHom_neg (y : Y) :
    (P.cocharacterHom (-y) : A →* (Multiplicative X →* A)) = (P.cocharacterHom y)⁻¹ := by
  ext u x
  simp

@[simp]
theorem cocharacterHom_sub (y z : Y) :
    (P.cocharacterHom (y - z) : A →* (Multiplicative X →* A)) =
      P.cocharacterHom y / P.cocharacterHom z := by
  rw [sub_eq_add_neg, cocharacterHom_add, cocharacterHom_neg, div_eq_mul_inv]

@[simp]
theorem cocharacterHom_zsmul (n : ℤ) (y : Y) :
    (P.cocharacterHom (n • y) : A →* (Multiplicative X →* A)) =
      P.cocharacterHom y ^ n := by
  ext u x
  simp [zpow_mul']

@[simp]
theorem cocharacterHom_nsmul (n : ℕ) (y : Y) :
    (P.cocharacterHom (n • y) : A →* (Multiplicative X →* A)) =
      P.cocharacterHom y ^ n := by
  simpa only [natCast_zsmul, zpow_natCast] using P.cocharacterHom_zsmul (A := A) (n : ℤ) y

/-- Cocharacter evaluation commutes with changing the value group. -/
@[simp]
theorem comp_cocharacterHom {B : Type*} [CommGroup B] (f : A →* B) (y : Y) (u : A) :
    f.comp (P.cocharacterHom y u) = P.cocharacterHom y (f u) := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, cocharacterHom_apply, cocharacterHom_apply, map_zpow]

/-- Pulling a torus point back along the map on weights amounts to applying
the contravariant coweight map to the cocharacter. -/
@[simp]
theorem Hom.cocharacterHom_comp_weightMap {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {P : RootPairing ι ℤ X Y} {Q : RootPairing ι' ℤ X' Y'} (f : P.Hom Q) (y : Y') (u : A) :
    (Q.cocharacterHom y u).comp f.weightMap.toAddMonoidHom.toMultiplicative =
      P.cocharacterHom (f.coweightMap y) u := by
  refine MonoidHom.ext fun x ↦ ?_
  have h : Q.toLinearMap (f.weightMap x.toAdd) y =
      P.toLinearMap x.toAdd (f.coweightMap y) := by
    simpa using congr($(f.weight_coweight_transpose_apply P Q y) x.toAdd)
  simp only [MonoidHom.comp_apply, cocharacterHom_apply, AddMonoidHom.coe_toMultiplicative,
    Function.comp_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, h]

end RootPairing
