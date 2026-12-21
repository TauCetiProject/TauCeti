/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

/-!
# The simple roots of the pinned F₄ root datum as characters of the torus

A point of the split torus of rank four is a family `s` of four units, its fundamental-weight
coordinates, and a character of the torus is evaluated on it by `TauCeti.torusCharacter`. This
file evaluates the four simple roots of the pinned simply connected `F₄` root datum, and their
negatives, in these coordinates: the simple root at the node `i` takes the value `sᵢ²` divided by
the neighbouring coordinates, the neighbour `s₂` of the node `1` across the double bond counted
twice.

## Main declarations

* `TauCeti.DynkinType.torusCharacter_root_simpleIndex_F4`: the values of the simple roots.
* `TauCeti.DynkinType.torusCharacter_neg_root_simpleIndex_F4`: the values of their negatives.
-/

public section

namespace TauCeti.DynkinType

/-- **The simple roots of `F₄` as characters of the torus.** In fundamental-weight coordinates
the simple root at the node `i` takes the value `sᵢ²` divided by the neighbouring coordinates,
the neighbour `s₂` of the node `1` across the double bond counted twice. -/
theorem torusCharacter_root_simpleIndex_F4 {A : Type*} [CommRing A] (i : Fin 4)
    (s : Fin 4 → Aˣ) :
    torusCharacter s ((F4.simplyConnectedRootDatum valid_F4).root (F4.simpleIndex valid_F4 i)) =
      s i ^ 2 / ![s 1, s 0 * s 2 ^ 2, s 1 * s 3, s 2] i := by
  rw [F4.root_simpleIndex valid_F4 i]
  -- Normalize `F4.rank` to `4` inside the instance arguments of the character as well.
  dsimp (config := { instances := true }) only [rank] at i s ⊢
  rw [torusCharacter_def, Fin.prod_univ_four]
  -- Each node gives an identity in the commutative group of units, proved additively.
  fin_cases i <;> apply Additive.ofMul.injective <;>
    simp [cartanMatrix_F4, CartanMatrix.F₄, ofMul_mul, ofMul_inv, ofMul_pow, ofMul_div] <;> abel

/-- The negative of the simple root of `F₄` at the node `i` takes on a torus point the inverse
of the value of the simple root. -/
theorem torusCharacter_neg_root_simpleIndex_F4 {A : Type*} [CommRing A] (i : Fin 4)
    (s : Fin 4 → Aˣ) :
    torusCharacter s (-(F4.simplyConnectedRootDatum valid_F4).root (F4.simpleIndex valid_F4 i)) =
      ![s 1, s 0 * s 2 ^ 2, s 1 * s 3, s 2] i / s i ^ 2 :=
  (torusCharacter_neg s _).trans <| by rw [torusCharacter_root_simpleIndex_F4, inv_div]

end TauCeti.DynkinType
