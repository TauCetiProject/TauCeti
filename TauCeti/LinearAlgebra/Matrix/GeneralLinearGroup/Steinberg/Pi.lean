/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Prod

import Mathlib.Algebra.Ring.ULift
import TauCeti.Algebra.Category.Ring.FiniteProducts

/-!
# `K₂` of a finite product of rings

For a finite family of rings `R j`, algebraic `K₂` of the product ring is the product of the `K₂`
groups,

  `K₂(Π j, R j) ≃* Π j, K₂(R j)`,

with components the maps induced by the evaluations `Π j, R j → R j`. This is the finite form of
the product formula `TauCeti.AlgebraicK2.prodEquiv` for two rings, from which it follows by
`TauCeti.bijective_pi_map_evalRingHom`.

## Main definitions

* `TauCeti.AlgebraicK2.piEquiv`: `K₂(Π j, R j) ≃* Π j, K₂(R j)` for a finite family of rings.

## Main results

* `TauCeti.AlgebraicK2.piEquiv_apply`: the components of the isomorphism are the maps induced by
  the evaluations.
* `TauCeti.AlgebraicK2.map_evalRingHom_piEquiv_symm`: the inverse sends a family of classes to the
  class with these components.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §5.
-/

public section

noncomputable section

namespace TauCeti.AlgebraicK2

universe u w

/-- The maps induced by the evaluations identify `K₂` of a finite product with the product of the
`K₂` groups. -/
private theorem bijective_pi_map_evalRingHom {J : Type w} [Finite J] (R : J → Type u)
    [∀ j, Ring (R j)] : Function.Bijective (MonoidHom.pi fun j ↦ map (Pi.evalRingHom R j)) := by
  have : Unique (AlgebraicK2 PUnit.{max w u + 1}) := ⟨⟨1⟩, fun _ ↦ Subsingleton.elim _ _⟩
  -- Lift the factors to the universe of their product.
  let e (j) : ULift.{w} (R j) ≃+* R j := ULift.ringEquiv
  have hR (j) : (e j : ULift.{w} (R j) →+* R j).comp ((Pi.evalRingHom _ j).comp
      ((RingEquiv.piCongrRight e).symm : (∀ j, R j) →+* ∀ j, ULift.{w} (R j))) =
        Pi.evalRingHom R j :=
    RingHom.ext fun x ↦ by simp [e]
  convert (MulEquiv.piCongrRight fun j ↦ mapEquiv (e j)).bijective.comp
    ((TauCeti.bijective_pi_map_evalRingHom.{w, u} (K := AlgebraicK2) (map ·)
      (fun A _ x ↦ by rw [map_id, MonoidHom.id_apply]) (fun g f x ↦ (map_map f g x).symm)
      (fun A B _ _ ↦ by simpa only [← prodEquiv_apply] using (prodEquiv A B).bijective)
      fun j ↦ ULift.{w} (R j)).comp
        (mapEquiv (RingEquiv.piCongrRight e).symm).bijective) using 1
  funext x j
  simp only [Function.comp_apply, MonoidHom.pi_apply, MulEquiv.piCongrRight_apply, mapEquiv_apply,
    map_map, hR]

variable {J : Type w} [Finite J] (R : J → Type u) [∀ j, Ring (R j)]

/-- **`K₂` of a finite product of rings** is the product of the `K₂` groups:
`K₂(Π j, R j) ≃* Π j, K₂(R j)`, with components the maps induced by the evaluations. -/
def piEquiv : AlgebraicK2 (∀ j, R j) ≃* ∀ j, AlgebraicK2 (R j) :=
  MulEquiv.ofBijective _ (bijective_pi_map_evalRingHom R)

variable {R}

/-- The components of `AlgebraicK2.piEquiv` are the maps induced by the evaluations. -/
@[simp]
theorem piEquiv_apply (x : AlgebraicK2 (∀ j, R j)) (j : J) :
    piEquiv R x j = map (Pi.evalRingHom R j) x :=
  (rfl)

/-- The inverse of `AlgebraicK2.piEquiv` sends a family of classes to the class whose images under
the evaluations are the given ones. -/
@[simp]
theorem map_evalRingHom_piEquiv_symm (y : ∀ j, AlgebraicK2 (R j)) (j : J) :
    map (Pi.evalRingHom R j) ((piEquiv R).symm y) = y j := by
  rw [← piEquiv_apply, MulEquiv.apply_symm_apply]

end TauCeti.AlgebraicK2
