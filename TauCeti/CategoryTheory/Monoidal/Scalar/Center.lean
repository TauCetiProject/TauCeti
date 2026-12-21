/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Scalar
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# The central ring of a preadditive monoidal category

The endomorphism ring of the tensor unit is commutative. When tensoring is additive in
both variables, each scalar gives two natural endomorphisms of the identity functor,
by tensoring on the left or on the right and conjugating by the corresponding unitor.
Both constructions are ring homomorphisms into the categorical center. Evaluation at
the unit recovers the scalar, so both are injective. In a braided category they agree.

## References

* Paul Balmer, *Spectra, spectra, spectra - tensor triangular spectra versus Zariski
  spectra of endomorphism rings*, Algebraic & Geometric Topology 10 (2010), §2.
-/

public section

universe v u

namespace CategoryTheory.MonoidalCategory

open CategoryTheory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The central ring of a preadditive monoidal category is commutative by the scalar
commutation theorem. -/
instance commRingEndTensorUnit : CommRing (End (𝟙_ C)) where
  mul_comm a b := End.homEquiv.injective (TauCeti.scalar_comm b.asHom a.asHom)

variable [MonoidalPreadditive C]

/-- The left action of the central ring on the identity functor, as a ring homomorphism. -/
def scalarLeftRingHom : End (𝟙_ C) →+* CatCenter C :=
  (leftUnitorNatIso C).endRingEquiv.toRingHom.comp ((tensoringLeft C).mapEndRingHom (𝟙_ C))

/-- The right action of the central ring on the identity functor, as a ring homomorphism. -/
def scalarRightRingHom : End (𝟙_ C) →+* CatCenter C :=
  (rightUnitorNatIso C).endRingEquiv.toRingHom.comp ((tensoringRight C).mapEndRingHom (𝟙_ C))

variable {C}

/-- The component of the left scalar action is given by conjugation by the left unitor. -/
theorem scalarLeftRingHom_app (r : End (𝟙_ C)) (X : C) :
    (scalarLeftRingHom C r).app X = (λ_ X).inv ≫ r.asHom ▷ X ≫ (λ_ X).hom := by
  simp [scalarLeftRingHom, CatCenter.app, curriedTensor]

/-- The component of the right scalar action is given by conjugation by the right unitor. -/
theorem scalarRightRingHom_app (r : End (𝟙_ C)) (X : C) :
    (scalarRightRingHom C r).app X = (ρ_ X).inv ≫ X ◁ r.asHom ≫ (ρ_ X).hom := by
  simp [scalarRightRingHom, CatCenter.app, tensoringRight, curriedTensor]

/-- Evaluating the left scalar action at the unit recovers the original scalar. -/
@[simp]
theorem scalarLeftRingHom_app_unit (r : End (𝟙_ C)) :
    (scalarLeftRingHom C r).app (𝟙_ C) = r.asHom := by
  rw [scalarLeftRingHom_app, unitors_inv_equal, unitors_equal, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- Evaluating the right scalar action at the unit recovers the original scalar. -/
@[simp]
theorem scalarRightRingHom_app_unit (r : End (𝟙_ C)) :
    (scalarRightRingHom C r).app (𝟙_ C) = r.asHom := by
  rw [scalarRightRingHom_app, ← unitors_inv_equal, ← unitors_equal, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- The central ring embeds in the categorical center through the left action. -/
theorem scalarLeftRingHom_injective : Function.Injective (scalarLeftRingHom C) := by
  intro r s h
  apply End.homEquiv.injective
  simpa using congrArg (fun z : CatCenter C ↦ z.app (𝟙_ C)) h

/-- The central ring embeds in the categorical center through the right action. -/
theorem scalarRightRingHom_injective : Function.Injective (scalarRightRingHom C) := by
  intro r s h
  apply End.homEquiv.injective
  simpa using congrArg (fun z : CatCenter C ↦ z.app (𝟙_ C)) h

/-- Braiding identifies the two scalar actions as ring homomorphisms. -/
theorem scalarLeftRingHom_eq_scalarRightRingHom [BraidedCategory C] :
    scalarLeftRingHom C = scalarRightRingHom C := by
  ext r X
  rw [scalarLeftRingHom_app, scalarRightRingHom_app]
  exact TauCeti.leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom r.asHom X

end CategoryTheory.MonoidalCategory
