/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Preadditive
public import TauCeti.CategoryTheory.Center.Nilpotent
public import TauCeti.CategoryTheory.Linear.Conj
public import TauCeti.CategoryTheory.Monoidal.Scalar
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# The central ring of a preadditive monoidal category

The endomorphism ring of the tensor unit is commutative. When tensoring is additive in
the corresponding variable, each scalar gives a natural endomorphism of the identity functor,
by tensoring on the left or on the right and conjugating by the corresponding unitor.
Both constructions are ring homomorphisms into the categorical center. Evaluation at
the unit recovers the scalar, so both are injective. In a braided category they agree.
The left action on a tensor product `X ⊗ Y` is the action on `X` whiskered by `Y`, and the right
action is the action on `Y` whiskered by `X`. A scalar `r` acts nilpotently on `X` through the
right action exactly when `X ◁ rⁿ = 0` for some `n`.
A monoidal functor induces a homomorphism of the monoids of endomorphisms of the units. If the
functor is additive, this is a ring homomorphism between the central rings, and if it is also
`R`-linear, a homomorphism of `R`-algebras.
The construction extends `TauCeti.WeakSymmetricTensorStructure.unitEndAction`, which gives
a left monoid action, to additive left and right actions in monoidal categories.

## References

* Paul Balmer, *Spectra, spectra, spectra - tensor triangular spectra versus Zariski
  spectra of endomorphism rings*, Algebraic & Geometric Topology 10 (2010), §2.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The left action of the central ring on the identity functor, as a ring homomorphism. -/
def scalarLeftRingHom [(tensoringLeft C).Additive] : End (𝟙_ C) →+* CatCenter C :=
  (leftUnitorNatIso C).endRingEquiv.toRingHom.comp ((tensoringLeft C).mapEndRingHom (𝟙_ C))

/-- The right action of the central ring on the identity functor, as a ring homomorphism. -/
def scalarRightRingHom [(tensoringRight C).Additive] : End (𝟙_ C) →+* CatCenter C :=
  (rightUnitorNatIso C).endRingEquiv.toRingHom.comp ((tensoringRight C).mapEndRingHom (𝟙_ C))

end TauCeti

namespace CategoryTheory.End

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The component of the left scalar action is given by conjugation by the left unitor. -/
@[simp (low)]
theorem scalarLeftRingHom_app [(tensoringLeft C).Additive] (r : End (𝟙_ C)) (X : C) :
    (scalarLeftRingHom C r).app X = (λ_ X).inv ≫ r.asHom ▷ X ≫ (λ_ X).hom := by
  simp [scalarLeftRingHom, CatCenter.app, curriedTensor]

/-- The component of the right scalar action is given by conjugation by the right unitor. -/
@[simp (low)]
theorem scalarRightRingHom_app [(tensoringRight C).Additive] (r : End (𝟙_ C)) (X : C) :
    (scalarRightRingHom C r).app X = (ρ_ X).inv ≫ X ◁ r.asHom ≫ (ρ_ X).hom := by
  simp [scalarRightRingHom, CatCenter.app, tensoringRight, curriedTensor]

/-- The component of the right scalar action at `X` is the monoid homomorphism
`TauCeti.scalarRightHom X`, which needs no additivity. -/
theorem scalarRightRingHom_app_eq_scalarRightHom [(tensoringRight C).Additive] (r : End (𝟙_ C))
    (X : C) : (scalarRightRingHom C r).app X = (scalarRightHom X r).asHom := by
  rw [scalarRightRingHom_app, scalarRightHom_apply_asHom]

/-- Evaluating the left scalar action at the unit recovers the original scalar. -/
@[simp]
theorem scalarLeftRingHom_app_unit [(tensoringLeft C).Additive] (r : End (𝟙_ C)) :
    (scalarLeftRingHom C r).app (𝟙_ C) = r.asHom := by
  rw [scalarLeftRingHom_app, unitors_inv_equal, unitors_equal, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- Evaluating the right scalar action at the unit recovers the original scalar. -/
@[simp]
theorem scalarRightRingHom_app_unit [(tensoringRight C).Additive] (r : End (𝟙_ C)) :
    (scalarRightRingHom C r).app (𝟙_ C) = r.asHom := by
  rw [scalarRightRingHom_app_eq_scalarRightHom, scalarRightHom_tensorUnit, MonoidHom.id_apply]

/-- The left action of a scalar on a tensor product is the action on the left factor. -/
@[simp]
theorem scalarLeftRingHom_app_tensor [(tensoringLeft C).Additive] (r : End (𝟙_ C)) (X Y : C) :
    (scalarLeftRingHom C r).app (X ⊗ Y) = (scalarLeftRingHom C r).app X ▷ Y := by
  simp [scalarLeftRingHom_app]

/-- The right action of a scalar on a tensor product is the action on the right factor. -/
@[simp]
theorem scalarRightRingHom_app_tensor [(tensoringRight C).Additive] (r : End (𝟙_ C)) (X Y : C) :
    (scalarRightRingHom C r).app (X ⊗ Y) = X ◁ (scalarRightRingHom C r).app Y := by
  simp only [scalarRightRingHom_app_eq_scalarRightHom, whiskerLeft_scalarRightHom]

end CategoryTheory.End

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The central ring embeds in the categorical center through the left action. -/
theorem scalarLeftRingHom_injective [(tensoringLeft C).Additive] :
    Function.Injective (scalarLeftRingHom C) := by
  intro r s h
  apply End.homEquiv.injective
  simpa using congrArg (fun z : CatCenter C ↦ z.app (𝟙_ C)) h

/-- The central ring embeds in the categorical center through the right action. -/
theorem scalarRightRingHom_injective [(tensoringRight C).Additive] :
    Function.Injective (scalarRightRingHom C) := by
  intro r s h
  apply End.homEquiv.injective
  simpa using congrArg (fun z : CatCenter C ↦ z.app (𝟙_ C)) h

/-- Braiding identifies the two scalar actions as ring homomorphisms. -/
theorem scalarLeftRingHom_eq_scalarRightRingHom [BraidedCategory C]
    [(tensoringLeft C).Additive] [(tensoringRight C).Additive] :
    scalarLeftRingHom C = scalarRightRingHom C := by
  ext r X
  rw [End.scalarLeftRingHom_app, End.scalarRightRingHom_app]
  exact TauCeti.leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom r.asHom X

section RightAdditive

variable [(tensoringRight C).Additive]

/-- A scalar acts nilpotently on `X` exactly when a power of it vanishes after tensoring `X`. -/
theorem isNilpotentOn_scalarRightRingHom_iff {r : End (𝟙_ C)} {X : C} :
    (scalarRightRingHom C r).isNilpotentOn X ↔ ∃ n : ℕ, X ◁ (r ^ n).asHom = 0 := by
  simp [CatCenter.isNilpotentOn_iff, ← map_pow, End.scalarRightRingHom_app]

end RightAdditive

end TauCeti

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The homomorphism of the endomorphisms of the unit objects that a monoidal functor induces. -/
def mapEndTensorUnit : End (𝟙_ C) →* End (𝟙_ D) :=
  (Monoidal.εIso F).symm.conj.toMonoidHom.comp (F.mapEnd (𝟙_ C))

/-- The morphism underlying the image of an endomorphism of the unit under `F.mapEndTensorUnit`. -/
@[simp]
theorem mapEndTensorUnit_apply_asHom (e : End (𝟙_ C)) :
    (F.mapEndTensorUnit e).asHom = ε F ≫ F.map e.asHom ≫ η F := by
  simp [mapEndTensorUnit, mapEnd]

/-- The identity functor induces the identity of the endomorphisms of the unit. -/
@[simp]
theorem mapEndTensorUnit_id : (𝟭 C).mapEndTensorUnit = MonoidHom.id (End (𝟙_ C)) := by
  refine MonoidHom.ext fun e ↦ End.ext ?_
  simp

/-- A composite of monoidal functors induces the composite homomorphism. -/
theorem mapEndTensorUnit_comp {E : Type*} [Category* E] [MonoidalCategory E]
    (G : D ⥤ E) [G.Monoidal] :
    (F ⋙ G).mapEndTensorUnit = G.mapEndTensorUnit.comp F.mapEndTensorUnit := by
  refine MonoidHom.ext fun e ↦ End.ext ?_
  simp

end Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [Preadditive C] [Preadditive D] [Preadditive E]

/-- The ring homomorphism between central rings induced by an additive monoidal functor `F`: it
applies `F` to an endomorphism of the unit and conjugates by the comparison of the units. -/
def mapEndTensorUnitRingHom (F : C ⥤ D) [F.Monoidal] [F.Additive] : End (𝟙_ C) →+* End (𝟙_ D) :=
  (Monoidal.εIso F).symm.endRingEquiv.toRingHom.comp (F.mapEndRingHom (𝟙_ C))

/-- The morphism underlying the image of a scalar under `F.mapEndTensorUnitRingHom`. -/
@[simp]
theorem mapEndTensorUnitRingHom_apply_asHom (F : C ⥤ D) [F.Monoidal] [F.Additive] (r : End (𝟙_ C)) :
    (F.mapEndTensorUnitRingHom r).asHom = ε F ≫ F.map r.asHom ≫ η F := by
  simp [mapEndTensorUnitRingHom]

/-- The ring homomorphism `F.mapEndTensorUnitRingHom` is `F.mapEndTensorUnit` as a function. -/
theorem coe_mapEndTensorUnitRingHom (F : C ⥤ D) [F.Monoidal] [F.Additive] :
    ⇑F.mapEndTensorUnitRingHom = F.mapEndTensorUnit :=
  funext fun r ↦ End.ext
    ((F.mapEndTensorUnitRingHom_apply_asHom r).trans (F.mapEndTensorUnit_apply_asHom r).symm)

/-- The homomorphism of algebras between central rings that a linear monoidal functor induces. -/
def mapEndTensorUnitAlgHom (R : Type*) [CommSemiring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear R] :
    End (𝟙_ C) →ₐ[R] End (𝟙_ D) :=
  ((Monoidal.εIso F).symm.conjAlgEquiv R).toAlgHom.comp (F.mapEndAlgHom R (𝟙_ C))

/-- The homomorphism of algebras is `F.mapEndTensorUnitRingHom` as a function. -/
@[simp]
theorem coe_mapEndTensorUnitAlgHom (R : Type*) [CommSemiring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear R] :
    ⇑(F.mapEndTensorUnitAlgHom R) = F.mapEndTensorUnitRingHom :=
  funext fun r ↦ End.ext <| by simp [mapEndTensorUnitAlgHom, -Iso.symm_conjAlgEquiv]

/-- The identity functor induces the identity of the central ring. -/
@[simp]
theorem mapEndTensorUnitRingHom_id : (𝟭 C).mapEndTensorUnitRingHom = RingHom.id (End (𝟙_ C)) := by
  ext r
  simp

/-- A composite of additive monoidal functors induces the composite ring homomorphism. -/
theorem mapEndTensorUnitRingHom_comp (F : C ⥤ D) [F.Monoidal] [F.Additive] (G : D ⥤ E) [G.Monoidal]
    [G.Additive] :
    (F ⋙ G).mapEndTensorUnitRingHom = G.mapEndTensorUnitRingHom.comp F.mapEndTensorUnitRingHom := by
  ext r
  simp

end CategoryTheory.Functor
