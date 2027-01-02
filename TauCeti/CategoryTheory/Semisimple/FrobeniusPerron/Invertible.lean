/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

/-!
# Invertible objects and Frobenius--Perron dimension one

In a fusion category, an object has Frobenius--Perron dimension one exactly when it is invertible
(`TauCeti.frobeniusPerronDim_eq_one_iff_isInvertible`). The forward implication does not assume
that the object is simple: for an object `X` of dimension one, the coevaluation
`𝟙_ C ⟶ X ⊗ Xᘁ` is a monomorphism and the evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C` an epimorphism between
objects of equal dimension, so both are isomorphisms, and they exhibit the chosen right dual as a
two-sided tensor inverse (`TauCeti.tensorRightDualIsoOfFrobeniusPerronDimEqOne` and
`TauCeti.rightDualTensorIsoOfFrobeniusPerronDimEqOne`). Conversely, the dimension of an invertible
object and of its tensor inverse multiply to one.

As consequences, a tensor product is invertible exactly when both factors are, and additive strong
monoidal functors between fusion categories reflect invertibility.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs **205**, AMS (2015), Corollary 3.3.10 and Exercise 4.5.9.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti

universe w w' v u

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]

/-- The chosen right-dual coevaluation of a Frobenius--Perron dimension-one object is an
isomorphism. -/
theorem isIso_coevaluation_of_frobeniusPerronDim_eq_one {X : C}
    (h : frobeniusPerronDim k X = 1) : IsIso (η_ X Xᘁ) := by
  have hX : ¬ IsZero X := (frobeniusPerronDim_eq_zero_iff k X).not.mp (ne_zero_of_eq_one h)
  have : Mono (η_ X Xᘁ) := mono_of_ne_zero_from_simple (coevaluation_ne_zero hX)
  apply isIso_of_mono_of_frobeniusPerronDim_eq k
  rw [frobeniusPerronDim_tensorUnit, frobeniusPerronDim_tensorObj,
    frobeniusPerronDim_rightDual, h, one_mul]

/-- The chosen right-dual evaluation of a Frobenius--Perron dimension-one object is an
isomorphism. -/
theorem isIso_evaluation_of_frobeniusPerronDim_eq_one {X : C}
    (h : frobeniusPerronDim k X = 1) : IsIso (ε_ X Xᘁ) := by
  have hX : ¬ IsZero X := (frobeniusPerronDim_eq_zero_iff k X).not.mp (ne_zero_of_eq_one h)
  have : Epi (ε_ X Xᘁ) := epi_of_ne_zero_to_simple (evaluation_ne_zero hX)
  apply isIso_of_epi_of_frobeniusPerronDim_eq k
  rw [frobeniusPerronDim_tensorUnit, frobeniusPerronDim_tensorObj,
    frobeniusPerronDim_rightDual, h, one_mul]

/-- A Frobenius--Perron dimension-one object tensored with its chosen right dual is the unit, by
the inverse of the coevaluation. -/
noncomputable def tensorRightDualIsoOfFrobeniusPerronDimEqOne {X : C}
    (h : frobeniusPerronDim k X = 1) : X ⊗ Xᘁ ≅ 𝟙_ C :=
  letI := isIso_coevaluation_of_frobeniusPerronDim_eq_one k h
  (asIso (η_ X Xᘁ)).symm

/-- The inverse of `TauCeti.tensorRightDualIsoOfFrobeniusPerronDimEqOne` is the coevaluation. -/
@[simp]
theorem tensorRightDualIsoOfFrobeniusPerronDimEqOne_inv {X : C}
    (h : frobeniusPerronDim k X = 1) :
    (tensorRightDualIsoOfFrobeniusPerronDimEqOne k h).inv = η_ X Xᘁ :=
  (rfl)

/-- The isomorphism `TauCeti.tensorRightDualIsoOfFrobeniusPerronDimEqOne` is the inverse of the
coevaluation. -/
@[simp]
theorem tensorRightDualIsoOfFrobeniusPerronDimEqOne_hom {X : C}
    (h : frobeniusPerronDim k X = 1) :
    haveI := isIso_coevaluation_of_frobeniusPerronDim_eq_one k h
    (tensorRightDualIsoOfFrobeniusPerronDimEqOne k h).hom = inv (η_ X Xᘁ) :=
  (rfl)

/-- The chosen right dual of a Frobenius--Perron dimension-one object is also a left tensor
inverse, by the evaluation. -/
noncomputable def rightDualTensorIsoOfFrobeniusPerronDimEqOne {X : C}
    (h : frobeniusPerronDim k X = 1) : Xᘁ ⊗ X ≅ 𝟙_ C :=
  letI := isIso_evaluation_of_frobeniusPerronDim_eq_one k h
  asIso (ε_ X Xᘁ)

/-- The isomorphism `TauCeti.rightDualTensorIsoOfFrobeniusPerronDimEqOne` is the evaluation. -/
@[simp]
theorem rightDualTensorIsoOfFrobeniusPerronDimEqOne_hom {X : C}
    (h : frobeniusPerronDim k X = 1) :
    (rightDualTensorIsoOfFrobeniusPerronDimEqOne k h).hom = ε_ X Xᘁ :=
  (rfl)

/-- The inverse of `TauCeti.rightDualTensorIsoOfFrobeniusPerronDimEqOne` is the inverse of the
evaluation. -/
@[simp]
theorem rightDualTensorIsoOfFrobeniusPerronDimEqOne_inv {X : C}
    (h : frobeniusPerronDim k X = 1) :
    haveI := isIso_evaluation_of_frobeniusPerronDim_eq_one k h
    (rightDualTensorIsoOfFrobeniusPerronDimEqOne k h).inv = inv (ε_ X Xᘁ) :=
  (rfl)

/-- In a fusion category, an object has Frobenius--Perron dimension one exactly when it is
invertible. -/
@[simp]
theorem frobeniusPerronDim_eq_one_iff_isInvertible (X : C) :
    frobeniusPerronDim k X = 1 ↔ IsInvertible X := by
  refine ⟨fun h ↦ .of_tensorIso (tensorRightDualIsoOfFrobeniusPerronDimEqOne k h)
    (rightDualTensorIsoOfFrobeniusPerronDimEqOne k h), fun _ ↦ ?_⟩
  obtain ⟨Y, ⟨e⟩, _⟩ := IsInvertible.exists_tensorIso X
  have he := frobeniusPerronDim_eq_of_iso k e
  rw [frobeniusPerronDim_tensorUnit] at he
  exact ((frobeniusPerronDim_tensorObj_eq_one_iff k X Y).mp he).1

/-- A tensor product in a fusion category is invertible exactly when both factors are. -/
theorem isInvertible_tensorObj_iff (k : Type w') [Field k] [IsAlgClosed k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (X Y : C) :
    IsInvertible (X ⊗ Y) ↔ IsInvertible X ∧ IsInvertible Y := by
  simp only [← frobeniusPerronDim_eq_one_iff_isInvertible k,
    frobeniusPerronDim_tensorObj_eq_one_iff]

section Functor

universe wD vD uD

variable {D : Type uD} [Category.{vD} D] [Abelian D] [MonoidalCategory D]
  [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Finite (SimpleClasses D)]

/-- An additive strong monoidal functor between fusion categories reflects invertible objects. -/
theorem _root_.CategoryTheory.Functor.isInvertible_obj_iff
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [Linear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] (X : C) :
    IsInvertible (F.obj X) ↔ IsInvertible X := by
  rw [← frobeniusPerronDim_eq_one_iff_isInvertible k,
    F.frobeniusPerronDim_obj, frobeniusPerronDim_eq_one_iff_isInvertible]

end Functor

end TauCeti
