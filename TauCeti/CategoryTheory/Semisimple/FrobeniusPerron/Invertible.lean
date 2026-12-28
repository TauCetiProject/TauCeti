/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.Idempotents.Split
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import TauCeti.CategoryTheory.Semisimple.Object

/-!
# Invertible objects and Frobenius--Perron dimension one

In a fusion category, an object has Frobenius--Perron dimension one exactly when it is invertible.
The forward implication does not assume that the object is simple: semisimplicity splits the
coevaluation and evaluation, and equality of Frobenius--Perron dimensions forces their
complements to vanish.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs **205**, AMS (2015), Corollary 3.3.10 and Exercise 4.5.9.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

namespace TauCeti

universe w w' v u

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]

/-- A monomorphism between objects of equal Frobenius--Perron dimension is an isomorphism. -/
theorem isIso_of_mono_of_frobeniusPerronDim_eq {X Y : C} (f : X ⟶ Y) [Mono f]
    (h : frobeniusPerronDim k X = frobeniusPerronDim k Y) : IsIso f := by
  have := isSplitMono_of_mono f
  obtain ⟨Z, i, hi⟩ := exists_isIso_biprod_desc_of_isSplitMono f
  let _ : IsIso (biprod.desc f i) := hi
  have hZ : frobeniusPerronDim k Z = 0 := by
    have he := frobeniusPerronDim_eq_of_iso k (asIso (biprod.desc f i))
    rw [frobeniusPerronDim_biprod] at he
    linarith
  have : IsZero Z := (frobeniusPerronDim_eq_zero_iff k Z).mp hZ
  have : IsIso (biprod.inl : X ⟶ X ⊞ Z) := (Biprod.isIso_inl_iff_isZero X Z).2 this
  rw [← biprod.inl_desc f i]
  infer_instance

/-- An epimorphism between objects of equal Frobenius--Perron dimension is an isomorphism. -/
theorem isIso_of_epi_of_frobeniusPerronDim_eq {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : frobeniusPerronDim k X = frobeniusPerronDim k Y) : IsIso f := by
  have := (IsFiniteSemisimpleCategory.isSemisimpleObject X).isSplitEpi f
  obtain ⟨Z, q, hq⟩ := exists_isIso_biprod_lift_of_isSplitEpi f
  let _ : IsIso (biprod.lift f q) := hq
  have hZ : frobeniusPerronDim k Z = 0 := by
    have he := frobeniusPerronDim_eq_of_iso k (asIso (biprod.lift f q))
    rw [frobeniusPerronDim_biprod] at he
    linarith
  have : IsZero Z := (frobeniusPerronDim_eq_zero_iff k Z).mp hZ
  have hinr : (biprod.inr : Z ⟶ Y ⊞ Z) = 0 := this.eq_of_src _ _
  have : IsIso (biprod.fst : Y ⊞ Z ⟶ Y) :=
    ⟨⟨biprod.inl, by rw [← biprod.total, hinr, comp_zero, add_zero], by simp⟩⟩
  rw [← biprod.lift_fst f q]
  infer_instance

/-- The chosen right-dual coevaluation of a Frobenius--Perron dimension-one object is an
isomorphism. -/
theorem isIso_coevaluation_of_frobeniusPerronDim_eq_one {X : C}
    (h : frobeniusPerronDim k X = 1) : IsIso (η_ X Xᘁ) := by
  have hX : ¬ IsZero X := by
    intro hzero
    have := frobeniusPerronDim_eq_zero_of_isZero k hzero
    linarith
  let _ : Mono (η_ X Xᘁ) := mono_of_ne_zero_from_simple (coevaluation_ne_zero hX)
  apply isIso_of_mono_of_frobeniusPerronDim_eq k
  rw [frobeniusPerronDim_tensorUnit, frobeniusPerronDim_tensorObj,
    frobeniusPerronDim_rightDual, h, one_mul]

/-- The chosen right-dual evaluation of a Frobenius--Perron dimension-one object is an
isomorphism. -/
theorem isIso_evaluation_of_frobeniusPerronDim_eq_one {X : C}
    (h : frobeniusPerronDim k X = 1) : IsIso (ε_ X Xᘁ) := by
  have hX : ¬ IsZero X := by
    intro hzero
    have := frobeniusPerronDim_eq_zero_of_isZero k hzero
    linarith
  let _ : Epi (ε_ X Xᘁ) := epi_of_ne_zero_to_simple (evaluation_ne_zero hX)
  apply isIso_of_epi_of_frobeniusPerronDim_eq k
  rw [frobeniusPerronDim_tensorUnit, frobeniusPerronDim_tensorObj,
    frobeniusPerronDim_rightDual, h, one_mul]

/-- A Frobenius--Perron dimension-one object tensored with its chosen right dual is the unit. -/
noncomputable def tensorRightDualIsoOfFrobeniusPerronDimEqOne {X : C}
    (h : frobeniusPerronDim k X = 1) : X ⊗ Xᘁ ≅ 𝟙_ C := by
  letI := isIso_coevaluation_of_frobeniusPerronDim_eq_one k h
  exact (asIso (η_ X Xᘁ)).symm

/-- The chosen right dual of a Frobenius--Perron dimension-one object is also a left tensor
inverse. -/
noncomputable def rightDualTensorIsoOfFrobeniusPerronDimEqOne {X : C}
    (h : frobeniusPerronDim k X = 1) : Xᘁ ⊗ X ≅ 𝟙_ C := by
  letI := isIso_evaluation_of_frobeniusPerronDim_eq_one k h
  exact asIso (ε_ X Xᘁ)

/-- In a fusion category, an object has Frobenius--Perron dimension one exactly when it is
invertible. -/
theorem frobeniusPerronDim_eq_one_iff_isInvertible (X : C) :
    frobeniusPerronDim k X = 1 ↔ IsInvertible X := by
  constructor
  · intro h
    exact IsInvertible.of_tensorIso (tensorRightDualIsoOfFrobeniusPerronDimEqOne k h)
      (rightDualTensorIsoOfFrobeniusPerronDimEqOne k h)
  · intro _
    have : Simple X := IsInvertible.simple X
    obtain ⟨Y, ⟨e₁⟩, _⟩ := IsInvertible.exists_tensorIso X
    have hX := one_le_frobeniusPerronDim k (Simple.not_isZero X)
    have hY : ¬ IsZero Y := by
      intro hzero
      have : IsZero (X ⊗ Y) := (tensorLeft X).map_isZero hzero
      exact (Simple.not_isZero (𝟙_ C)) (this.of_iso e₁.symm)
    have hY' := one_le_frobeniusPerronDim k hY
    have he := frobeniusPerronDim_eq_of_iso k e₁
    rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_tensorUnit] at he
    nlinarith

/-- A tensor product in a fusion category is invertible exactly when both factors are. -/
theorem isInvertible_tensorObj_iff (k : Type w') [Field k] [IsAlgClosed k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (X Y : C) :
    IsInvertible (X ⊗ Y) ↔ IsInvertible X ∧ IsInvertible Y := by
  constructor
  · intro hXY
    have hmul : frobeniusPerronDim k X * frobeniusPerronDim k Y = 1 := by
      rw [← frobeniusPerronDim_tensorObj]
      exact (frobeniusPerronDim_eq_one_iff_isInvertible k (X ⊗ Y)).2 hXY
    have hX : ¬ IsZero X := by
      intro hzero
      have hzero' := frobeniusPerronDim_eq_zero_of_isZero k hzero
      rw [hzero', zero_mul] at hmul
      exact zero_ne_one hmul
    have hY : ¬ IsZero Y := by
      intro hzero
      have hzero' := frobeniusPerronDim_eq_zero_of_isZero k hzero
      rw [hzero', mul_zero] at hmul
      exact zero_ne_one hmul
    have hX' := one_le_frobeniusPerronDim k hX
    have hY' := one_le_frobeniusPerronDim k hY
    constructor <;> rw [← frobeniusPerronDim_eq_one_iff_isInvertible k] <;> nlinarith
  · rintro ⟨_, _⟩
    infer_instance

/-- Taking the chosen right dual preserves and reflects invertibility in a fusion category. -/
theorem isInvertible_rightDual_iff (k : Type w') [Field k] [IsAlgClosed k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (X : C) :
    IsInvertible Xᘁ ↔ IsInvertible X := by
  rw [← frobeniusPerronDim_eq_one_iff_isInvertible k,
    frobeniusPerronDim_rightDual, frobeniusPerronDim_eq_one_iff_isInvertible]

/-- A zero object of a fusion category is not invertible. -/
theorem not_isInvertible_zero (k : Type w') [Field k] [IsAlgClosed k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] : ¬ IsInvertible (0 : C) := by
  rw [← frobeniusPerronDim_eq_one_iff_isInvertible k, frobeniusPerronDim_zero]
  exact zero_ne_one

/-- The biproduct of an object with itself is never invertible in a fusion category. -/
theorem not_isInvertible_biprod_self (k : Type w') [Field k] [IsAlgClosed k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (X : C) : ¬ IsInvertible (X ⊞ X) := by
  rw [← frobeniusPerronDim_eq_one_iff_isInvertible k, frobeniusPerronDim_biprod]
  by_cases hX : IsZero X
  · rw [frobeniusPerronDim_eq_zero_of_isZero k hX, zero_add]
    exact zero_ne_one
  · have := one_le_frobeniusPerronDim k hX
    linarith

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
