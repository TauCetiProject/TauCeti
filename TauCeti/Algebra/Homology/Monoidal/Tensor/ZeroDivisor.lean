/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor

/-!
# Tensor zero-divisors in homological complexes

If the coefficient category has no tensor zero-divisors on morphisms, neither does
the category of complexes (`HomologicalComplex.noTensorZeroDivisorsHom`).
For individual chain maps, `tensorHom_ne_zero` only requires the source and target
tensor products to exist. For objects, `not_isZero_tensorObj` only assumes the
object condition on coefficients. Both apply to vector spaces over a field via
`ModuleCat.noTensorZeroDivisorsHom` and `TauCeti.NoTensorZeroDivisorsHom.toObj`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  {X Y Z W : HomologicalComplex C c} [HasTensor X Z] [HasTensor Y W]

/-- Tensoring two nonzero maps of complexes gives a nonzero map whenever this holds
in the coefficient category. -/
theorem tensorHom_ne_zero (hC : NoTensorZeroDivisorsHom C)
    {f : X ⟶ Y} {g : Z ⟶ W} (hf : f ≠ 0) (hg : g ≠ 0) : tensorHom f g ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := exists_f_ne_zero_of_ne_zero hf
  obtain ⟨j, hj⟩ := exists_f_ne_zero_of_ne_zero hg
  apply hj
  apply Or.resolve_left _ hi
  apply noTensorZeroDivisorsHom_iff.mp hC (f.f i) (g.f j)
  apply zero_of_comp_mono (ιTensorObj Y W i j (i + j) rfl)
  rw [← ι_tensorHom f g i j (i + j) rfl, h, zero_f, comp_zero]

/-- Nonzero complexes have nonzero tensor product if this holds for coefficient objects. -/
theorem not_isZero_tensorObj (hC : NoTensorZeroDivisors C)
    {A B : HomologicalComplex C c} [HasTensor A B]
    (hA : ¬ IsZero A) (hB : ¬ IsZero B) : ¬ IsZero (tensorObj A B) := by
  intro h
  obtain ⟨i, hi⟩ := exists_f_ne_zero_of_ne_zero (mt (IsZero.iff_id_eq_zero A).mpr hA)
  obtain ⟨j, hj⟩ := exists_f_ne_zero_of_ne_zero (mt (IsZero.iff_id_eq_zero B).mpr hB)
  have hz : IsZero ((A.X i) ⊗ (B.X j)) :=
    ((eval C c (i + j)).map_isZero h).of_mono (ιTensorObj A B i j (i + j) rfl)
  rcases noTensorZeroDivisors_iff.mp hC _ _ hz with ha | hb
  · exact hi (ha.eq_of_src _ _)
  · exact hj (hb.eq_of_src _ _)

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ (A B : GradedObject I C), GradedObject.HasTensor A B]
  [∀ (A B D : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor A B D]
  [∀ (A B D : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ A B D]
  [∀ (A B D E : GradedObject I C), GradedObject.HasTensor₄ObjExt A B D E]

/-- Absence of tensor zero-divisors on morphisms passes to the monoidal category of complexes. -/
theorem noTensorZeroDivisorsHom (hC : NoTensorZeroDivisorsHom C) :
    NoTensorZeroDivisorsHom (HomologicalComplex C c) := by
  refine noTensorZeroDivisorsHom_iff.mpr ?_
  intro A B D E f g h
  refine or_iff_not_imp_left.mpr fun hf => ?_
  by_contra hg
  exact tensorHom_ne_zero hC hf hg h

/-- Absence of tensor zero-divisors on objects passes to complexes without any
nonvanishing assumption on tensor products of morphisms. -/
theorem noTensorZeroDivisors (hC : NoTensorZeroDivisors C) :
    NoTensorZeroDivisors (HomologicalComplex C c) := by
  refine noTensorZeroDivisors_iff.mpr ?_
  intro A B h
  refine or_iff_not_imp_left.mpr fun hA => ?_
  by_contra hB
  exact not_isZero_tensorObj hC hA hB h

end HomologicalComplex
