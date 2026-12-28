/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Basic
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Bifunctor.Vanishing
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic

/-!
# Tensor zero-divisors in homological complexes

Each pair of degrees contributes a separate summand to the total tensor product.
Consequently a nonzero tensor of components detects a nonzero tensor of chain maps.
The componentwise criterion needs only the two tensors under consideration. The transfer
to the monoidal category of complexes assumes the requisite coproducts for all graded
objects, which need not exist for unbounded complexes of finite-dimensional vector spaces.
Both statements concern chain maps before passing to homotopy classes.

For individual chain maps, `HomologicalComplex.tensorHom_ne_zero` only requires the source and
target tensor products to exist. For objects, `HomologicalComplex.not_isZero_tensorObj` and
`HomologicalComplex.noTensorZeroDivisors` only assume the object condition on coefficients.
These apply to vector spaces over a field via `ModuleCat.noTensorZeroDivisorsHom` and
`TauCeti.NoTensorZeroDivisorsHom.toObj`.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- A tensor of chain maps vanishes exactly when every pair of components tensors to zero.
Only the diagonal coproducts defining the source and target tensors are required. -/
theorem HomologicalComplex.tensorHom_eq_zero_iff {K L M N : HomologicalComplex C c}
    (f : K ⟶ L) (g : M ⟶ N) [HasTensor K M] [HasTensor L N] :
    tensorHom f g = 0 ↔ ∀ i j, f.f i ⊗ₘ g.f j = 0 := by
  simp only [MonoidalCategory.tensorHom_def]
  exact mapBifunctorMap_eq_zero_iff f g (curriedTensor C) c

/-- Tensoring two nonzero maps of complexes gives a nonzero map whenever this holds
in the coefficient category. -/
theorem HomologicalComplex.tensorHom_ne_zero (hC : NoTensorZeroDivisorsHom C)
    {X Y Z W : HomologicalComplex C c} [HasTensor X Z] [HasTensor Y W]
    {f : X ⟶ Y} {g : Z ⟶ W} (hf : f ≠ 0) (hg : g ≠ 0) : tensorHom f g ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := exists_f_ne_zero_of_ne_zero hf
  obtain ⟨j, hj⟩ := exists_f_ne_zero_of_ne_zero hg
  exact (noTensorZeroDivisorsHom_iff.mp hC _ _ ((tensorHom_eq_zero_iff f g).mp h i j)).elim hi hj

/-- Nonzero complexes have nonzero tensor product if this holds for coefficient objects. -/
theorem HomologicalComplex.not_isZero_tensorObj (hC : NoTensorZeroDivisors C)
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

variable [HasZeroObject C] [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- The componentwise criterion for the tensor notation on complexes. -/
theorem HomologicalComplex.monoidal_tensorHom_eq_zero_iff {K L M N : HomologicalComplex C c}
    (f : K ⟶ L) (g : M ⟶ N) :
    f ⊗ₘ g = 0 ↔ ∀ i j, f.f i ⊗ₘ g.f j = 0 := by
  rw [tensorHom_eq_mapBifunctorMap]
  exact tensorHom_eq_zero_iff f g

variable [∀ W X Y Z : GradedObject I C, GradedObject.HasTensor₄ObjExt W X Y Z]

/-- Absence of tensor zero-divisors on morphisms passes to complexes. See
`HomologicalComplex.noTensorZeroDivisors` for the corresponding assertion for objects. -/
theorem TauCeti.NoTensorZeroDivisorsHom.homologicalComplex (h : NoTensorZeroDivisorsHom C) :
    NoTensorZeroDivisorsHom (HomologicalComplex C c) := by
  rw [noTensorZeroDivisorsHom_iff]
  intro K L M N f g hfg
  have hc := (monoidal_tensorHom_eq_zero_iff f g).mp hfg
  by_cases hf : ∀ i, f.f i = 0
  · exact Or.inl (hom_ext _ _ hf)
  obtain ⟨i, hi⟩ := not_forall.mp hf
  exact Or.inr (hom_ext _ _ fun j =>
    (noTensorZeroDivisorsHom_iff.mp h _ _ (hc i j)).resolve_left hi)

/-- Absence of tensor zero-divisors on objects passes to complexes without any
nonvanishing assumption on tensor products of morphisms. -/
theorem HomologicalComplex.noTensorZeroDivisors (hC : NoTensorZeroDivisors C) :
    NoTensorZeroDivisors (HomologicalComplex C c) := by
  refine noTensorZeroDivisors_iff.mpr ?_
  intro A B h
  refine or_iff_not_imp_left.mpr fun hA => ?_
  by_contra hB
  exact not_isZero_tensorObj hC hA hB h
