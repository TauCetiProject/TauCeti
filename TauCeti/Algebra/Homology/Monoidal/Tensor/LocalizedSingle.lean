/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Stalk
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Localization of the ordinary tensor product of stalks

In the derived category of an abelian monoidal category with additive tensoring,
`TauCeti.tensorSingleIso` identifies the localized ordinary tensor of stalks in degrees
`i` and `j` with the stalk of their tensor product in degree `i + j`, naturally in both
factors. Its cohomology vanishes in every other degree
(`TauCeti.isZero_homology_tensor_single_single_of_ne`). This calculation uses the ordinary tensor
product of complexes before localization and requires no flatness assumptions.

If `C` is braided, the comparison for stalks in degree `0` carries the Koszul braiding of complexes
to the braiding of `C` (`TauCeti.Q_map_braiding_hom_comp_tensorSingleIso_hom`).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory HomologicalComplex Limits
open CategoryTheory.MonoidalCategory (curriedTensor)
open scoped MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasDerivedCategory C] (M N : C) (i j : ℤ)

/-- After localization the ordinary tensor of stalks in degrees `i` and `j` is the
stalk of their tensor product in degree `i + j`. -/
def tensorSingleIso :
    Q.obj (tensorObj ((single _ (.up ℤ) i).obj M) ((single _ (.up ℤ) j).obj N)) ≅
      (singleFunctor _ (i + j)).obj (M ⊗ N) :=
  Q.mapIso ((curriedTensor C).mapBifunctorSingleIso M N i j) ≪≫
    ((singleFunctorIsoCompQ _ (i + j)).app _).symm

/-- The forward comparison is the localization of the bifunctor comparison. -/
@[simp]
lemma tensorSingleIso_hom :
    (tensorSingleIso M N i j).hom =
      Q.map ((curriedTensor C).mapBifunctorSingleIso M N i j).hom := by
  simp [tensorSingleIso, singleFunctorIsoCompQ_inv_app]

/-- The inverse comparison is the localization of the inverse bifunctor comparison. -/
@[simp]
lemma tensorSingleIso_inv :
    (tensorSingleIso M N i j).inv =
      Q.map ((curriedTensor C).mapBifunctorSingleIso M N i j).inv := by
  simp [tensorSingleIso, singleFunctorIsoCompQ_hom_app]

variable {M N} in
/-- The localized ordinary stalk comparison is natural in both tensor factors. -/
@[reassoc]
lemma tensorSingleIso_hom_naturality {M' N' : C} (f : M ⟶ M') (g : N ⟶ N') :
    Q.map (tensorHom ((single _ (.up ℤ) i).map f) ((single _ (.up ℤ) j).map g)) ≫
      (tensorSingleIso M' N' i j).hom =
    (tensorSingleIso M N i j).hom ≫ (singleFunctor _ (i + j)).map (f ⊗ₘ g) := by
  simpa only [Functor.map_comp, tensorHom, tensorSingleIso_hom, Q_map_single_map,
    MonoidalCategory.curriedTensor_map_app, MonoidalCategory.curriedTensor_obj_map,
    MonoidalCategory.tensorHom_def] using
    congrArg (fun u ↦ Q.map u) ((curriedTensor C).mapBifunctorSingleIso_hom_naturality i j f g)

/-- The ordinary tensor of stalks has cohomology only in the sum of the two degrees. -/
theorem isZero_homology_tensor_single_single_of_ne (k : ℤ) (hk : k ≠ i + j) :
    Limits.IsZero ((homologyFunctor _ k).obj
      (Q.obj (tensorObj ((single _ (.up ℤ) i).obj M) ((single _ (.up ℤ) j).obj N)))) := by
  refine Limits.IsZero.of_iso ?_ ((homologyFunctorFactors C k).app _)
  rw [HomologicalComplex.homologyFunctor_obj]
  -- For cochain complexes the total index of (i, j) is i + j.
  exact (ExactAt.of_isZero (isZero_mapBifunctor_single_single_X
    (curriedTensor C) (.up ℤ) i j M N (by simpa using hk.symm))).isZero_homology

section Braided

variable [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]

/-- The localized comparison of stalks in degree `0` carries the braiding of complexes to the
braiding of `C`. The Koszul sign is trivial in this degree. -/
@[reassoc]
lemma Q_map_braiding_hom_comp_tensorSingleIso_hom :
    Q.map (β_ ((single C (.up ℤ) 0).obj M) ((single C (.up ℤ) 0).obj N)).hom ≫
      (tensorSingleIso N M 0 0).hom =
    (tensorSingleIso M N 0 0).hom ≫ (singleFunctor C (0 + 0)).map (β_ M N).hom := by
  rw [← Iso.inv_comp_eq, tensorSingleIso_inv, tensorSingleIso_hom, ← Q_map_single_map,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply from_single_hom_ext
  have h := ιTensorObj_tensorBraiding_hom_f ((single C (.up ℤ) 0).obj M)
    ((single C (.up ℤ) 0).obj N) 0 0 (0 + 0) rfl
  rw [ComplexShape.σ_up_ℤ, mul_zero, Int.negOnePow_zero, one_smul] at h
  rw [comp_f, comp_f, Functor.mapBifunctorSingleIso_inv_f, braiding_eq_tensorBraiding]
  simp only [Category.assoc]
  rw [reassoc_of% h, Functor.ι_mapBifunctorSingleIso_hom_f]
  simp [single_map_f_self, MonoidalCategory.whisker_exchange_assoc]

end Braided

end TauCeti
