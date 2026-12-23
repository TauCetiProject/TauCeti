/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Stalk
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
-/

public section

noncomputable section

open CategoryTheory DerivedCategory HomologicalComplex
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

end TauCeti
