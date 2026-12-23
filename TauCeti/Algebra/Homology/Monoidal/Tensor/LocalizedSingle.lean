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
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Localization of the ordinary tensor product of stalks

In an abelian monoidal category with additive tensoring, `TauCeti.tensorSingleIso`
identifies the localized ordinary tensor of stalks in degrees `i` and `j` with the stalk
of their tensor product in degree `i + j`. Its cohomology vanishes in every other degree.
The comparison is natural in both factors and requires no K-flat resolutions.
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

@[simp]
lemma tensorSingleIso_hom :
    (tensorSingleIso M N i j).hom =
      Q.map ((curriedTensor C).mapBifunctorSingleIso M N i j).hom := by
  simp [tensorSingleIso, singleFunctorIsoCompQ_inv_app]

@[simp]
lemma tensorSingleIso_inv :
    (tensorSingleIso M N i j).inv =
      Q.map ((curriedTensor C).mapBifunctorSingleIso M N i j).inv := by
  simp [tensorSingleIso, singleFunctorIsoCompQ_hom_app]

variable {M N} in
/-- The localized ordinary stalk comparison is natural in both tensor factors. -/
@[reassoc]
lemma _root_.Int.tensorSingleIso_naturality {M' N' : C} (f : M ⟶ M') (g : N ⟶ N') :
    Q.map (tensorHom ((single _ (.up ℤ) i).map f) ((single _ (.up ℤ) j).map g)) ≫
      (tensorSingleIso M' N' i j).hom =
    (tensorSingleIso M N i j).hom ≫ (singleFunctor _ (i + j)).map (f ⊗ₘ g) := by
  simpa only [Functor.map_comp, tensorHom, tensorSingleIso_hom, Q_map_single_map,
    MonoidalCategory.curriedTensor_map_app, MonoidalCategory.curriedTensor_obj_map,
    MonoidalCategory.tensorHom_def] using
    congrArg (fun u ↦ Q.map u) ((curriedTensor C).mapBifunctorSingleIso_naturality i j f g)

/-- The ordinary tensor of stalks has cohomology only in the sum of the two degrees. -/
theorem isZero_homology_tensor_single (k : ℤ) (hk : k ≠ i + j) :
    Limits.IsZero ((homologyFunctor _ k).obj
      (Q.obj (tensorObj ((single _ (.up ℤ) i).obj M) ((single _ (.up ℤ) j).obj N)))) :=
  (isZero_single_obj_homology _ _ (M ⊗ N) k hk).of_iso
    ((homologyFunctor _ k).mapIso
      (tensorSingleIso M N i j ≪≫ (singleFunctorIsoCompQ _ (i + j)).app _) ≪≫
      (homologyFunctorFactors _ k).app _)

end TauCeti
