/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
public import TauCeti.Algebra.Homology.Monoidal.Tensor.LocalizedSingle

/-!
# Derived tensor products of stalks

Suppose an abelian monoidal category with additive tensoring is braided, has the
graded tensor products and associativity comparisons for complexes, and its K-flat
inclusion defines a left derivability structure.
When the counit is invertible on stalks in degrees `i` and `j`, their derived tensor is
the stalk of the tensor product in degree `i + j`. The comparison uses the derived
counit and `TauCeti.tensorSingleIso`. It is natural in both inputs. K-flatness of either
stalk suffices, in particular flatness of either module for modules over a commutative ring.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory HomologicalComplex
open scoped MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ W X Y Z : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  (M N : C) (i j : ℤ)
  [IsIso (((derivedTensorCounit C).app ((single _ (.up ℤ) i).obj M)).app
    ((single _ (.up ℤ) j).obj N))]

/-- The counit identifies the derived and ordinary stalk tensors wherever it is invertible. -/
def derivedTensorSingleIso :
    ((derivedTensor C).obj ((singleFunctor _ i).obj M)).obj
      ((singleFunctor _ j).obj N) ≅ (singleFunctor _ (i + j)).obj (M ⊗ N) :=
  ((derivedTensor C).mapIso ((singleFunctorIsoCompQ _ i).app M)).app _ ≪≫
    ((derivedTensor C).obj _).mapIso ((singleFunctorIsoCompQ _ j).app N) ≪≫
    asIso (((derivedTensorCounit C).app ((single _ (.up ℤ) i).obj M)).app
      ((single _ (.up ℤ) j).obj N)) ≪≫
    tensorSingleIso M N i j

@[simp]
lemma derivedTensorSingleIso_hom :
    (derivedTensorSingleIso M N i j).hom =
      ((derivedTensorCounit C).app ((single _ (.up ℤ) i).obj M)).app
        ((single _ (.up ℤ) j).obj N) ≫
      (tensorSingleIso M N i j).hom := by
  simp [derivedTensorSingleIso, singleFunctorIsoCompQ_hom_app]

@[simp]
lemma derivedTensorSingleIso_inv :
    (derivedTensorSingleIso M N i j).inv =
      (tensorSingleIso M N i j).inv ≫
      inv (((derivedTensorCounit C).app ((single _ (.up ℤ) i).obj M)).app
        ((single _ (.up ℤ) j).obj N)) := by
  simp [derivedTensorSingleIso, singleFunctorIsoCompQ_inv_app,
    singleFunctor, CochainComplex.singleFunctor]

variable {M N} in
/-- Naturality of the derived stalk comparison at pairs where the counit is invertible. -/
@[reassoc]
lemma _root_.Int.derivedTensorSingleIso_naturality {M' N' : C}
    [IsIso (((derivedTensorCounit C).app ((single _ (.up ℤ) i).obj M')).app
      ((single _ (.up ℤ) j).obj N'))] (f : M ⟶ M') (g : N ⟶ N') :
    ((derivedTensor C).map ((singleFunctor _ i).map f)).app ((singleFunctor _ j).obj N) ≫
      ((derivedTensor C).obj ((singleFunctor _ i).obj M')).map ((singleFunctor _ j).map g) ≫
      (derivedTensorSingleIso M' N' i j).hom =
    (derivedTensorSingleIso M N i j).hom ≫ (singleFunctor _ (i + j)).map (f ⊗ₘ g) := by
  rw [derivedTensorSingleIso_hom, derivedTensorSingleIso_hom,
    Category.assoc, ← Int.tensorSingleIso_naturality]
  simpa only [Q_map_single_map, Q_obj_single_obj, tensorHom_eq_mapBifunctorMap, tensorHom] using
    derivedTensorCounit_naturality_assoc ((single _ (.up ℤ) i).map f)
      ((single _ (.up ℤ) j).map g) (tensorSingleIso M' N' i j).hom

end TauCeti
