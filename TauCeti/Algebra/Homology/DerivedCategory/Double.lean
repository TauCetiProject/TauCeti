/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.ComplexShape.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

/-!
# Two-term resolutions in the derived category

A short exact sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0` in an abelian category resolves `Z` by the two-term
complex `X ⟶ Y`. In the derived category, `Z` placed in degree `j` is therefore isomorphic to the
complex `X ⟶ Y` in the degrees `j - 1` and `j`
(`CategoryTheory.ShortComplex.ShortExact.singleIsoDouble`). The isomorphism is induced by the
projection `Y ⟶ Z` (`CategoryTheory.ShortComplex.ShortExact.singleIsoDouble_inv`) and is natural in
the short exact sequence
(`CategoryTheory.ShortComplex.ShortExact.singleIsoDouble_hom_naturality`).
-/

public section

open CategoryTheory DerivedCategory HomologicalComplex

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S S' : ShortComplex C} {i j : ℤ}

/-- For a short exact sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`, the object `Z` in degree `j` is isomorphic in
the derived category to the two-term complex `X ⟶ Y` in the degrees `i` and `j = i + 1`. -/
noncomputable def singleIsoDouble (hS : S.ShortExact) (hij : (ComplexShape.up ℤ).Rel i j) :
    (singleFunctor C j).obj S.X₃ ≅ Q.obj (HomologicalComplex.double S.f hij) :=
  have := hS.quasiIso_doubleToSingle hij (ComplexShape.ne_of_up_rel hij)
  (singleFunctorIsoCompQ C j).app S.X₃ ≪≫
    (asIso (Q.map (doubleToSingle hij (ComplexShape.ne_of_up_rel hij) S.f S.g S.zero))).symm

/-- The isomorphism `singleIsoDouble` is induced by the projection `Y ⟶ Z`. -/
@[simp]
theorem singleIsoDouble_inv (hS : S.ShortExact) (hij : (ComplexShape.up ℤ).Rel i j) :
    (hS.singleIsoDouble hij).inv =
      Q.map (doubleToSingle hij (ComplexShape.ne_of_up_rel hij) S.f S.g S.zero) ≫
        (singleFunctorIsoCompQ C j).inv.app S.X₃ := by
  simp [singleIsoDouble]

/-- The isomorphism `singleIsoDouble` is natural in the short exact sequence. -/
@[reassoc]
theorem singleIsoDouble_hom_naturality (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S')
    (hij : (ComplexShape.up ℤ).Rel i j) :
    (singleFunctor C j).map φ.τ₃ ≫ (hS'.singleIsoDouble hij).hom =
      (hS.singleIsoDouble hij).hom ≫
        Q.map (doubleMap hij (ComplexShape.ne_of_up_rel hij) φ.τ₁ φ.τ₂ φ.comm₁₂) := by
  have hne := ComplexShape.ne_of_up_rel hij
  -- the inverses are natural, since `doubleToSingle` and `singleFunctorIsoCompQ` are
  have h : (hS.singleIsoDouble hij).inv ≫ (singleFunctor C j).map φ.τ₃ =
      Q.map (doubleMap hij hne φ.τ₁ φ.τ₂ φ.comm₁₂) ≫ (hS'.singleIsoDouble hij).inv := by
    have hs : (singleFunctorIsoCompQ C j).inv.app S.X₃ ≫ (singleFunctor C j).map φ.τ₃ =
        Q.map ((single C (.up ℤ) j).map φ.τ₃) ≫ (singleFunctorIsoCompQ C j).inv.app S'.X₃ :=
      ((singleFunctorIsoCompQ C j).inv.naturality φ.τ₃).symm
    rw [singleIsoDouble_inv, singleIsoDouble_inv, Category.assoc, hs, ← Functor.map_comp_assoc,
      ← doubleMap_doubleToSingle hij hne S.f S.g S.zero S'.zero φ.τ₁ φ.τ₂ φ.comm₁₂ φ.τ₃ φ.comm₂₃,
      Functor.map_comp_assoc]
  rw [← cancel_epi (hS.singleIsoDouble hij).inv, reassoc_of% h]
  simp only [Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

end CategoryTheory.ShortComplex.ShortExact
