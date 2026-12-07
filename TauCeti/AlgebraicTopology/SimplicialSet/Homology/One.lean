/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Classes of `1`-simplices with equal faces

A `1`-simplex of a simplicial set whose two faces agree is a `1`-cycle of its chain complex, and
so has a class `SSet.ιHomology₁` in first simplicial homology with coefficients in `R`.
This is the analogue in degree one of the vertex classes `SSet.ιHomology₀` in degree zero.
Like them, it is natural in the coefficients (`SSet.ιHomology₁_coefficient_naturality`).
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- The homology class of a `1`-simplex whose two faces agree, a `1`-cycle. -/
def ιHomology₁ (X : SSet.{w}) (s : X _⦋1⦌) (h : X.δ 0 s = X.δ 1 s) :
    R ⟶ X.homology R 1 :=
  (X.chainComplex R).liftCycles (X.ιChainComplex s) 0 (by simp) (by
    rw [ιChainComplex_d, Fin.sum_univ_two, h]
    simp) ≫ (X.chainComplex R).homologyπ 1

/-- The class of a `1`-simplex with equal faces is the homology class of the cycle it defines. -/
lemma ιHomology₁_def (X : SSet.{w}) (s : X _⦋1⦌) (h : X.δ 0 s = X.δ 1 s) :
    ιHomology₁ R X s h = (X.chainComplex R).liftCycles (X.ιChainComplex s) 0 (by simp) (by
      rw [ιChainComplex_d, Fin.sum_univ_two, h]
      simp) ≫ (X.chainComplex R).homologyπ 1 := by
  rw [ιHomology₁]

variable {R} {R' : C} (φ : R ⟶ R')

/-- The class of a `1`-simplex with equal faces is natural in the coefficients. -/
@[reassoc (attr := simp)]
lemma ιHomology₁_coefficient_naturality (X : SSet.{w}) (s : X _⦋1⦌) (h : X.δ 0 s = X.δ 1 s) :
    ιHomology₁ R X s h ≫ HomologicalComplex.homologyMap (((chainComplexFunctor C).map φ).app X) 1 =
      φ ≫ ιHomology₁ R' X s h := by
  simp only [ιHomology₁_def, Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ιChainComplex_chainComplexFunctor_map_app_f]
  rw [← Category.assoc, HomologicalComplex.comp_liftCycles]

end SSet
