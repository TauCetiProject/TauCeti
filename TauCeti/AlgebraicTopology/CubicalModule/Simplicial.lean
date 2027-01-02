/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import TauCeti.AlgebraicTopology.CubicalModule.Normalized
import TauCeti.AlgebraicTopology.SimplicialObject.TotalComplex

/-!
# The total complex of a simplicial cubical module

A simplicial cubical module `A` has modules `A_{n,m}` of `n`-cubes in simplicial degree `m`.
Normalizing in the cubical direction only, that is, taking the cubes whose faces at `1` vanish,
gives a bicomplex with the cubical boundary `∂□` and the alternating sum `∂Δ` of the simplicial
faces. Its total complex has in degree `N` the direct sum of the terms with `n + m = N`, and the
differential `∂□ + (-1)ⁿ ∂Δ`.

This file records both constructions as functors of `A`. Cycles on the products of a cube and a
simplex over a scheme are an example, see `TauCeti.AlgebraicGeometry.Chow.mixedCycleModule`.

## Main declarations

* `TauCeti.CubicalModule.simplicialBicomplexFunctor` and
  `TauCeti.CubicalModule.simplicialTotalFunctor`: the bicomplex and its total complex;
* `TauCeti.CubicalModule.simplicialBicomplexFunctor_obj_d_f` and
  `TauCeti.CubicalModule.simplicialBicomplexFunctor_obj_X_d`: the two differentials of the
  bicomplex;
* `TauCeti.CubicalModule.normalizedComplexFunctor_map_app_comp_rowZeroι` and
  `TauCeti.CubicalModule.simplicialBicomplexFunctor_map_f_comp_columnZeroι`: naturality of the
  inclusions of the row `0` and of the column `0`.
-/

public section

open CategoryTheory HomologicalComplex₂
open scoped Simplicial

universe u v

namespace TauCeti.CubicalModule

variable {R : Type u} [Ring R]

/-- The **bicomplex of a simplicial cubical module**, as a functor. In bidegree `(n, m)` it is the
module of the `n`-cubes in simplicial degree `m` whose faces at `1` vanish. There is no
normalization in the simplicial direction. -/
@[expose] noncomputable def simplicialBicomplexFunctor : SimplicialObject (CubicalModule.{v} R) ⥤
    HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (SimplicialObject.whiskering _ _).obj normalizedComplexFunctor ⋙
    AlgebraicTopology.alternatingFaceMapComplex _ ⋙ flipFunctor _ _ _

-- This is not written as a composite with `HomologicalComplex₂.totalFunctor`, which is not
-- implicit-reducible: `simp` has to identify the objects of this functor with total complexes in
-- order to use `ιTotal_simplicialTotalFunctor_map_f`.
/-- The **total complex of a simplicial cubical module**, as a functor: the total complex of its
bicomplex. -/
@[expose, implicit_reducible] noncomputable def simplicialTotalFunctor :
    SimplicialObject (CubicalModule.{v} R) ⥤ ChainComplex (ModuleCat.{v} R) ℕ where
  obj A := (simplicialBicomplexFunctor.obj A).total (ComplexShape.down ℕ)
  map φ := total.map (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ)

variable {A B : SimplicialObject (CubicalModule.{v} R)}

/-- The total complex functor sends a simplicial cubical module to the total complex of its
bicomplex. -/
lemma simplicialTotalFunctor_obj (A : SimplicialObject (CubicalModule.{v} R)) :
    simplicialTotalFunctor.obj A =
      (simplicialBicomplexFunctor.obj A).total (ComplexShape.down ℕ) :=
  (rfl)

/-- The total complex functor sends a morphism of simplicial cubical modules to the map of total
complexes induced by the map of bicomplexes. -/
lemma simplicialTotalFunctor_map (φ : A ⟶ B) :
    simplicialTotalFunctor.map φ =
      total.map (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ) :=
  (rfl)

/-- The term of bidegree `(n, m)` consists of the normalized `n`-cubes in simplicial degree `m`. -/
@[simp]
lemma simplicialBicomplexFunctor_obj_X_X (A : SimplicialObject (CubicalModule.{v} R)) (n m : ℕ) :
    ((simplicialBicomplexFunctor.obj A).X n).X m = ModuleCat.of R ((A _⦋m⦌).normalized n) :=
  (rfl)

/-- The differential in the cubical direction is the cubical boundary. -/
lemma simplicialBicomplexFunctor_obj_d_f (A : SimplicialObject (CubicalModule.{v} R)) (n m : ℕ) :
    ((simplicialBicomplexFunctor.obj A).d (n + 1) n).f m =
      ModuleCat.ofHom ((A _⦋m⦌).normalizedBoundary n) :=
  -- The bicomplex is a flipped bicomplex, whose rows are the normalized complexes by definition of
  -- the whiskering and of the alternating face map complex. `rw` does not see this in the types of
  -- the morphisms, so the two lemmas are composed up to unfolding these definitions.
  (flip_d_f _ (n + 1) n m).trans ((A _⦋m⦌).normalizedComplex_d n)

/-- The differential in the simplicial direction is the alternating sum of the simplicial faces. -/
lemma simplicialBicomplexFunctor_obj_X_d (A : SimplicialObject (CubicalModule.{v} R)) (n m : ℕ) :
    ((simplicialBicomplexFunctor.obj A).X n).d (m + 1) m =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (normalizedComplexFunctor.map (A.δ i)).f n :=
  -- The objects in the types unfold as in `simplicialBicomplexFunctor_obj_d_f`.
  (SimplicialObject.alternatingFaceMapComplex_obj_d_f _ m n).trans <|
    Finset.sum_congr rfl fun i _ ↦ congr(_ • ($(SimplicialObject.whiskering_obj_obj_δ _
      normalizedComplexFunctor A i)).f n)

/-- In bidegree `(n, m)`, a morphism of simplicial cubical modules is given by its component on the
`n`-cubes in simplicial degree `m`. -/
@[simp]
lemma simplicialBicomplexFunctor_map_f_f (φ : A ⟶ B) (n m : ℕ) :
    ((simplicialBicomplexFunctor.map φ).f n).f m =
      (normalizedComplexFunctor.map (φ.app (.op ⦋m⦌))).f n :=
  (rfl)

/-- On the summand of bidegree `(n, m)`, the map of total complexes is given by the component of the
map of bicomplexes, that is, by the component on the `n`-cubes in simplicial degree `m`
(`simplicialBicomplexFunctor_map_f_f`). -/
@[reassoc (attr := simp)]
lemma ιTotal_simplicialTotalFunctor_map_f (φ : A ⟶ B) (n m N : ℕ) (h : n + m = N) :
    (simplicialBicomplexFunctor.obj A).ιTotal (ComplexShape.down ℕ) n m N h ≫
        (simplicialTotalFunctor.map φ).f N =
      ((simplicialBicomplexFunctor.map φ).f n).f m ≫
        (simplicialBicomplexFunctor.obj B).ιTotal (ComplexShape.down ℕ) n m N h :=
  ιTotal_map _ _ _ _ _ _ _ _

/-- The inclusion of the cubical axis, that is, of the normalized complex in simplicial degree `0`
as the row `0` of the bicomplex, is natural in the simplicial cubical module. -/
@[reassoc]
lemma normalizedComplexFunctor_map_app_comp_rowZeroι (φ : A ⟶ B) :
    normalizedComplexFunctor.map (φ.app (.op ⦋0⦌)) ≫ (simplicialBicomplexFunctor.obj B).rowZeroι =
      (simplicialBicomplexFunctor.obj A).rowZeroι ≫ simplicialTotalFunctor.map φ :=
  -- The row `0` of the bicomplex is the normalized complex in simplicial degree `0`, by definition.
  rowZeroι_naturality (simplicialBicomplexFunctor.map φ)

/-- The inclusion of the simplicial axis, that is, of the column `0` of the bicomplex, is natural in
the simplicial cubical module. -/
@[reassoc]
lemma simplicialBicomplexFunctor_map_f_comp_columnZeroι (φ : A ⟶ B) :
    (simplicialBicomplexFunctor.map φ).f 0 ≫ (simplicialBicomplexFunctor.obj B).columnZeroι =
      (simplicialBicomplexFunctor.obj A).columnZeroι ≫ simplicialTotalFunctor.map φ :=
  columnZeroι_naturality _ _

end TauCeti.CubicalModule
