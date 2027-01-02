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
# The bicomplex of a simplicial cubical module

A simplicial cubical module `A` has modules `A_{n,m}` of `n`-cubes in simplicial degree `m`.
Normalizing in the cubical direction only, that is, taking the cubes whose faces at `∞` vanish,
gives a bicomplex with the cubical boundary `∂□` and the alternating sum `∂Δ` of the simplicial
faces. Its total complex has in degree `N` the direct sum of the terms with `n + m = N`, and the
differential `∂□ + (-1)ⁿ ∂Δ`.

This file records the bicomplex as a functor of `A`. A morphism `φ` of simplicial cubical modules
induces on the total complexes the map `HomologicalComplex₂.total.map` of its map of bicomplexes.
Cycles on the products of a cube and a simplex over a scheme are an example, see
`TauCeti.AlgebraicGeometry.Chow.mixedCycleModule`.

## Main declarations

* `TauCeti.CubicalModule.simplicialBicomplexFunctor`: the bicomplex;
* `TauCeti.CubicalModule.simplicialBicomplexFunctor_obj_d_f` and
  `TauCeti.CubicalModule.simplicialBicomplexFunctor_obj_X_d`: the two differentials of the
  bicomplex;
* `TauCeti.CubicalModule.total_map_simplicialBicomplexFunctor_map_f_ιTotal_apply`: the map of total
  complexes induced by a morphism, on a summand.
-/

public section

open CategoryTheory HomologicalComplex₂
open scoped Simplicial

universe u v

namespace TauCeti.CubicalModule

variable {R : Type u} [Ring R]

/-- The **bicomplex of a simplicial cubical module**, as a functor. In bidegree `(n, m)` it is the
module of the `n`-cubes in simplicial degree `m` whose faces at `∞` vanish. There is no
normalization in the simplicial direction. -/
@[expose] noncomputable def simplicialBicomplexFunctor : SimplicialObject (CubicalModule.{v} R) ⥤
    HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (SimplicialObject.whiskering _ _).obj normalizedComplexFunctor ⋙
    AlgebraicTopology.alternatingFaceMapComplex _ ⋙ flipFunctor _ _ _

variable {A B : SimplicialObject (CubicalModule.{v} R)}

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

-- This is not a simp lemma: `simp` rewrites its left-hand side by
-- `simplicialBicomplexFunctor_map_f_f`.
/-- In bidegree `(n, m)`, a morphism `φ` of simplicial cubical modules sends a normalized `n`-cube
in simplicial degree `m` to its image under `φ`. -/
lemma simplicialBicomplexFunctor_map_f_f_apply (φ : A ⟶ B) (n m : ℕ)
    (x : (A _⦋m⦌).normalized n) :
    ((simplicialBicomplexFunctor.map φ).f n).f m x =
      (⟨(φ.app (.op ⦋m⦌)).f n x, (φ.app (.op ⦋m⦌)).f_mem_normalized x.property⟩ :
        (B _⦋m⦌).normalized n) :=
  -- The terms of the bicomplex are the modules of normalized cubes by definition
  -- (`simplicialBicomplexFunctor_obj_X_X`), which `rw` does not see in the type of `x`.
  congr($(simplicialBicomplexFunctor_map_f_f φ n m) x).trans
    (normalizedComplexFunctor_map_f_apply _ n x)

/-- The map of total complexes induced by a morphism `φ` of simplicial cubical modules sends a
normalized `n`-cube `x` in simplicial degree `m` to its image under `φ`, in the same summand. -/
@[simp]
lemma total_map_simplicialBicomplexFunctor_map_f_ιTotal_apply (φ : A ⟶ B) (n m N : ℕ)
    (h : n + m = N) (x : (A _⦋m⦌).normalized n) :
    (total.map (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ)).f N
        ((simplicialBicomplexFunctor.obj A).ιTotal (ComplexShape.down ℕ) n m N h x) =
      (simplicialBicomplexFunctor.obj B).ιTotal (ComplexShape.down ℕ) n m N h
        (⟨(φ.app (.op ⦋m⦌)).f n x, (φ.app (.op ⦋m⦌)).f_mem_normalized x.property⟩ :
          (B _⦋m⦌).normalized n) :=
  -- As in `simplicialBicomplexFunctor_map_f_f_apply`, the evaluations are composed as terms.
  congr($(ιTotal_map _ _ (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ) n m N h) x).trans
    (congrArg (fun y : (B _⦋m⦌).normalized n ↦
      (simplicialBicomplexFunctor.obj B).ιTotal (ComplexShape.down ℕ) n m N h y)
        (simplicialBicomplexFunctor_map_f_f_apply φ n m x))

end TauCeti.CubicalModule
