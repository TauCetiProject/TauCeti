/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Simplices of a pullback of simplicial sets

Limits of simplicial sets are computed degreewise, so an `n`-simplex of the pullback of
`f : X ⟶ Z` and `g : Y ⟶ Z` is a pair of an `n`-simplex of `X` and an `n`-simplex of `Y` with the
same image in `Z`. This file states it for Mathlib's chosen pullback `pullback f g`, whose simplices
have no useful definitional description: pairs give simplices, simplices are determined by their two
projections, and the simplicial operators act on both components.

## Main declarations

* `SSet.pullbackMk`: the simplex of `pullback f g` given by a compatible pair of simplices.
* `SSet.fst_app_pullbackMk`, `SSet.snd_app_pullbackMk`: its two projections.
* `SSet.pullback_app_ext`: a simplex of `pullback f g` is determined by its two projections.
* `SSet.map_pullbackMk`: the simplicial operators act componentwise.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

variable {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The simplex of `pullback f g` given by a simplex `x` of `X` and a simplex `y` of `Y` with the
same image in `Z`. -/
noncomputable def pullbackMk {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (h : f.app _ x = g.app _ y) :
    (pullback f g) _⦋n⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) (by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]))

@[simp]
lemma fst_app_pullbackMk {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (h : f.app _ x = g.app _ y) :
    (pullback.fst f g).app _ (pullbackMk x y h) = x := by
  rw [pullbackMk, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

@[simp]
lemma snd_app_pullbackMk {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (h : f.app _ x = g.app _ y) :
    (pullback.snd f g).app _ (pullbackMk x y h) = y := by
  rw [pullbackMk, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A simplex of `pullback f g` is determined by its two projections. -/
lemma pullback_app_ext {n : SimplexCategoryᵒᵖ} {x y : (pullback f g).obj n}
    (h₁ : (pullback.fst f g).app n x = (pullback.fst f g).app n y)
    (h₂ : (pullback.snd f g).app n x = (pullback.snd f g).app n y) : x = y :=
  Types.ext_of_isPullback ((IsPullback.of_hasPullback f g).map (SSet.evaluation.obj n)) h₁ h₂

/-- The simplicial operators act componentwise on the simplices of a pullback. -/
@[simp]
lemma map_pullbackMk {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (y : Y _⦋n⦌)
    (h : f.app _ x = g.app _ y) :
    (pullback f g).map a.op (pullbackMk x y h) = pullbackMk (X.map a.op x) (Y.map a.op y)
      (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]) := by
  refine pullback_app_ext ?_ ?_
  · rw [NatTrans.naturality_apply, fst_app_pullbackMk, fst_app_pullbackMk]
  · rw [NatTrans.naturality_apply, snd_app_pullbackMk, snd_app_pullbackMk]

end SSet
