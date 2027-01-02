/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero

/-!
# Weak equivalences of pointed simplicial sets

The two vertices of the smash unit lie in distinct connected components. Hence a map to
the smash unit from the initial pointed simplicial set cannot induce a weak equivalence
on underlying simplicial sets.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

open TauCeti TauCeti.PointedSSet

/-- The two vertices of the smash unit represent distinct connected components. -/
lemma TauCeti.PointedSSet.π₀_mk_point_ne_mk_tensorUnitSimplex :
    SSet.π₀.mk ((𝟙_ PointedSSet.{u}).point (Opposite.op (SimplexCategory.mk 0))) ≠
      SSet.π₀.mk (tensorUnitSimplex.{u} (Opposite.op (SimplexCategory.mk 0))) := by
  classical
  intro h
  let discr : (𝟙_ PointedSSet.{u}).right ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) :=
    { app := fun m ↦ ↾fun y ↦ ULift.up (decide (y = tensorUnitSimplex m))
      naturality := fun m l g ↦ by
        ext y
        rcases eq_point_or_eq_tensorUnitSimplex y with rfl | rfl <;> simp [eq_comm] }
  have hd := congrArg (SSet.homConstEquiv _ _ discr) h
  rw [SSet.homConstEquiv_apply_mk, SSet.homConstEquiv_apply_mk] at hd
  simp [discr, eq_comm] at hd

/-- No map from the point to the pointed zero-sphere is a weak equivalence, since it misses
the non-basepoint component. -/
lemma CategoryTheory.Limits.IsInitial.not_weakEquivalence_right_to_unit
    {K : PointedSSet.{u}} (hK : IsInitial K)
    (f : K ⟶ 𝟙_ PointedSSet.{u}) : ¬WeakEquivalence f.right := by
  intro hf
  let T := 𝟙_ PointedSSet.{u}
  let n := Opposite.op (SimplexCategory.mk 0)
  obtain ⟨c, hc⟩ := (SSet.bijective_mapπ₀_of_weakEquivalence f.right).surjective
    (SSet.π₀.mk (tensorUnitSimplex n))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have he : f = Under.homMk (SSet.stdSimplex.isTerminalObj₀.from K.right ≫ T.hom)
      (by rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (K.hom ≫ SSet.stdSimplex.isTerminalObj₀.from K.right) (𝟙 _)]; simp) :=
    hK.hom_ext _ _
  have hpt : f.right.app n x = T.point n := by
    rw [he]
    exact hom_app T _ _
  rw [hpt] at hc
  exact π₀_mk_point_ne_mk_tensorUnitSimplex hc
