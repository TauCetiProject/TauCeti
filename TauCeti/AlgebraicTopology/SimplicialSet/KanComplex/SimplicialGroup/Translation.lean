/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic

/-!
# Vertex translation of simplicial modules

On the underlying simplicial set, adding the degeneracies of a fixed vertex is a simplicial
automorphism. It sends zero to the chosen vertex and commutes with maps of simplicial modules.
-/

public section

open CategoryTheory Simplicial

namespace CategoryTheory.SimplicialObject

universe u

variable {R : Type*} [Ring R]

/-- Translation by a vertex on the underlying simplicial set of a simplicial module. -/
def vertexTranslation (M : SimplicialObject (ModuleCat.{u} R)) (x : M _⦋0⦌) :
    (M ⋙ forget (ModuleCat R) : SSet) ≅ (M ⋙ forget (ModuleCat R) : SSet) where
  hom :=
    { app := fun Δ ↦ ↾fun (a : M.obj Δ) ↦
        a + M.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
      naturality := by
        intro Δ Δ' θ
        ext a
        dsimp
        rw [map_add, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rw [show (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ≫ θ =
          (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op from
            congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero _)] }
  inv :=
    { app := fun Δ ↦ ↾fun (a : M.obj Δ) ↦
        a - M.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
      naturality := by
        intro Δ Δ' θ
        ext a
        dsimp
        rw [map_sub, ← CategoryTheory.comp_apply, ← Functor.map_comp]
        rw [show (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ≫ θ =
          (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op from
            congrArg Quiver.Hom.op (SimplexCategory.eq_const_to_zero _)] }
  hom_inv_id := by ext Δ a; exact add_sub_cancel_right (G := M.obj Δ) a _
  inv_hom_id := by ext Δ a; exact sub_add_cancel (G := M.obj Δ) a _

/-- Translation adds the degeneracy of the translating vertex in each simplex degree. -/
@[simp]
theorem vertexTranslation_hom_app_apply (M : SimplicialObject (ModuleCat.{u} R))
    (x : M _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : M.obj Δ) :
    (dsimp% only [Functor.comp_obj] (M.vertexTranslation x).hom.app Δ a) =
      a + M.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

/-- Inverse translation subtracts the degeneracy of the translating vertex. -/
@[simp]
theorem vertexTranslation_inv_app_apply (M : SimplicialObject (ModuleCat.{u} R))
    (x : M _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (a : M.obj Δ) :
    (dsimp% only [Functor.comp_obj] (M.vertexTranslation x).inv.app Δ a) =
      a - M.map (Δ.unop.const ⦋0⦌ 0).op x := by
  rfl

/-- Translation sends the zero vertex to the translating vertex. -/
theorem vertexTranslation_hom_app_zero (M : SimplicialObject (ModuleCat.{u} R)) (x : M _⦋0⦌) :
    (M.vertexTranslation x).hom.app _ (0 : M _⦋0⦌) = x := by
  rw [vertexTranslation_hom_app_apply]
  simp [SimplexCategory.const_eq_id]

/-- Vertex translation commutes with maps of simplicial modules. -/
theorem vertexTranslation_hom_naturality {M N : SimplicialObject (ModuleCat.{u} R)}
    (f : M ⟶ N) (x : M _⦋0⦌) :
    (M.vertexTranslation x).hom ≫ Functor.whiskerRight f (forget (ModuleCat R)) =
      Functor.whiskerRight f (forget (ModuleCat R)) ≫ (N.vertexTranslation (f.app _ x)).hom := by
  ext Δ a
  -- Evaluate the compositions in the underlying simplicial sets.
  change f.app Δ ((M.vertexTranslation x).hom.app Δ a) =
    (N.vertexTranslation (f.app _ x)).hom.app Δ (f.app Δ a)
  rw [vertexTranslation_hom_app_apply, vertexTranslation_hom_app_apply, map_add, add_right_inj]
  exact ConcreteCategory.congr_hom (f.naturality (Δ.unop.const ⦋0⦌ 0).op) x

end CategoryTheory.SimplicialObject
