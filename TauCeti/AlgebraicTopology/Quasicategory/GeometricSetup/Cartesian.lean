/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Base change preserves admissibility and pullbacks

In the cube over an edge in the indexing simplicial set, the component squares and
the face over the constant family are Cartesian. Hence the naturality square of
the projection is Cartesian. This both computes the base change of a morphism
and proves preservation of pullbacks.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.BaseChangeFamily

variable {C A : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)} {x y : C _⦋0⦌}
  {U : A ⟶ C} {H : Homotopy U (const y)} {f : C.Edge x y} (B : BaseChangeFamily H f)

/-- The projection out of a family of pullbacks is a Cartesian transformation. -/
theorem isCartesian_projection : B.projection.IsCartesian := by
  intro e
  let p : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (fst _ _ ≫ fst _ _ ≫ e) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ B.square
  have h (i : Fin 2) : IsPullbackSquare (cube.faceFst p i) := by
    have hi : cube.faceFst p i = B.atObj (e.app _ (stdSimplex.obj₀Equiv.symm i)) := by
      unfold cube.faceFst p atObj
      rw [comp_lift_assoc, comp_lift, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        lift_fst_assoc, lift_snd, whiskerRight_snd, const_comp, comp_const, Category.comp_id]
      rfl
    rw [hi]
    exact B.cartesian _
  have h₁ : IsPullbackSquare (cube.faceSnd p 1) := by
    have h₁ : cube.faceSnd p 1 = e ▷ Δ[1] ≫
        A ◁ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ B.square := rfl
    rw [h₁, B.right, whiskerRight_snd_assoc]
    exact square.isPullbackSquare_snd_comp _
  exact (cube.isPullbackSquare_face_iff p (h 1) h₁).mp (h 0)

/-- A pullback square in the original diagram stays a pullback square. -/
lemma isPullbackSquare_diagram {s : Δ[1] ⊗ Δ[1] ⟶ A} (hs : IsPullbackSquare (s ≫ U)) :
    IsPullbackSquare (s ≫ B.diagram) :=
  B.isCartesian_projection.isPullbackSquare hs

/-- An admissible edge of the original diagram stays admissible after base change. -/
lemma diagram_mem (hE : IsGeometricSetup C E) {e : A _⦋1⦌} (he : U.app _ e ∈ E) :
    B.diagram.app _ e ∈ E := by
  let a := yonedaEquiv.symm e
  have h := B.isCartesian_projection a
  have ht : (square.edgeFst (a ▷ Δ[1] ≫ B.projection.h) 1).edge = U.app _ e := by
    rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁,
      Category.id_comp, ι₁_comp_assoc, B.projection.h₁, yonedaEquiv_comp]
    exact congrArg (U.app _) (Equiv.apply_symm_apply _ _)
  have hu := hE.mem_of_isPullbackSquare h (by rwa [ht])
  rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀,
    Category.id_comp, ι₀_comp_assoc, B.projection.h₀, yonedaEquiv_comp] at hu
  exact (congrArg (B.diagram.app _) (Equiv.apply_symm_apply _ e)) ▸ hu

end SSet.BaseChangeFamily
