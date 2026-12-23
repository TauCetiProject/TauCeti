/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Op.Faces

/-!
# Opposites of composites of simplicial homotopies

Reversing a simplicial homotopy (`SSet.Homotopy.op`) commutes with precomposition and
postcomposition. A two-simplex of maps `A ⊗ Δ[2] ⟶ B` exhibits one homotopy as a composite of two
others, and passing to opposites exchanges the two homotopies being composed.

## Main results

* `SSet.Homotopy.op_precomp`, `SSet.Homotopy.op_postcomp`: reversal commutes with composition of a
  homotopy with a map.
* `SSet.ihomEdgeEquiv_id_h`: a degenerate edge of the internal hom is a constant homotopy.
* `SSet.Homotopy.exists_triangle_op`, `SSet.Homotopy.exists_triangle_id_op`: two-simplices of
  homotopies on opposite simplicial sets.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open scoped Simplicial

universe w

namespace SSet

variable {X Z : SSet.{w}} (f : X ⟶ Z)

/-- The homotopy given by a degenerate edge is constant on the interval. -/
lemma ihomEdgeEquiv_id_h :
    (ihomEdgeEquiv f f (Edge.id _)).h = fst X Δ[1] ≫ f := by
  rw [ihomEdgeEquiv_apply_h, Edge.id_edge, σ_zero_ihomObj₀Equiv_symm,
    Equiv.symm_apply_apply, uncurry_curry]

namespace Homotopy

variable {X Y E : SSet.{w}} {f g : X ⟶ Y}

/-- Reversing a homotopy commutes with precomposition. -/
@[simp]
lemma op_precomp (H : Homotopy f g) (k : E ⟶ X) :
    (H.precomp k).op = H.op.precomp (opFunctor.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [op_h, precomp_h, precomp_h, op_h, opFunctor.map_comp, opFunctor_map_whiskerRight]
  -- The composites pass through `(X ⊗ Δ[1]).op`, which is by definition `X.op ⊗ Δ[1].op`.
  exact (whisker_exchange_assoc (opFunctor.map k) (stdSimplex.opIso ⦋1⦌).inv
    (opFunctor.map H.h)).symm

/-- Reversing a homotopy commutes with postcomposition. -/
@[simp]
lemma op_postcomp (H : Homotopy f g) (k : Y ⟶ E) :
    (H.postcomp k).op = H.op.postcomp (opFunctor.map k) := by
  apply RelativeMorphism.Homotopy.ext
  rw [op_h, postcomp_h, postcomp_h, op_h, opFunctor.map_comp]
  -- The composites pass through `(X ⊗ Δ[1]).op`, which is by definition `X.op ⊗ Δ[1].op`.
  exact (Category.assoc _ _ _).symm

variable {A B : SSet.{w}} {f g : A ⟶ B}

/-- Passing to opposite simplicial sets reverses the two-simplex witnessing a composition
of natural transformations. -/
lemma exists_triangle_op {k : A ⟶ B} (H : Homotopy f g) (J : Homotopy g k) (N : Homotopy f k)
    (h : ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = N.h) :
    ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T = N.op.h := by
  obtain ⟨T, h₂, h₀, h₁⟩ := h
  have hface (i : Fin 3) : A.op ◁ stdSimplex.δ i ≫
      A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T =
      A.op ◁ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (A ◁ stdSimplex.δ i.rev ≫ T) := by
    rw [opFunctor.map_comp, opFunctor_map_whiskerLeft]
    -- The composites pass through `(A ⊗ Δ[2]).op`, which is by definition `A.op ⊗ Δ[2].op`.
    erw [← whiskerLeft_comp_assoc, stdSimplex.δ_comp_opIso_inv, whiskerLeft_comp_assoc]
  refine ⟨A.op ◁ (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map T, ?_, ?_, ?_⟩
  · rw [hface, show (2 : Fin 3).rev = 0 from rfl, h₀, op_h]
  · rw [hface, show (0 : Fin 3).rev = 2 from rfl, h₂, op_h]
  · rw [hface, show (1 : Fin 3).rev = 1 from rfl, h₁, op_h]

/-- On passing to opposites, a two-simplex with constant long side has constant long side
and its two short sides exchange roles. -/
lemma exists_triangle_id_op (H : Homotopy f g) (J : Homotopy g f)
    (h : ∃ T : A ⊗ Δ[2] ⟶ B, A ◁ stdSimplex.δ 2 ≫ T = H.h ∧
      A ◁ stdSimplex.δ 0 ≫ T = J.h ∧ A ◁ stdSimplex.δ 1 ≫ T = fst A Δ[1] ≫ f) :
    ∃ T : A.op ⊗ Δ[2] ⟶ B.op, A.op ◁ stdSimplex.δ 2 ≫ T = J.op.h ∧
      A.op ◁ stdSimplex.δ 0 ≫ T = H.op.h ∧ A.op ◁ stdSimplex.δ 1 ≫ T =
        fst A.op Δ[1] ≫ opFunctor.map f := by
  let N := ihomEdgeEquiv f f (Edge.id _)
  obtain ⟨T, h₂, h₀, h₁⟩ := exists_triangle_op H J N (by simpa only [N, ihomEdgeEquiv_id_h] using h)
  refine ⟨T, h₂, h₀, h₁.trans ?_⟩
  rw [op_h, ihomEdgeEquiv_id_h, opFunctor.map_comp, opFunctor_map_fst]
  -- The composites pass through `(A ⊗ Δ[1]).op`, which is by definition `A.op ⊗ Δ[1].op`.
  exact whiskerLeft_fst_assoc _ _ _

end Homotopy

end SSet
