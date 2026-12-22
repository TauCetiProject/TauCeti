/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Op
import TauCeti.CategoryTheory.Monoidal.Mono

/-!
# Rectangles in simplicial sets

A map `Δ[2] ⊗ Δ[1] ⟶ C` is a coherent rectangle with three columns and two rows. Omitting one
column gives an inclusion `SSet.rectangle.face` of the square `Δ[1] ⊗ Δ[1]`: omitting column `2`
gives the left square, column `0` the right square, and column `1` the outer square. This file
records the vertices of these squares and their behaviour under reversal of both coordinates.

## Main definitions

* `SSet.rectangle.face`: the inclusion of the square omitting a column.
* `SSet.rectangle.vertex`: the vertex of a rectangle in a given column and row.

## Main results

* `SSet.rectangle.vertex_face`: the vertices of the squares of a rectangle.
* `SSet.rectangle.face_comp_opIso_inv`: reversing both coordinates exchanges the square omitting
  column `i` with the square omitting column `i.rev`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.rectangle

/-- The square in the rectangle obtained by omitting column `i`. -/
noncomputable def face (i : Fin 3) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] :=
  stdSimplex.δ i ⊗ₘ 𝟙 _

/-- The face of the rectangle is the product of the selected edge and the identity of the row. -/
lemma face_def (i : Fin 3) : face.{u} i = stdSimplex.δ i ⊗ₘ 𝟙 _ := (rfl)

/-- Each pair of columns embeds in the rectangle. -/
instance mono_face (i : Fin 3) : Mono (face.{u} i) := by
  rw [face_def, tensorHom_id]
  infer_instance

/-- Reversing both coordinates of the rectangle exchanges the square omitting column `i` with the
square omitting column `i.rev`. -/
@[reassoc]
lemma face_comp_opIso_inv (i : Fin 3) :
    face.{u} i ≫ (prodStdSimplex.opIso 2 1).inv =
      (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map (face i.rev) := by
  rw [← cancel_epi (prodStdSimplex.opIso 1 1).hom, ← cancel_mono (prodStdSimplex.opIso 2 1).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id]
  have h : stdSimplex.{u}.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
    simpa only [CosimplicialObject.δ, SimplexCategory.rev_map_δ] using
      stdSimplex.map_comp_opIso_inv.{u} (SimplexCategory.δ i)
  have hd : opFunctor.map (stdSimplex.δ i.rev) ≫ (stdSimplex.opIso.{u} ⦋2⦌).hom =
      (stdSimplex.opIso ⦋1⦌).hom ≫ stdSimplex.δ i :=
    ((Iso.eq_inv_comp _).1 (((Iso.comp_inv_eq _).1 h).trans (Category.assoc _ _ _))).symm
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, face_def, tensorHom_fst, prodStdSimplex.opIso_hom_fst_assoc,
      prodStdSimplex.opIso_hom_fst, ← CategoryTheory.Functor.map_comp_assoc,
      CategoryTheory.Functor.map_comp, hd]
  · simp [face_def, ← CategoryTheory.Functor.map_comp_assoc]

/-- The vertex in column `a` and row `b` of a coherent rectangle. -/
noncomputable def vertex {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (a : Fin 3) (b : Fin 2) :
    C _⦋0⦌ :=
  yonedaEquiv (lift (const (stdSimplex.const 2 a _)) (const (stdSimplex.const 1 b _)) ≫ p)

/-- The vertex in a specified column and row is the image of the corresponding product vertex. -/
lemma vertex_def {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (a : Fin 3) (b : Fin 2) :
    vertex p a b =
      yonedaEquiv (lift (const (stdSimplex.const 2 a _)) (const (stdSimplex.const 1 b _)) ≫ p) :=
  (rfl)

/-- The vertices of any of the three squares of a rectangle are its vertices in the selected
columns. -/
@[simp]
lemma vertex_face {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (i : Fin 3) (a b : Fin 2) :
    square.vertex (face i ≫ p) a b = vertex p (i.succAbove a) b := by
  rw [square.vertex_def, vertex_def, face_def, ← stdSimplex.const_const_eq_δ_rev,
    ← stdSimplex.const_const_eq_δ_rev, ← Category.assoc, lift_map,
    stdSimplex.const_comp_δ, Category.comp_id]

/-- If the right square of a rectangle is the transpose of `τ`, its outer square has the same final
vertex as `τ`. -/
lemma vertex_face_one_one_one {C : SSet.{u}} {p : Δ[2] ⊗ Δ[1] ⟶ C} {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hp : face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    square.vertex (face 1 ≫ p) 1 1 = square.vertex τ 1 1 := by
  have h : (1 : Fin 3).succAbove 1 = (0 : Fin 3).succAbove 1 := by decide
  rw [← square.vertex_flip τ 1 1, ← hp, vertex_face, vertex_face, h]

/-- The corners of the outer square of a rectangle whose left square is `σ` and whose right square
is the transpose of `τ` are the vertices `(0, 1)` of `τ` and of `σ`. -/
lemma corners_face_one {C : SSet.{u}} {p : Δ[2] ⊗ Δ[1] ⟶ C} {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}
    (hσ : face 2 ≫ p = σ) (hτ : face 0 ≫ p = (β_ _ _).hom ≫ τ)
    (hb : square.vertex σ 0 1 = b) (ha : square.vertex τ 0 1 = a) :
    square.corners (face 1 ≫ p) = boundary.descOne a b := by
  have h₁ : (1 : Fin 3).succAbove 1 = (0 : Fin 3).succAbove 1 := by decide
  have h₂ : (1 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 0 := by decide
  rw [square.corners_def, ← ha, ← hb, ← square.vertex_flip τ 1 0, ← hτ, ← hσ, vertex_face,
    vertex_face, vertex_face, vertex_face, h₁, h₂]

end SSet.rectangle
