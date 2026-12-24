/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Op.Faces
import TauCeti.CategoryTheory.Monoidal.Mono

/-!
# Rectangles in simplicial sets

A map `Δ[2] ⊗ Δ[1] ⟶ C` is a coherent rectangle with three columns and two rows. Omitting one
column gives an inclusion `SSet.rectangle.face` of the square `Δ[1] ⊗ Δ[1]`: omitting column `2`
gives the left square, column `0` the right square, and column `1` the outer square. This file
records the vertices and edges of these squares and their behaviour under reversal of both
coordinates. Each of the two rows is a `2`-simplex.

## Main definitions

* `SSet.rectangle.face`: the inclusion of the square omitting a column.
* `SSet.rectangle.vertex`: the vertex of a rectangle in a given column and row.
* `SSet.rectangle.compStruct`: a row of a rectangle, as a composition triangle on the horizontal
  edges of its three squares.

## Main results

* `SSet.rectangle.vertex_face`: the vertices of the squares of a rectangle.
* `SSet.rectangle.edgeFst_face_edge`, `SSet.rectangle.edgeSnd_face_edge`: the horizontal and the
  vertical edges of the squares of a rectangle.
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
  have hd : opFunctor.map (stdSimplex.δ i.rev) ≫ (stdSimplex.opIso.{u} ⦋2⦌).hom =
      (stdSimplex.opIso ⦋1⦌).hom ≫ stdSimplex.δ i :=
    ((Iso.eq_inv_comp _).1 (((Iso.comp_inv_eq _).1 (stdSimplex.δ_comp_opIso_inv i)).trans
      (Category.assoc _ _ _))).symm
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

/-- The outer and the left square of a rectangle have the same left vertices. -/
lemma vertex_face_one_zero {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (b : Fin 2) :
    square.vertex (face 1 ≫ p) 0 b = square.vertex (face 2 ≫ p) 0 b := by
  have h : (1 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 0 := by decide
  rw [vertex_face, vertex_face, h]

/-- The outer and the right square of a rectangle have the same right vertices. -/
lemma vertex_face_one_one {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C) (b : Fin 2) :
    square.vertex (face 1 ≫ p) 1 b = square.vertex (face 0 ≫ p) 1 b := by
  have h : (1 : Fin 3).succAbove 1 = (0 : Fin 3).succAbove 1 := by decide
  rw [vertex_face, vertex_face, h]

/-- The outer and the left square of the rectangle `Δ[2] ⊗ Δ[1]` have the same left points. -/
lemma face_one_app_point_zero (b : Fin 2) :
    (face.{u} 1).app _ (square.point 0 b) = (face 2).app _ (square.point 0 b) := by
  simpa only [Category.comp_id, ← square.app_point] using vertex_face_one_zero (𝟙 _) b

/-- The outer and the right square of the rectangle `Δ[2] ⊗ Δ[1]` have the same right points. -/
lemma face_one_app_point_one (b : Fin 2) :
    (face.{u} 1).app _ (square.point 1 b) = (face 0).app _ (square.point 1 b) := by
  simpa only [Category.comp_id, ← square.app_point] using vertex_face_one_one (𝟙 _) b

/-- If the right square of a rectangle is the transpose of `τ`, its outer square has the same final
vertex as `τ`. -/
lemma vertex_face_one_one_one {C : SSet.{u}} {p : Δ[2] ⊗ Δ[1] ⟶ C} {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hp : face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    square.vertex (face 1 ≫ p) 1 1 = square.vertex τ 1 1 := by
  rw [vertex_face_one_one, hp, square.vertex_flip]

/-- The corners of the outer square of a rectangle whose left square is `σ` and whose right square
is the transpose of `τ` are the vertices `(0, 1)` of `τ` and of `σ`. -/
lemma corners_face_one {C : SSet.{u}} {p : Δ[2] ⊗ Δ[1] ⟶ C} {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}
    (hσ : face 2 ≫ p = σ) (hτ : face 0 ≫ p = (β_ _ _).hom ≫ τ)
    (hb : square.vertex σ 0 1 = b) (ha : square.vertex τ 0 1 = a) :
    square.corners (face 1 ≫ p) = boundary.descOne a b := by
  rw [square.corners_def, vertex_face_one_one, vertex_face_one_zero, hσ, hτ,
    square.vertex_flip, ha, hb]

variable {C : SSet.{u}} (p : Δ[2] ⊗ Δ[1] ⟶ C)

/-- The horizontal edge in row `b` of the square omitting column `i` is the face omitting `i` of the
`2`-simplex in row `b` of the rectangle. -/
lemma edgeFst_face_edge (i : Fin 3) (b : Fin 2) :
    (square.edgeFst (face i ≫ p) b).edge =
      C.δ i (yonedaEquiv (lift (𝟙 Δ[2]) (const (stdSimplex.const 1 b _)) ≫ p)) := by
  rw [square.edgeFst_edge, ← stdSimplex.yonedaEquiv_δ_comp, face_def, lift_map_assoc,
    comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id, Category.comp_id]

/-- The vertical edges of the squares of a rectangle are its vertical edges in the selected
columns. -/
lemma edgeSnd_face_edge (i : Fin 3) (a : Fin 2) :
    (square.edgeSnd (face i ≫ p) a).edge =
      yonedaEquiv (lift (const (stdSimplex.const 2 (i.succAbove a) _)) (𝟙 Δ[1]) ≫ p) := by
  rw [square.edgeSnd_edge, face_def, lift_map_assoc, stdSimplex.const_comp_δ, Category.comp_id]

/-- The outer and the left square of a rectangle have the same left edge. -/
lemma edgeSnd_face_one_zero_edge :
    (square.edgeSnd (face 1 ≫ p) 0).edge = (square.edgeSnd (face 2 ≫ p) 0).edge := by
  have h : (1 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 0 := by decide
  rw [edgeSnd_face_edge, edgeSnd_face_edge, h]

/-- The outer and the right square of a rectangle have the same right edge. -/
lemma edgeSnd_face_one_one_edge :
    (square.edgeSnd (face 1 ≫ p) 1).edge = (square.edgeSnd (face 0 ≫ p) 1).edge := by
  have h : (1 : Fin 3).succAbove 1 = (0 : Fin 3).succAbove 1 := by decide
  rw [edgeSnd_face_edge, edgeSnd_face_edge, h]

/-- The row `b` of a rectangle is a `2`-simplex: it exhibits the horizontal edge of the outer square
as a composite of the horizontal edges of the left and of the right square. -/
noncomputable def compStruct (b : Fin 2) {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z}
    {h : C.Edge x z} (hf : (square.edgeFst (face 2 ≫ p) b).edge = f.edge)
    (hg : (square.edgeFst (face 0 ≫ p) b).edge = g.edge)
    (hh : (square.edgeFst (face 1 ≫ p) b).edge = h.edge) : Edge.CompStruct f g h :=
  Edge.CompStruct.mk (yonedaEquiv (lift (𝟙 Δ[2]) (const (stdSimplex.const 1 b _)) ≫ p))
    ((edgeFst_face_edge p 2 b).symm.trans hf) ((edgeFst_face_edge p 0 b).symm.trans hg)
    ((edgeFst_face_edge p 1 b).symm.trans hh)

/-- The `2`-simplex underlying `SSet.rectangle.compStruct` is the row `b` of the rectangle. -/
@[simp]
lemma compStruct_simplex (b : Fin 2) {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z}
    {h : C.Edge x z} (hf : (square.edgeFst (face 2 ≫ p) b).edge = f.edge)
    (hg : (square.edgeFst (face 0 ≫ p) b).edge = g.edge)
    (hh : (square.edgeFst (face 1 ≫ p) b).edge = h.edge) :
    (compStruct p b hf hg hh).simplex =
      yonedaEquiv (lift (𝟙 Δ[2]) (const (stdSimplex.const 1 b _)) ≫ p) :=
  (rfl)

end SSet.rectangle
