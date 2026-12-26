/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Axis

/-!
# The two paths around a pullback square in the cartesian nerve

An edge in the cartesian nerve is a pullback square. Repeating one row and one column
gives a two-simplex whose long edge is the square and whose short edges are the top and
right sides. The other choice of repetitions gives the left and bottom sides. Consequently
the two paths around the square agree in the homotopy category of the cartesian nerve.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Introduction and Corollary 0.2.
-/

open CategoryTheory ComposableArrows SSet
open scoped Simplicial

universe u v

namespace TauCeti.cartesianNerve

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
variable (F : (cartesianNerve C E₁ E₂) _⦋1⦌)

/-- Repeat row `i` and column `j` of the square independently. -/
private def repeatIndices (i j : Fin 2) : (cartesianNerve C E₁ E₂) _⦋2⦌ :=
  ⟨_, F.property.prod_comp (SimplexCategory.σ i).toOrderHom.monotone
    (SimplexCategory.σ j).toOrderHom.monotone⟩

/-- It suffices to compute the reindexing of a face on its four corners. -/
private lemma δ_repeatIndices_val (i j : Fin 2) (k : Fin 3)
    (G : Fin 2 × Fin 2 ⥤ Fin 2 × Fin 2)
    (h : ∀ a b : Fin 2, ((SimplexCategory.σ i).toOrderHom ((SimplexCategory.δ k).toOrderHom a),
      (SimplexCategory.σ j).toOrderHom ((SimplexCategory.δ k).toOrderHom b)) = G.obj (a, b)) :
    ((cartesianNerve C E₁ E₂).δ k (repeatIndices F i j)).val = G ⋙ F.val := by
  let d := (SimplexCategory.δ k).toOrderHom.monotone.functor
  let s := (SimplexCategory.σ i).toOrderHom.monotone.functor
  let t := (SimplexCategory.σ j).toOrderHom.monotone.functor
  have e : d.prod d ⋙ s.prod t = G :=
    CategoryTheory.Functor.ext (fun x ↦ h x.1 x.2) fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)
  exact congrArg (· ⋙ F.val) e

/-- A face indexed by a single side of the square is the grid of that arrow. -/
private lemma δ_repeatIndices_side (i j : Fin 2) (k : Fin 3)
    (P : Fin 2 × Fin 2 ⥤ Fin 2) (L : Fin 2 ⥤ Fin 2 × Fin 2)
    (h : ∀ a b : Fin 2, ((SimplexCategory.σ i).toOrderHom ((SimplexCategory.δ k).toOrderHom a),
      (SimplexCategory.σ j).toOrderHom ((SimplexCategory.δ k).toOrderHom b)) =
        L.obj (P.obj (a, b))) :
    ((cartesianNerve C E₁ E₂).δ k (repeatIndices F i j)).val =
      P ⋙ mk₁ (ComposableArrows.hom (L ⋙ F.val)) := by
  rw [δ_repeatIndices_val F i j k (P ⋙ L) h, mk₁_hom]
  rfl

variable [E₁.ContainsIdentities] [E₂.ContainsIdentities]

/-- The edge of the cartesian nerve from the top left corner of the grid to its bottom
right corner, with endpoints expressed through the vertex equivalence. -/
@[expose]
public def ofGridEdge : Edge (X := cartesianNerve C E₁ E₂)
    (vertexEquiv.symm (square F).X₁) (vertexEquiv.symm (square F).X₄) :=
  Edge.mk F (vertexEquiv.eq_symm_apply.mpr (vertexEquiv_δ_one F))
    (vertexEquiv.eq_symm_apply.mpr (vertexEquiv_δ_zero F))

/-- The underlying one-simplex is the original grid. -/
@[simp]
public lemma ofGridEdge_edge : (ofGridEdge F).edge = F := (rfl)

/-- Repeating the top row and the right column exhibits the grid edge as the composite of
the horizontal edge of its top side and the vertical edge of its right side. -/
public def compStruct_horiz_vert :
    Edge.CompStruct (horizEdge E₁ (square F).f₁₂ (square_spec F).1)
      (vertEdge E₂ (square F).f₂₄ (square_spec F).2.2.1) (ofGridEdge F) := by
  refine Edge.CompStruct.mk (repeatIndices F 0 1) (Subtype.ext ?_) (Subtype.ext ?_) ?_
  · rw [horizEdge_edge_coe]
    exact δ_repeatIndices_side F 0 1 2 (CategoryTheory.Prod.snd _ _)
      (CategoryTheory.Prod.sectR 0 _) (by decide)
  · rw [vertEdge_edge_coe]
    exact δ_repeatIndices_side F 0 1 0 (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.sectL _ 1) (by decide)
  · exact Subtype.ext (δ_repeatIndices_val F 0 1 1 (𝟭 _) (by decide))

/-- Repeating the bottom row and the left column exhibits the grid edge as the composite of
the vertical edge of its left side and the horizontal edge of its bottom side. -/
public def compStruct_vert_horiz :
    Edge.CompStruct (vertEdge E₂ (square F).f₁₃ (square_spec F).2.1)
      (horizEdge E₁ (square F).f₃₄ (square_spec F).2.2.2.1) (ofGridEdge F) := by
  refine Edge.CompStruct.mk (repeatIndices F 1 0) (Subtype.ext ?_) (Subtype.ext ?_) ?_
  · rw [vertEdge_edge_coe]
    exact δ_repeatIndices_side F 1 0 2 (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.sectL _ 0) (by decide)
  · rw [horizEdge_edge_coe]
    exact δ_repeatIndices_side F 1 0 0 (CategoryTheory.Prod.snd _ _)
      (CategoryTheory.Prod.sectR 1 _) (by decide)
  · exact Subtype.ext (δ_repeatIndices_val F 1 0 1 (𝟭 _) (by decide))

/-- The class of a grid edge factors through the top right vertex. -/
@[reassoc]
public lemma homMk_ofGridEdge_eq_horiz_comp_vert :
    HomotopyCategory.homMk (ofGridEdge F) =
      horiz E₁ (square F).f₁₂ (square_spec F).1 ≫
        vert E₂ (square F).f₂₄ (square_spec F).2.2.1 :=
  (HomotopyCategory.homMk_comp_homMk (compStruct_horiz_vert F)).symm

/-- The class of a grid edge factors through the bottom left vertex. -/
@[reassoc]
public lemma homMk_ofGridEdge_eq_vert_comp_horiz :
    HomotopyCategory.homMk (ofGridEdge F) =
      vert E₂ (square F).f₁₃ (square_spec F).2.1 ≫
        horiz E₁ (square F).f₃₄ (square_spec F).2.2.2.1 :=
  (HomotopyCategory.homMk_comp_homMk (compStruct_vert_horiz F)).symm

/-- The two paths around a pullback square with horizontal sides in `E₂` and vertical sides
in `E₁` agree in the homotopy category of the cartesian nerve. -/
@[reassoc]
public lemma horiz_comp_vert_of_isPullback {X₁ X₂ X₃ X₄ : C}
    {f₁₂ : X₁ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₂₄ : X₂ ⟶ X₄} {f₃₄ : X₃ ⟶ X₄}
    (h : IsPullback f₁₂ f₁₃ f₂₄ f₃₄)
    (h₁₂ : E₂ f₁₂) (h₁₃ : E₁ f₁₃) (h₂₄ : E₁ f₂₄) (h₃₄ : E₂ f₃₄) :
    horiz E₁ f₁₂ h₁₂ ≫ vert E₂ f₂₄ h₂₄ = vert E₂ f₁₃ h₁₃ ≫ horiz E₁ f₃₄ h₃₄ := by
  suffices ∀ s : {sq : Square C // E₂ sq.f₁₂ ∧ E₁ sq.f₁₃ ∧ E₁ sq.f₂₄ ∧ E₂ sq.f₃₄ ∧ sq.IsPullback},
      horiz E₁ s.val.f₁₂ s.property.1 ≫ vert E₂ s.val.f₂₄ s.property.2.2.1 =
        vert E₂ s.val.f₁₃ s.property.2.1 ≫ horiz E₁ s.val.f₃₄ s.property.2.2.2.1 from
    this ⟨⟨f₁₂, f₁₃, f₂₄, f₃₄, h.w⟩, h₁₂, h₁₃, h₂₄, h₃₄, h⟩
  intro s
  obtain ⟨F, rfl⟩ := edgeEquiv.surjective s
  rw [show edgeEquiv F = ⟨square F, square_spec F⟩ from Subtype.ext (edgeEquiv_apply_coe F)]
  exact (homMk_ofGridEdge_eq_horiz_comp_vert F).symm.trans
    (homMk_ofGridEdge_eq_vert_comp_horiz F)

end TauCeti.cartesianNerve
