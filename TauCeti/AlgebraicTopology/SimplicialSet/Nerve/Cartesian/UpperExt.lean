/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Upper

/-!
# Recovering an upper triangular diagram from its rectangles

Every arrow of the interval poset factors as a horizontal arrow followed by a vertical
one. Each factor is a diagonal of a rectangle in the upper triangle, so the restrictions
to rectangles determine the entire diagram.
-/

open CategoryTheory Opposite Simplicial

universe u v

namespace TauCeti

open cartesianBiNerve

/-- Reading off the rectangular subgrids of an upper triangular diagram is injective
in every simplicial degree. -/
public theorem upperCartesianNerveToRestricted_app_injective (C : Type u) [Category.{v} C]
    (E₁ E₂ : MorphismProperty C) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((upperCartesianNerveToRestricted C E₁ E₂).app n) := by
  intro F G h
  have square {p q : Index n.unop.len} (f : p ⟶ q) (e : q.val.1 ≤ p.val.2) :
      Arrow.mk (F.val.map f) = Arrow.mk (G.val.map f) := by
    let a := SimplexCategory.mkOfLe _ _ (leOfHom f).1
    let b := SimplexCategory.mkOfLe _ _ (leOfHom f).2
    let x : (compactificationBisimplex.{max u v}.obj n.unop).obj (op ⦋1⦌, op ⦋1⦌) :=
      ⟨⟨(a, b)⟩, fun i j ↦
        (a.toOrderHom.monotone (Fin.le_last i)).trans
          (e.trans (b.toOrderHom.monotone (Fin.zero_le j)))⟩
    have hx : rectangle x ⋙ F.val = rectangle x ⋙ G.val :=
      congrArg (fun τ : (restrictedDiagonal (cartesianBiNerve C E₁ E₂)).obj n ↦
        (τ.app _ x).val) h
    let g : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    exact congrArg (fun H : Fin 2 × Fin 2 ⥤ C ↦
      Arrow.mk (H.map ((g, g) : ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 1)))) hx
  have ho (p : Index n.unop.len) : F.val.obj p = G.val.obj p :=
    congrArg Arrow.left (square (𝟙 p) p.property)
  have hm {p q : Index n.unop.len} (f : p ⟶ q) (e : q.val.1 ≤ p.val.2) :
      F.val.map f = eqToHom (ho p) ≫ G.val.map f ≫ eqToHom (ho q).symm := by
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp (square f e)
    exact h'
  refine Subtype.ext (CategoryTheory.Functor.ext ho fun p q f ↦ ?_)
  let r : Index n.unop.len := ⟨(p.val.1, q.val.2), p.property.trans (leOfHom f).2⟩
  let a : p ⟶ r := homOfLE ⟨le_rfl, (leOfHom f).2⟩
  let b : r ⟶ q := homOfLE ⟨(leOfHom f).1, le_rfl⟩
  rw [Subsingleton.elim f (a ≫ b), F.val.map_comp, G.val.map_comp,
    hm a p.property, hm b q.property]
  simp

end TauCeti
