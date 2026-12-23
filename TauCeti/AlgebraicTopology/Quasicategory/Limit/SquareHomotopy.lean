/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Rectangle
import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalTransformation
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Square
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Extending natural transformations of edges, squares and rectangles

A natural transformation of maps into a quasicategory extends along inner anodyne extensions,
between any two given extensions of the maps, because restriction along an inner anodyne extension
is a trivial fibration. In particular natural transformations of two adjacent squares which agree
on the common side extend to rectangles on the squares. By the universal property of the colimit, a
natural transformation of the spans of two squares extends to the squares if the first of them is a
pushout square.

Natural transformations of edges are commutative squares: every commutative square in the homotopy
category is given by one.

## Main results

* `SSet.innerAnodyneExtensions.exists_homotopy`: extension along inner anodyne extensions.
* `SSet.Edge.exists_homotopy`: a commutative square in the homotopy category is given by a natural
  transformation of edges.
* `SSet.rectangle.exists_homotopy`: extension from two adjacent squares to a rectangle.
* `SSet.IsPushoutSquare.exists_homotopy`: extension from the span of a pushout square.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.3.2.5 (restriction along inner anodyne extensions)
  and §4.4.2 (pushout squares).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [Quasicategory C]

/-- Natural transformations of diagrams in a quasicategory extend along inner anodyne
extensions, between any two given extensions of the diagrams. -/
theorem innerAnodyneExtensions.exists_homotopy {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) {f g : B ⟶ C} (K : Homotopy (i ≫ f) (i ≫ g)) :
    ∃ H : Homotopy f g, i ▷ Δ[1] ≫ H.h = K.h := by
  have h (f : B ⟶ C) : (ihomObj₀Equiv A C).symm (i ≫ f) =
      ((pre i).app C).app _ ((ihomObj₀Equiv B C).symm f) :=
    (pre_app_app_ihomObj₀Equiv_symm i f).symm
  obtain ⟨e, he⟩ := exists_edge_map_eq_of_rlp_monomorphisms (hi.rlp_monomorphisms_pre_app C)
    (((ihomEdgeEquiv _ _).symm K).ofEq (h f) (h g))
  refine ⟨ihomEdgeEquiv f g e, ?_⟩
  have he' : ((pre i).app C).app _ e.edge = yonedaEquiv (curry K.h) :=
    (congrArg Edge.edge he).trans (ihomEdgeEquiv_symm_apply_edge _ _ K)
  rw [ihomEdgeEquiv_apply_h, ← uncurry_pre_app]
  refine (congrArg uncurry (yonedaEquiv.injective ?_)).trans (uncurry_curry K.h)
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, he']

/-- A commutative square in the homotopy category of a quasicategory is given by a natural
transformation of edges: if the class of `f` followed by the class of `b` is the class of `a`
followed by the class of `f'`, there is a homotopy from `f` to `f'` whose components are `a` and
`b`. -/
theorem Edge.exists_homotopy {x y x' y' : C _⦋0⦌} {f : C.Edge x y} {f' : C.Edge x' y'}
    {a : C.Edge x x'} {b : C.Edge y y'} (h : homMk f ≫ homMk b = homMk a ≫ homMk f') :
    ∃ K : Homotopy (yonedaEquiv.symm f.edge) (yonedaEquiv.symm f'.edge),
      stdSimplex.δ 1 ▷ Δ[1] ≫ K.h = snd _ _ ≫ yonedaEquiv.symm a.edge ∧
      stdSimplex.δ 0 ▷ Δ[1] ≫ K.h = snd _ _ ≫ yonedaEquiv.symm b.edge := by
  obtain ⟨d, ⟨c₁⟩⟩ := Edge.exists_compStruct f b
  obtain ⟨c₀⟩ := (homMk_comp_homMk_eq_iff a f' d).1 (h.symm.trans (homMk_comp_homMk c₁))
  let k := prodStdSimplex₁.squareDesc (yonedaEquiv.symm c₀.simplex) (yonedaEquiv.symm c₁.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₁, c₁.d₁])
  have hs (j : Δ[0] ⟶ (Δ[1] : SSet.{u})) :
      snd _ _ ≫ lift (stdSimplex.σ 0) (𝟙 _) ≫ j ▷ Δ[1] = j ▷ Δ[1] := by
    rw [← Category.assoc]
    convert Category.id_comp _
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have h₀ : ι₀ = stdSimplex.δ 2 ≫ prodStdSimplex₁.ι.{u} (p := 1) 1 := by
    rw [← prodStdSimplex₁.yonedaEquiv_symm_codimOneSimplex_last]
    exact (prodStdSimplex₁.δ_succ_ι 1).symm
  have h₁ : ι₁ = stdSimplex.δ 0 ≫ prodStdSimplex₁.ι.{u} (p := 1) 0 := by
    rw [← prodStdSimplex₁.yonedaEquiv_symm_codimOneSimplex_zero]
    exact (prodStdSimplex₁.δ_castSucc_ι 0).symm
  refine ⟨.mk' k ?_ ?_, ?_, ?_⟩
  · rw [h₀, Category.assoc, prodStdSimplex₁.ι_one_squareDesc, stdSimplex.δ_comp_yonedaEquiv_symm,
      c₁.d₂]
  · rw [h₁, Category.assoc, prodStdSimplex₁.ι_zero_squareDesc, stdSimplex.δ_comp_yonedaEquiv_symm,
      c₀.d₀]
  · rw [Homotopy.mk'_h, ← hs, ← prodStdSimplex₁.δ_two_ι_zero, Category.assoc, Category.assoc,
      prodStdSimplex₁.ι_zero_squareDesc, stdSimplex.δ_comp_yonedaEquiv_symm, c₀.d₂]
  · rw [Homotopy.mk'_h, ← hs, ← prodStdSimplex₁.δ_zero_ι_one, Category.assoc, Category.assoc,
      prodStdSimplex₁.ι_one_squareDesc, stdSimplex.δ_comp_yonedaEquiv_symm, c₁.d₀]

namespace rectangle

/-- Natural transformations of the left and of the right squares of two rectangles in a
quasicategory which agree on the common side extend to the rectangles. -/
theorem exists_homotopy {p p' : Δ[2] ⊗ Δ[1] ⟶ C} (H₂ : Homotopy (face 2 ≫ p) (face 2 ≫ p'))
    (H₀ : Homotopy (face 0 ≫ p) (face 0 ≫ p'))
    (h : stdSimplex.δ 0 ▷ Δ[1] ▷ Δ[1] ≫ H₂.h = stdSimplex.δ 1 ▷ Δ[1] ▷ Δ[1] ≫ H₀.h) :
    ∃ H : Homotopy p p', face 2 ▷ Δ[1] ≫ H.h = H₂.h ∧ face 0 ▷ Δ[1] ≫ H.h = H₀.h := by
  have e₂ : face.{u} 2 = (horn₂₁.ι₀₁ ▷ Δ[1]) ≫ (Λ[2, 1].ι ▷ Δ[1]) := by
    rw [face_def, tensorHom_id, ← comp_whiskerRight, horn.ι_ι]
  have e₀ : face.{u} 0 = (horn₂₁.ι₁₂ ▷ Δ[1]) ≫ (Λ[2, 1].ι ▷ Δ[1]) := by
    rw [face_def, tensorHom_id, ← comp_whiskerRight, horn.ι_ι]
  let sq₁ := horn₂₁.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  let sq := sq₁.map (tensorRight (Δ[1] : SSet.{u}))
  let K : Homotopy (Λ[2, 1].ι ▷ Δ[1] ≫ p) (Λ[2, 1].ι ▷ Δ[1] ≫ p') :=
    .mk' (sq.desc H₂.h H₀.h h)
      (sq₁.hom_ext
        (((ι₀_comp_assoc _ _).symm.trans (congrArg (ι₀ ≫ ·) (sq.inl_desc _ _ _))).trans
          (H₂.h₀.trans ((congrArg (· ≫ p) e₂).trans (Category.assoc _ _ _))))
        (((ι₀_comp_assoc _ _).symm.trans (congrArg (ι₀ ≫ ·) (sq.inr_desc _ _ _))).trans
          (H₀.h₀.trans ((congrArg (· ≫ p) e₀).trans (Category.assoc _ _ _)))))
      (sq₁.hom_ext
        (((ι₁_comp_assoc _ _).symm.trans (congrArg (ι₁ ≫ ·) (sq.inl_desc _ _ _))).trans
          (H₂.h₁.trans ((congrArg (· ≫ p') e₂).trans (Category.assoc _ _ _))))
        (((ι₁_comp_assoc _ _).symm.trans (congrArg (ι₁ ≫ ·) (sq.inr_desc _ _ _))).trans
          (H₀.h₁.trans ((congrArg (· ≫ p') e₀).trans (Category.assoc _ _ _)))))
  obtain ⟨H, hH⟩ := innerAnodyneExtensions.exists_homotopy
    ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerRight Δ[1]) K
  refine ⟨H, ?_, ?_⟩
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) e₂).trans ?_
    rw [comp_whiskerRight, Category.assoc, hH]
    exact sq.inl_desc _ _ _
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) e₀).trans ?_
    rw [comp_whiskerRight, Category.assoc, hH]
    exact sq.inr_desc _ _ _

end rectangle

/-- A natural transformation of the spans of two squares in a quasicategory, given by natural
transformations of their sides out of `(0, 0)` which agree at `(0, 0)`, extends to the squares
when the first of them is a pushout square. -/
theorem IsPushoutSquare.exists_homotopy {σ σ' : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    (K : Homotopy (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ)
      (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ'))
    (L : Homotopy (lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ)
      (lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ'))
    (h : stdSimplex.δ 1 ▷ Δ[1] ≫ K.h = stdSimplex.δ 1 ▷ Δ[1] ≫ L.h) :
    ∃ H : Homotopy σ σ',
      lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ H.h = K.h ∧
      lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ▷ Δ[1] ≫ H.h = L.h := by
  let sq := horn₂₀.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  let S : Homotopy (square.span σ) (square.span σ') :=
    .mk' (sq.desc K.h L.h h)
      (horn₂₀.isPushout.hom_ext
        (((ι₀_comp_assoc _ _).symm.trans (congrArg (ι₀ ≫ ·) (sq.inl_desc _ _ _))).trans
          (K.h₀.trans (square.ι_two_comp_span σ).symm))
        (((ι₀_comp_assoc _ _).symm.trans (congrArg (ι₀ ≫ ·) (sq.inr_desc _ _ _))).trans
          (L.h₀.trans (square.ι_one_comp_span σ).symm)))
      (horn₂₀.isPushout.hom_ext
        (((ι₁_comp_assoc _ _).symm.trans (congrArg (ι₁ ≫ ·) (sq.inl_desc _ _ _))).trans
          (K.h₁.trans (square.ι_two_comp_span σ').symm))
        (((ι₁_comp_assoc _ _).symm.trans (congrArg (ι₁ ≫ ·) (sq.inr_desc _ _ _))).trans
          (L.h₁.trans (square.ι_one_comp_span σ').symm)))
  obtain ⟨G, hG⟩ := coslice.IsColimit.exists_homotopy ((isPushoutSquare_iff σ).1 hσ) S
    (square.cocone σ')
  let H : Homotopy σ σ' := .mk' (square.coconeIso.inv ▷ _ ≫ G.h)
    (by rw [ι₀_comp_assoc, G.h₀, square.objEquiv_cocone, Iso.inv_hom_id_assoc])
    (by rw [ι₁_comp_assoc, G.h₁, square.objEquiv_cocone, Iso.inv_hom_id_assoc])
  have hs : square.span (𝟙 _) ▷ Δ[1] ≫ H.h = S.h := by
    simp [H, square.span_def, ← hG]
  refine ⟨H, ?_, ?_⟩
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) ((square.ι_two_comp_span (𝟙 _)).trans
      (Category.comp_id _))).symm.trans ?_
    rw [comp_whiskerRight, Category.assoc, hs]
    exact sq.inl_desc _ _ _
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) ((square.ι_one_comp_span (𝟙 _)).trans
      (Category.comp_id _))).symm.trans ?_
    rw [comp_whiskerRight, Category.assoc, hs]
    exact sq.inr_desc _ _ _

end SSet
