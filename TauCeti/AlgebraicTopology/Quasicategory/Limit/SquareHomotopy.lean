/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.CompatibleHomotopy
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Square
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Rectangle
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.Limit.HomotopyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.Limit.NaturalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TwoPoints
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner

/-!
# Natural transformations of edges, squares and rectangles

This file constructs and compares natural transformations of edges, squares and rectangles in a
quasicategory, that is, homotopies of maps out of `Δ[1]`, `Δ[1] ⊗ Δ[1]` and `Δ[2] ⊗ Δ[1]`.

Natural transformations of edges are commutative squares: every commutative square in the homotopy
category is given by one. Natural transformations of two adjacent squares which agree on the common
side extend to rectangles on the squares, because restriction along an inner anodyne extension is a
trivial fibration. By the universal property of the colimit, a natural transformation of the spans
of two squares extends to the squares if the first of them is a pushout square. If the vertex of the
second square at `(0, 1)` is terminal, it is enough to give the natural transformation on the edges
from `(0, 0)` to `(1, 0)`, and its component at `(0, 1)`.

The class of a natural transformation of squares at a vertex is the class of its component in the
homotopy category. If the target is a pullback square and the corners of the source are initial,
the class at `(1, 1)` determines the classes at all vertices.

## Main results

* `SSet.Edge.exists_homotopy`: a commutative square in the homotopy category is given by a natural
  transformation of edges.
* `SSet.rectangle.exists_homotopy`: extension from two adjacent squares to a rectangle.
* `SSet.rectangle.exists_homotopy_outer`: natural transformations of the two squares of a rectangle
  give one of the outer squares.
* `SSet.IsPushoutSquare.exists_homotopy`: extension from the span of a pushout square.
* `SSet.IsPushoutSquare.exists_homotopy_of_isTerminalVertex`: extension from an edge of a pushout
  square, to a square whose vertex at `(0, 1)` is terminal.
* `SSet.IsPullbackSquare.homMk_vertexComponent_eq`: for natural transformations to a pullback square
  from a square with initial corners, equality of the component classes at `(1, 1)` implies equality
  of the component classes at every vertex.
* `SSet.square.exists_homotopy_of_compatible`: compatible morphisms of the spans and cospans of two
  squares with the same corners are given by a natural transformation.
* `SSet.IsPushoutSquare.exists_homotopy_isIso`: two pushout squares on the same edge with the same
  terminal vertex `(0, 1)` are joined by a natural transformation whose components at the endpoints
  of the edge represent identities, and whose component at `(1, 1)` is invertible, in the homotopy
  category.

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
  obtain ⟨k, -, -, hf, hb, ha, hf'⟩ := c₁.exists_square c₀
  have hs (i : Fin 2) : stdSimplex.δ i.rev ▷ Δ[1] ≫ k =
      snd _ _ ≫ yonedaEquiv.symm (square.edgeSnd k i).edge := by
    rw [square.edgeSnd_edge, Equiv.symm_apply_apply, ← tensorHom_id,
      reassoc_of% square.δ_rev_tensorHom_id i]
  refine ⟨.mk' k ?_ ?_, ?_, ?_⟩
  · rw [← hf, square.edgeFst_edge, Equiv.symm_apply_apply, ι₀, stdSimplex.obj₀Equiv_symm_apply]
  · rw [← hf', square.edgeFst_edge, Equiv.symm_apply_apply, ι₁, stdSimplex.obj₀Equiv_symm_apply]
  · rw [Homotopy.mk'_h, ← ha]
    exact hs 0
  · rw [Homotopy.mk'_h, ← hb]
    exact hs 1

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
  obtain ⟨K, hK₂, hK₀⟩ := Homotopy.exists_of_isPushout
    (horn₂₁.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u})))
    (a := Λ[2, 1].ι ▷ Δ[1] ≫ p) (b := Λ[2, 1].ι ▷ Δ[1] ≫ p') H₂ H₀
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) e₂.symm))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p') e₂.symm))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) e₀.symm))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p') e₀.symm)) h
  obtain ⟨H, hH⟩ := innerAnodyneExtensions.exists_homotopy
    ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).whiskerRight Δ[1]) K
  refine ⟨H, ?_, ?_⟩
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) e₂).trans ?_
    rw [comp_whiskerRight, Category.assoc, hH]
    exact hK₂
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) e₀).trans ?_
    rw [comp_whiskerRight, Category.assoc, hH]
    exact hK₀

open square in
/-- Natural transformations `H` and `T` of the left squares and of the transposed right squares of
two rectangles, which agree on the common side, give a natural transformation of the outer
squares. -/
theorem exists_homotopy_outer {σ σ' τ τ' : Δ[1] ⊗ Δ[1] ⟶ C} {p p' : Δ[2] ⊗ Δ[1] ⟶ C}
    (hp₁ : face 2 ≫ p = σ) (hp₂ : face 0 ≫ p = (β_ _ _).hom ≫ τ)
    (hp₁' : face 2 ≫ p' = σ') (hp₂' : face 0 ≫ p' = (β_ _ _).hom ≫ τ')
    (H : Homotopy σ σ') (T : Homotopy τ τ')
    (h : lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ T.h =
      lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ▷ Δ[1] ≫ H.h) :
    ∃ O : Homotopy (face 1 ≫ p) (face 1 ≫ p'),
      (O.vertexComponent 0 0).edge = (H.vertexComponent 0 0).edge ∧
        (O.vertexComponent 1 1).edge = (T.vertexComponent 1 1).edge := by
  let H₂ : Homotopy (face 2 ≫ p) (face 2 ≫ p') :=
    .mk' H.h (H.h₀.trans hp₁.symm) (H.h₁.trans hp₁'.symm)
  let H₀ : Homotopy (face 0 ≫ p) (face 0 ≫ p') :=
    .mk' (T.precomp (β_ _ _).hom).h ((T.precomp _).h₀.trans hp₂.symm)
      ((T.precomp _).h₁.trans hp₂'.symm)
  have hc : stdSimplex.δ 0 ▷ Δ[1] ▷ Δ[1] ≫ H₂.h = stdSimplex.δ 1 ▷ Δ[1] ▷ Δ[1] ≫ H₀.h := by
    have d₀ : stdSimplex.δ 0 ▷ Δ[1] =
        snd _ _ ≫ lift (const (stdSimplex.const.{u} 1 1 _)) (𝟙 Δ[1]) :=
      (tensorHom_id _ _).symm.trans (δ_rev_tensorHom_id 1)
    have d₁ : stdSimplex.δ 1 ▷ Δ[1] ≫ (β_ _ _).hom =
        snd _ _ ≫ lift (𝟙 Δ[1]) (const (stdSimplex.const.{u} 1 0 _)) := by
      rw [← lift_braiding_hom, ← Category.assoc]
      exact congrArg (· ≫ _) ((tensorHom_id _ _).symm.trans (δ_rev_tensorHom_id 0))
    rw [Homotopy.mk'_h, Homotopy.mk'_h, Homotopy.precomp_h, ← comp_whiskerRight_assoc, d₀, d₁,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, h]
  obtain ⟨R, hR₂, hR₀⟩ := exists_homotopy H₂ H₀ hc
  let O := R.precomp (face 1)
  refine ⟨O, ?_, ?_⟩
  · rw [O.vertexComponent_edge, H.vertexComponent_edge,
      ← R.component_edge_eq_of_whiskerRight_comp O _ (R.precomp_h _).symm rfl,
      R.component_edge_eq_of_whiskerRight_comp H₂ _ hR₂ (face_one_app_point_zero 0).symm,
      Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h]
  · rw [O.vertexComponent_edge, T.vertexComponent_edge,
      ← R.component_edge_eq_of_whiskerRight_comp O _ (R.precomp_h _).symm rfl,
      R.component_edge_eq_of_whiskerRight_comp H₀ _ hR₀ (face_one_app_point_one 1).symm]
    exact (T.component_edge_eq_of_whiskerRight_comp H₀ (β_ _ _).hom (T.precomp_h _).symm
      (braiding_hom_app_point 1 1)).symm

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
  obtain ⟨S, hS₁, hS₂⟩ := Homotopy.exists_of_isPushout horn₂₀.isPushout
    (a := square.span σ) (b := square.span σ') K L (square.ι_two_comp_span σ)
    (square.ι_two_comp_span σ') (square.ι_one_comp_span σ) (square.ι_one_comp_span σ') h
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
    exact hS₁
  · refine (congrArg (· ▷ Δ[1] ≫ H.h) ((square.ι_one_comp_span (𝟙 _)).trans
      (Category.comp_id _))).symm.trans ?_
    rw [comp_whiskerRight, Category.assoc, hs]
    exact hS₂

open square

/-- **Natural transformations of edges extend to pushout squares**: let `σ` be a pushout square on
the edge `f`, and `σ'` any square on the edge `f'` whose vertex at `(0, 1)` is terminal. A natural
transformation `K` from `f` to `f'` and an edge `b` between the vertices at `(0, 1)` extend to a
natural transformation from `σ` to `σ'`, whose component at `(0, 1)` is `b`. -/
theorem IsPushoutSquare.exists_homotopy_of_isTerminalVertex {x y x' y' : C _⦋0⦌}
    {f : C.Edge x y} {f' : C.Edge x' y'} {σ σ' : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    (ho : C.IsTerminalVertex (vertex σ' 0 1)) (hf : (edgeFst σ 0).edge = f.edge)
    (hf' : (edgeFst σ' 0).edge = f'.edge) (b : C.Edge (vertex σ 0 1) (vertex σ' 0 1))
    (K : Homotopy (yonedaEquiv.symm f.edge) (yonedaEquiv.symm f'.edge)) :
    ∃ H : Homotopy σ σ', lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ H.h = K.h ∧
      (H.vertexComponent 0 1).edge = b.edge := by
  have he {x y : C _⦋0⦌} {f : C.Edge x y} {σ : Δ[1] ⊗ Δ[1] ⟶ C}
      (hf : (edgeFst σ 0).edge = f.edge) :
      yonedaEquiv.symm f.edge = lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ := by
    rw [← hf, edgeFst_edge, Equiv.symm_apply_apply]
  have he' (σ : Δ[1] ⊗ Δ[1] ⟶ C) : yonedaEquiv.symm (edgeSnd σ 0).edge =
      lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ := by
    rw [edgeSnd_edge, Equiv.symm_apply_apply]
  let K' : Homotopy (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ)
      (lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ≫ σ') :=
    .mk' K.h (K.h₀.trans (he hf)) (K.h₁.trans (he hf'))
  obtain ⟨a, ha⟩ : ∃ a : C.Edge (vertex σ 0 0) (vertex σ' 0 0),
      a.edge = (K'.component (stdSimplex.obj₀Equiv.symm 0)).edge :=
    ⟨(K'.component (stdSimplex.obj₀Equiv.symm 0)).ofEq
      (by rw [NatTrans.comp_app_apply, lift_id_const_app_vertex, app_point])
      (by rw [NatTrans.comp_app_apply, lift_id_const_app_vertex, app_point]), Edge.ofEq_edge _ _ _⟩
  -- The square formed with `a` and `b` commutes, since its last vertex is terminal.
  obtain ⟨L, hL₀, hL₁⟩ := Edge.exists_homotopy (f := edgeSnd σ 0) (f' := edgeSnd σ' 0) (a := a)
    (b := b) (ho.isTerminalMk.hom_ext _ _)
  let L' : Homotopy (lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ)
      (lift (const (stdSimplex.const 1 0 _)) (𝟙 Δ[1]) ≫ σ') :=
    .mk' L.h (L.h₀.trans (he' σ)) (L.h₁.trans (he' σ'))
  obtain ⟨H, hH, hH'⟩ := hσ.exists_homotopy K' L' (by
    refine (K'.whiskerRight_comp_h (stdSimplex.δ 1)).trans (Eq.trans ?_ hL₀.symm)
    have hδ : yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.yonedaEquiv_δ_rev 0
    rw [hδ, ha])
  refine ⟨H, hH, (H.vertexComponent_edge 0 1).trans ?_⟩
  rw [H.component_edge_eq_of_whiskerRight_comp L' _ hH' (lift_const_id_app_vertex 0 1),
    ← stdSimplex.yonedaEquiv_δ_rev]
  exact L'.component_edge_of_whiskerRight_comp _ hL₁

/-- **The component classes of a natural transformation to a pullback square are determined by the
one at `(1, 1)`** when the vertices `(1, 0)` and `(0, 1)` of its source are initial: if two natural
transformations have components of the same class at `(1, 1)`, then their components at every vertex
have the same class. -/
theorem IsPullbackSquare.homMk_vertexComponent_eq {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ' : IsPullbackSquare τ') (h₁₀ : C.IsInitialVertex (vertex τ 1 0))
    (h₀₁ : C.IsInitialVertex (vertex τ 0 1)) {H H' : Homotopy τ τ'}
    (h : homMk (H.vertexComponent 1 1) = homMk (H'.vertexComponent 1 1)) (a b : Fin 2) :
    homMk (H.vertexComponent a b) = homMk (H'.vertexComponent a b) := by
  let v : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
    (horn.ι 2 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1)
  have hv : (join.inr _ _ ≫ coneIso.hom).app _ v = point 1 1 := inr_comp_coneIso_hom_app_vertex v
  have hpre : ((H.precomp coneIso.hom).precomp (join.inr _ _)).toHom =
      ((H'.precomp coneIso.hom).precomp (join.inr _ _)).toHom := by
    refine Homotopy.toHom_eq_of_homMk_component_eq v (fun n σ hσ ↦ ?_) ?_
    · let w := (Λ[2, 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ
      have hw : (join.inr _ _ ≫ coneIso.hom ≫ τ).app _ w =
          τ.app _ (![point 1 0, point 0 1, point 1 1] (w.val 0)) := by
        rw [← Category.assoc, NatTrans.comp_app_apply, inr_comp_coneIso_hom_app_vertex]
      refine hw ▸ ?_
      -- A simplex starting at the terminal vertex of the cospan is degenerate at that vertex.
      have h₂ : w.val 0 ≠ 2 := fun h₂ ↦ hσ (Subtype.ext (stdSimplex.ext _ _ fun j ↦
        le_antisymm (Fin.le_last _)
          (h₂.ge.trans (stdSimplex.monotone_apply σ.val (Fin.zero_le j)))))
      generalize w.val 0 = i at h₂
      fin_cases i
      · exact (app_point τ 1 0).symm ▸ h₁₀
      · exact (app_point τ 0 1).symm ▸ h₀₁
      · exact absurd rfl h₂
    · refine (Homotopy.homMk_component_precomp_eq_iff _ _ _ rfl).2
        ((Homotopy.homMk_component_precomp_eq_iff _ _ _ ?_).2
          ((Homotopy.homMk_vertexComponent_eq_iff _ _ _ _).1 h))
      rw [← NatTrans.comp_app_apply, hv]
  have key := slice.IsLimit.toHom_eq_of_precomp_inr ((isPullbackSquare_iff τ').1 hτ')
    (objEquiv_cone τ') hpre
  refine (Homotopy.homMk_vertexComponent_eq_iff _ _ _ _).2
    ((Homotopy.homMk_component_precomp_eq_iff _ _ _ ?_).1
      ((Homotopy.homMk_component_eq_iff _ _ (coneIso.inv.app _ (point a b))).2 (by rw [key])))
  rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, ConcreteCategory.id_apply]

omit [Quasicategory C] in
/-- Compatible morphisms `φ` of the spans and `ψ` of the cospans of two squares with the same
corners are given by a natural transformation of the squares. Its component at the corner `(1, 0)`
is degenerate, and the classes of its components at `(0, 0)` and `(1, 1)` are the images of `φ` and
`ψ`. -/
theorem square.exists_homotopy_of_compatible {p : (∂Δ[1] : SSet.{u}) ⟶ C}
    {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = p) (h' : corners τ' = p)
    {φ : mk (toSlice h) ⟶ mk (toSlice h')}
    {ψ : mk ((slice.under.π _).app _ (toUnder h)) ⟶ mk ((slice.under.π _).app _ (toUnder h'))}
    (hc : slice.under.Compatible (toUnder h) (toUnder h') φ ψ) :
    ∃ H : Homotopy τ τ',
      (H.vertexComponent 1 0).edge = (Edge.id (vertex τ 1 0)).edge ∧
      homMk (H.vertexComponent 0 0) = eqToHom (congrArg mk (π_toSlice h).symm) ≫
        (mapHomotopyCategory (slice.π p)).map φ ≫ eqToHom (congrArg mk (π_toSlice h')) ∧
      homMk (H.vertexComponent 1 1) = eqToHom (congrArg mk (π_toUnder h).symm) ≫
        (mapHomotopyCategory (coslice.π p)).map ψ ≫ eqToHom (congrArg mk (π_toUnder h')) := by
  obtain ⟨f, ε, G, rfl, rfl, h₀, hp, h₁⟩ := hc.exists_homotopy
  let H : Homotopy τ τ' := .mk' (underIso.inv ▷ _ ≫ G.h)
    (by rw [ι₀_comp_assoc, G.h₀, objEquiv_toUnder, ← underIso_hom_assoc,
      Iso.inv_hom_id_assoc])
    (by rw [ι₁_comp_assoc, G.h₁, objEquiv_toUnder, ← underIso_hom_assoc,
      Iso.inv_hom_id_assoc])
  have hG : underIso.hom ▷ _ ≫ H.h = G.h := by
    rw [Homotopy.mk'_h, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have key₀ : (H.component (point 0 0)).edge = (f.map (slice.π p)).edge := by
    rw [← yonedaEquiv_lift_δ_rev]
    refine H.component_edge_of_whiskerRight_comp _
      ((congrArg (· ▷ _ ≫ H.h)
        ((Category.assoc _ _ _).trans inl_comp_inl_comp_underIso_hom).symm).trans ?_)
    rw [comp_whiskerRight, Category.assoc, hG, h₀]
  have key₁ : (H.component (point 1 1)).edge = (ε.map (coslice.π p)).edge := by
    rw [← yonedaEquiv_lift_δ_rev]
    refine H.component_edge_of_whiskerRight_comp _ ((congrArg (· ▷ _ ≫ H.h)
      inr_comp_underIso_hom.symm).trans ?_)
    rw [comp_whiskerRight, Category.assoc, hG, h₁]
  have key : (H.component (point 1 0)).edge = (Edge.id (vertex τ 1 0)).edge := by
    rw [← yonedaEquiv_lift_δ_rev]
    refine H.component_edge_of_whiskerRight_comp _
      ((congrArg (· ▷ _ ≫ H.h) ((Category.assoc _ _ _).trans ((_ ≫= Category.assoc _ _ _).trans
        ι_one_comp_inr_comp_inl_comp_underIso_hom)).symm).trans ?_)
    have hp' : boundary.ι 1 ≫ p = const (vertex τ 1 0) := by
      rw [← h, corners_def, boundary.ι_one_comp_descOne, yonedaEquiv_symm_zero]
    rw [comp_whiskerRight, Category.assoc, hG, comp_whiskerRight, Category.assoc, hp,
      whiskerRight_fst_assoc, hp', Edge.id_edge, σ_zero_eq_yonedaEquiv_const,
      Equiv.symm_apply_apply, comp_const, comp_const]
  refine ⟨H, (H.vertexComponent_edge 1 0).trans key, ?_, ?_⟩
  · simpa using congr_eqToHom_comp_homMk_comp_eqToHom (H.vertexComponent 0 0) (f.map (slice.π p))
      ((H.vertexComponent_edge 0 0).trans key₀) rfl rfl (congrArg _ (π_toSlice h).symm)
      (congrArg _ (π_toSlice h'))
  · simpa using congr_eqToHom_comp_homMk_comp_eqToHom (H.vertexComponent 1 1) (ε.map (coslice.π p))
      ((H.vertexComponent_edge 1 1).trans key₁) rfl rfl (congrArg _ (π_toUnder h).symm)
      (congrArg _ (π_toUnder h'))

omit [Quasicategory C] in
/-- The spans of two squares with the same edge from `(0, 0)` to `(1, 0)` and the same terminal
vertex `(0, 1)` are joined by an equivalence of cones over the degenerate edge at the cone
point. -/
private lemma exists_edge_toSlice {y o : C _⦋0⦌} (ho : C.IsTerminalVertex o)
    {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = boundary.descOne y o)
    (h' : corners τ' = boundary.descOne y o) (he : (edgeFst τ 0).edge = (edgeFst τ' 0).edge) :
    ∃ e : (slice _).Edge (toSlice h) (toSlice h'),
      (e.map (slice.π _)).edge = (Edge.id (vertex τ 0 0)).edge ∧ IsIso (homMk e) := by
  have w : boundary.ι 1 ≫ boundary.descOne y o ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  obtain ⟨e, he, hi⟩ := exists_edge_isEquivalence_of_rlp_monomorphisms
    (slice.rlp_map_ι_one_descOne y ho) (slice.map_ι_one_app_eq_of_leg_edge_eq
      ((leg_toSlice_ι_one h).trans (he.trans (leg_toSlice_ι_one h').symm)) w)
  refine ⟨e, ?_, hi.isIso_homotopyCategoryHomMk⟩
  have hπ {n} (t : (slice (boundary.descOne y o)).obj n) : (slice.π (yonedaEquiv.symm y)).app _
      ((slice.map _ _ w).app _ t) = (slice.π (boundary.descOne y o)).app _ t := by
    rw [← NatTrans.comp_app_apply, slice.map_π, Category.comp_id]
  have h₃ := congrArg ((slice.π (yonedaEquiv.symm y)).app _) he
  rw [Edge.map_edge, hπ, ← Edge.map_edge, ← Edge.map_edge, Edge.map_id, hπ] at h₃
  rw [h₃, π_toSlice]

/-- **Two pushout squares on one edge are isomorphic**: for pushout squares with the same edge from
`(0, 0)` to `(1, 0)` and the same terminal vertex `(0, 1)`, there is a natural transformation whose
components at the two endpoints of the edge represent identities in the homotopy category, and whose
component at `(1, 1)` is invertible in the homotopy category. -/
theorem IsPushoutSquare.exists_homotopy_isIso {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (hτ : IsPushoutSquare τ) (hτ' : IsPushoutSquare τ')
    (he : (edgeFst τ 0).edge = (edgeFst τ' 0).edge) (hv : vertex τ 0 1 = vertex τ' 0 1)
    (ho : C.IsTerminalVertex (vertex τ 0 1)) :
    ∃ H : Homotopy τ τ', (∀ a h, homMk (H.vertexComponent a 0) = eqToHom (congrArg mk h)) ∧
      IsIso (homMk (H.vertexComponent 1 1)) := by
  have hy : vertex τ 1 0 = vertex τ' 1 0 := by
    rw [← (edgeFst τ 0).tgt_eq, he, (edgeFst τ' 0).tgt_eq]
  have h := corners_def τ
  have h' : corners τ' = boundary.descOne (vertex τ 1 0) (vertex τ 0 1) := by
    rw [hy, hv, corners_def]
  obtain ⟨e, he, hi⟩ := exists_edge_toSlice ho h h' he
  obtain ⟨H, h₁₀, h₀₀, h₁₁⟩ := square.exists_homotopy_of_compatible h h'
    (slice.under.compatible_isoOfIsInitialVertex_hom (asIso (homMk e))
      ((isInitialVertex_toUnder_iff h).2 hτ) ((isInitialVertex_toUnder_iff h').2 hτ'))
  refine ⟨H, fun a hv ↦ ?_, ?_⟩
  · fin_cases a
    · refine h₀₀.trans ?_
      simpa using congr_eqToHom_comp_homMk_comp_eqToHom (e.map (slice.π _))
        (Edge.id (vertex τ 0 0)) he (congrArg mk (π_toSlice h).symm) (congrArg mk (π_toSlice h'))
        rfl (congrArg mk hv)
    · exact homMk_eq_eqToHom hv h₁₀
  · rw [h₁₁]
    exact IsIso.comp_isIso' (eqToIso (congrArg mk (π_toUnder h).symm)).isIso_hom
      (IsIso.comp_isIso' (Functor.map_isIso _ _) (eqToIso (congrArg mk (π_toUnder h'))).isIso_hom)

end SSet
