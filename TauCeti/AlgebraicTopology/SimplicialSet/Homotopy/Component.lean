/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# The components of a homotopy

A homotopy `H` between maps `f g : K ⟶ C` of simplicial sets is a natural transformation: it has
a component `H.component v : f v ⟶ g v` at every vertex `v` of `K`, the edge along which it moves
the image of `v`. This file relates the components to restrictions of the homotopy, proves that
their classes in the homotopy category of `C` are natural in `v`, and relates them to the class of
`H` in the homotopy category of `Fun(K, C)`.

Components are edges between vertices which are often equal only propositionally. The lemmas on
classes are therefore stated as equivalences between equations, so that they can be used without
transport along equalities of vertices.

## Main definitions

* `SSet.Homotopy.component`: the component of a homotopy at a vertex.
* `SSet.Homotopy.toHom`: the class of a homotopy in the homotopy category of `Fun(K, C)`.

## Main results

* `SSet.Homotopy.component_edge_eq_of_whiskerRight_comp` and
  `SSet.Homotopy.component_edge_of_whiskerRight_comp`: the components of a homotopy are read off
  from its restrictions.
* `SSet.Homotopy.homMk_map_comp_homMk_component`: the classes of the components are natural.
* `SSet.Homotopy.homMk_component_eq_iff`: the class of a component is the image of the class of the
  homotopy under evaluation.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.7, for functor categories of quasicategories.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

namespace HomotopyCategory

variable {X : SSet.{u}}

/-- Two pairs of edges with the same underlying `1`-simplices have equal classes at the same
time. -/
lemma homMk_eq_homMk_iff_of_edge_eq {x y x' y' : X _⦋0⦌} {a b : X.Edge x y}
    {a' b' : X.Edge x' y'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) :
    homMk a = homMk b ↔ homMk a' = homMk b' := by
  obtain rfl : x = x' := by rw [← a.src_eq, ← a'.src_eq, ha]
  obtain rfl : y = y' := by rw [← a.tgt_eq, ← a'.tgt_eq, ha]
  rw [Edge.ext ha, Edge.ext hb]

/-- Two squares of edges with the same underlying `1`-simplices commute at the same time in the
homotopy category. -/
lemma homMk_comp_homMk_eq_iff_of_edge_eq {x y z w x' y' z' w' : X _⦋0⦌}
    {a : X.Edge x y} {b : X.Edge y w} {c : X.Edge x z} {d : X.Edge z w}
    {a' : X.Edge x' y'} {b' : X.Edge y' w'} {c' : X.Edge x' z'} {d' : X.Edge z' w'}
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hc : c.edge = c'.edge)
    (hd : d.edge = d'.edge) :
    homMk a ≫ homMk b = homMk c ≫ homMk d ↔ homMk a' ≫ homMk b' = homMk c' ≫ homMk d' := by
  obtain rfl : x = x' := by rw [← a.src_eq, ← a'.src_eq, ha]
  obtain rfl : y = y' := by rw [← a.tgt_eq, ← a'.tgt_eq, ha]
  obtain rfl : z = z' := by rw [← c.tgt_eq, ← c'.tgt_eq, hc]
  obtain rfl : w = w' := by rw [← d.tgt_eq, ← d'.tgt_eq, hd]
  rw [Edge.ext ha, Edge.ext hb, Edge.ext hc, Edge.ext hd]

end HomotopyCategory

namespace Homotopy

open HomotopyCategory

variable {K L C : SSet.{u}} {f g : K ⟶ C}

/-- The component of a homotopy from `f` to `g` at a vertex `v`: the edge from `f v` to `g v`
along which the homotopy moves the image of `v`. -/
noncomputable def component (H : Homotopy f g) (v : K _⦋0⦌) : C.Edge (f.app _ v) (g.app _ v) :=
  (((ihomEdgeEquiv f g).symm H).map (evalAt v C)).ofEq
    (evalAt_app_ihomObj₀Equiv_symm v f) (evalAt_app_ihomObj₀Equiv_symm v g)

/-- The component of a homotopy at `v` is its restriction to `{v} × Δ[1]`. -/
lemma component_edge (H : Homotopy f g) (v : K _⦋0⦌) :
    (H.component v).edge = yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ H.h) :=
  ihomEdgeEquiv_symm_map_evalAt_edge K H v

/-- The components of a homotopy are the images of the vertical edges of the cylinder. -/
lemma component_edge_eq_app (H : Homotopy f g) (v : K _⦋0⦌) :
    (H.component v).edge = H.h.app _ (verticalEdge v) := by
  rw [component_edge, yonedaEquiv_comp, yonedaEquiv_lift_const_id]

/-- The components of a constant homotopy are degenerate edges. -/
lemma component_edge_of_h_eq (H : Homotopy f f) (h : H.h = fst _ _ ≫ f) (v : K _⦋0⦌) :
    (H.component v).edge = (Edge.id (f.app _ v)).edge := by
  rw [component_edge, h, lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]

/-- Restricting a homotopy along `e` restricts its components. -/
@[simp]
lemma component_precomp (H : Homotopy f g) (e : L ⟶ K) (v : L _⦋0⦌) :
    (H.precomp e).component v = H.component (e.app _ v) :=
  Edge.ext (by rw [component_edge, component_edge, precomp_h, lift_whiskerRight_assoc, const_comp])

/-- If a homotopy `H` restricts along `j` to the homotopy `H'`, then the components of `H'` are
those of `H` at the images under `j`. -/
lemma component_edge_eq_of_whiskerRight_comp {f' g' : L ⟶ C} (H : Homotopy f g)
    (H' : Homotopy f' g') (j : L ⟶ K) (h : j ▷ Δ[1] ≫ H.h = H'.h) {v : L _⦋0⦌} {w : K _⦋0⦌}
    (hw : j.app _ v = w) : (H.component w).edge = (H'.component v).edge := by
  subst hw
  rw [component_edge, component_edge, ← h, lift_whiskerRight_assoc, const_comp]

/-- The restriction of a homotopy along a point `j` is its component at `j`. -/
lemma whiskerRight_comp_h (H : Homotopy f g) (j : Δ[0] ⟶ K) :
    j ▷ Δ[1] ≫ H.h = snd _ _ ≫ yonedaEquiv.symm (H.component (yonedaEquiv j)).edge := by
  have hj : const (yonedaEquiv j) = j := by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hj' : j ▷ Δ[1] = snd _ _ ≫ lift (const (yonedaEquiv j)) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, Category.assoc, lift_fst, comp_const, ← comp_const (fst _ _), hj]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  rw [component_edge, Equiv.symm_apply_apply, hj', Category.assoc]

/-- If a homotopy restricts along a point `j` to the edge `e`, then `e` is its component at `j`. -/
lemma component_edge_of_whiskerRight_comp (H : Homotopy f g) (j : Δ[0] ⟶ K) {e : C _⦋1⦌}
    (h : j ▷ Δ[1] ≫ H.h = snd _ _ ≫ yonedaEquiv.symm e) :
    (H.component (yonedaEquiv j)).edge = e := by
  rw [whiskerRight_comp_h] at h
  have h' := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫= h
  rwa [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp,
    yonedaEquiv.symm.apply_eq_iff_eq] at h'

/-- The restrictions of two homotopies along `e` have components of the same class at `v` exactly
when the homotopies do at `e v`. -/
lemma homMk_component_precomp_eq_iff (H H' : Homotopy f g) (e : L ⟶ K) {v : L _⦋0⦌} {w : K _⦋0⦌}
    (h : e.app _ v = w) :
    homMk ((H.precomp e).component v) = homMk ((H'.precomp e).component v) ↔
      homMk (H.component w) = homMk (H'.component w) := by
  subst h
  rw [component_precomp, component_precomp]

/-- **Components are natural**: for an edge `e : v ⟶ w` of the source, the image of `e` under `f`
followed by the component at `w` has the same class as the component at `v` followed by the image
of `e` under `g`. -/
@[reassoc]
lemma homMk_map_comp_homMk_component (H : Homotopy f g) {v w : K _⦋0⦌} (e : K.Edge v w) :
    homMk (e.map f) ≫ homMk (H.component w) = homMk (H.component v) ≫ homMk (e.map g) := by
  let t : (Δ[1] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.edge 1 0 1 (by decide)) (by ext i; fin_cases i; rfl)
      (by ext i; fin_cases i; rfl)
  have h₀ : ((e.tensor (.id (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)))).map H.h).edge =
      (e.map f).edge :=
    congr($(H.h₀).app _ e.edge)
  have h₁ : ((e.tensor (.id (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)))).map H.h).edge =
      (e.map g).edge :=
    congr($(H.h₁).app _ e.edge)
  have hc (w : K _⦋0⦌) : (((Edge.id w).tensor t).map H.h).edge = (H.component w).edge := by
    rw [component_edge_eq_app, Edge.map_edge]
    exact congrArg _ (Prod.ext (verticalEdge_fst w).symm (verticalEdge_snd w).symm)
  let d : C.Edge (f.app _ v) (g.app _ w) := ((e.tensor t).map H.h).ofEq
    congr($(H.h₀).app _ v) congr($(H.h₁).app _ w)
  exact (homMk_comp_homMk
      ((((Edge.CompStruct.compId e).tensor (.idComp t)).map H.h).ofEq h₀ (hc w) rfl :
        Edge.CompStruct _ _ d)).trans
    (homMk_comp_homMk
      ((((Edge.CompStruct.idComp e).tensor (.compId t)).map H.h).ofEq (hc v) h₁ rfl)).symm

/-! ### The morphism defined by a homotopy -/

/-- The class of a homotopy from `f` to `g` in the homotopy category of `Fun(K, C)`. -/
noncomputable def toHom (H : Homotopy f g) :
    mk ((ihomObj₀Equiv K C).symm f) ⟶ mk ((ihomObj₀Equiv K C).symm g) :=
  homMk ((ihomEdgeEquiv f g).symm H)

/-- The class of a homotopy is the class of the edge of `Fun(K, C)` it defines. -/
lemma toHom_eq_homMk (H : Homotopy f g) : H.toHom = homMk ((ihomEdgeEquiv f g).symm H) :=
  (rfl)

/-- Restriction along `e` identifies the classes of two homotopies exactly when the restricted
homotopies have the same class. -/
lemma toHom_precomp_eq_iff (H H' : Homotopy f g) (e : L ⟶ K) :
    (H.precomp e).toHom = (H'.precomp e).toHom ↔
      (mapHomotopyCategory ((pre e).app C)).map H.toHom =
        (mapHomotopyCategory ((pre e).app C)).map H'.toHom := by
  have h (H : Homotopy f g) : ((ihomEdgeEquiv _ _).symm (H.precomp e)).edge =
      (((ihomEdgeEquiv _ _).symm H).map ((pre e).app C)).edge := by
    rw [Edge.map_edge, ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge,
      ← yonedaEquiv_comp, curry_pre_app, precomp_h]
  exact homMk_eq_homMk_iff_of_edge_eq (h H) (h H')

/-- The components of two homotopies at `v` have the same class exactly when evaluation at `v`
identifies the classes of the homotopies. -/
lemma homMk_component_eq_iff (H H' : Homotopy f g) (v : K _⦋0⦌) :
    homMk (H.component v) = homMk (H'.component v) ↔
      (mapHomotopyCategory (evalAt v C)).map H.toHom =
        (mapHomotopyCategory (evalAt v C)).map H'.toHom :=
  homMk_eq_homMk_iff_of_edge_eq rfl rfl

end Homotopy

end SSet
