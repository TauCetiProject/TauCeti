/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import TauCeti.AlgebraicTopology.SimplexCategory.LastVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HeteroMap
public import TauCeti.CategoryTheory.Elements.ComposableArrows
public import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Adjunction.Evaluation
import TauCeti.AlgebraicTopology.SimplexCategory.RestrictFront

/-!
# The nerve of the category of simplices and the last vertex map

The category of simplices of a simplicial set `S` is Mathlib's `S.Elementsᵒᵖ`. Its objects are the
pairs `(n, x)` of a natural number `n` and an `n`-simplex `x` of `S`, and a map from `(n, x)` to
`(m, y)` is a monotone map `α : ⦋n⦌ ⟶ ⦋m⦌` with `α^* y = x`. This file studies its nerve as a
functor of `S`, `SSet.simplicesNerve`, and the natural last vertex map `SSet.lastVertexMap` from
this nerve to `S`. The last vertex map compares an arbitrary simplicial set with the nerve of a
category: it sends the maps of simplices that preserve the last vertex to degenerate edges.

The functor `SSet.simplicesNerve` preserves monomorphisms and colimits, so statements about the last
vertex map reduce to standard simplices. For `S = Δ[n]` the last vertex map has the section
`SSet.stdSimplex.toSimplicesNerve`, and the other composite is the map of nerves of the endofunctor
of the category of simplices that sends a simplex to the initial segment of `Δ[n]` ending at its
last vertex. This endofunctor receives a natural transformation from the identity functor, the unit
of `SSet.stdSimplex.lastObjectAdjunction`, whose components preserve the last vertex.

The subdivision of `S` also has a last vertex map, `TauCeti.SSet.lastVertex`. It is a different map:
the category of simplices contains the degenerate simplices and is in general not a preorder.

## Main definitions

* `SSet.simplicesNerve`: the functor `S ↦ nerve S.Elementsᵒᵖ`.
* `SSet.lastVertexMap`: the last vertex map `nerve S.Elementsᵒᵖ ⟶ S`, natural in `S`.
* `SSet.lastVertexEdges S`: the edges of the nerve given by the maps that preserve the last vertex.
* `CategoryTheory.nerve.lastObject C`: the functor from the category of simplices of `nerve C` to
  `C` that sends a string of composable arrows to its last object.
* `SSet.stdSimplex.lastObject`, `SSet.stdSimplex.initialSegment`,
  `SSet.stdSimplex.lastObjectAdjunction`: the last object functor of `Δ[n]` and its right adjoint.
* `SSet.stdSimplex.toSimplicesNerve`: the section of the last vertex map of `Δ[n]`.

## Main results

* `SSet.lastVertexMap_app_mem_degenerate`: the last vertex map sends the edges in
  `SSet.lastVertexEdges S` to degenerate edges.
* `SSet.exists_mem_lastVertexEdges_of_app_eq`: such edges lift along a map `S ⟶ T` when their target
  simplex does.
* `SSet.simplicesNerve` preserves monomorphisms and colimits (instances).
* `CategoryTheory.nerve.lastVertexMap_app_nerve`: the last vertex map of `nerve C` is the map of
  nerves of the last object functor.
* `SSet.stdSimplex.toSimplicesNerve_comp_lastVertexMap_app`,
  `SSet.stdSimplex.lastVertexMap_app_comp_toSimplicesNerve`: the two composites of the last vertex
  map of `Δ[n]` with its section.

## References

* P. S. Hirschhorn, *Model Categories and Their Localizations*, §18.9.
* J. Lurie, *Kerodon*, Corollary 6.3.6.5 (tag 04JV) and Theorem 11.9.11.4 (tag 01NC), where these
  edges present `S` as a localization of the nerve of its category of simplices.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w' w v u

namespace SSet

variable {S T : SSet.{u}}

/-! ### The nerve of the category of simplices -/

/-- The nerve of the category of simplices `S.Elementsᵒᵖ`, as a functor of the simplicial set `S`.
A map `f : S ⟶ T` acts by the functor `(NatTrans.mapElements f).op`. -/
-- As for `nerve`, the type of simplices must reduce to a type of strings of composable arrows.
@[expose]
def simplicesNerve : SSet.{u} ⥤ SSet.{u} :=
  Functor.elementsFunctor ⋙ Cat.opFunctor ⋙ nerveFunctor

lemma simplicesNerve_obj (S : SSet.{u}) : simplicesNerve.obj S = nerve S.Elementsᵒᵖ := rfl

lemma simplicesNerve_map (f : S ⟶ T) :
    simplicesNerve.map f = nerveMap (NatTrans.mapElements f).op := rfl

/-- The last vertex map commutes with the simplicial operators. -/
private lemma map_lastVertices_whiskerLeft {k l : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌)
    (s : ComposableArrows S.Elementsᵒᵖ k) :
    S.map (ComposableArrows.lastVertices (((Functor.Elements.π S).leftOp.mapComposableArrows l).obj
        (s.whiskerLeft (SimplexCategory.toCat.map f).toFunctor))).op
        (s.obj (f.toOrderHom (Fin.last l))).unop.val =
      S.map f.op (S.map (ComposableArrows.lastVertices
        (((Functor.Elements.π S).leftOp.mapComposableArrows k).obj s)).op s.right.unop.val) := by
  have h := ComposableArrows.lastVertices_whiskerLeft_comp
    (((Functor.Elements.π S).leftOp.mapComposableArrows k).obj s) f
  refine (congrArg (S.map _)
    (s.map (homOfLE (Fin.le_last (f.toOrderHom (Fin.last l))))).unop.map_val).symm.trans ?_
  refine (S.map_comp_apply _ _ _).symm.trans (.trans ?_ (S.map_comp_apply _ _ _))
  exact congr(S.map (Quiver.Hom.op $h) s.right.unop.val)

/-- The last vertex map `N(S.Elementsᵒᵖ) ⟶ S` from the nerve of the category of simplices of `S`,
natural in `S`. It sends a string `x₀ ⟶ ⋯ ⟶ x_k` of simplices, `x_i` of dimension `m_i`, to the
`k`-simplex `ℓ^* x_k`, where `ℓ : ⦋k⦌ ⟶ ⦋m_k⦌` sends `i` to the image of the last vertex of `⦋m_i⦌`
under the composite `⦋m_i⦌ ⟶ ⦋m_k⦌` (`CategoryTheory.ComposableArrows.lastVertices`). -/
def lastVertexMap : simplicesNerve.{u} ⟶ 𝟭 SSet.{u} where
  app S :=
    { app n := ↾fun s : ComposableArrows S.Elementsᵒᵖ n.unop.len ↦
        S.map (ComposableArrows.lastVertices
          (((Functor.Elements.π S).leftOp.mapComposableArrows _).obj s)).op s.right.unop.val
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s ↦
        map_lastVertices_whiskerLeft f.unop s }
  naturality _ _ f := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (f.naturality_apply _ _).symm)

/-- The last vertex map sends a string `x₀ ⟶ ⋯ ⟶ x_k` of simplices to `ℓ^* x_k`, where `ℓ` is the
map of last vertices of the underlying string of the simplex category. -/
lemma lastVertexMap_app_app {k : ℕ} (s : ComposableArrows S.Elementsᵒᵖ k) :
    dsimp% (lastVertexMap.app S).app (op ⦋k⦌) s =
      S.map (ComposableArrows.lastVertices
        (((Functor.Elements.π S).leftOp.mapComposableArrows k).obj s)).op s.right.unop.val :=
  (rfl)

/-- The last vertex map sends the vertex of the nerve given by an `n`-simplex `x` to the last vertex
of `x`. -/
lemma lastVertexMap_app_nerveEquiv_symm (x : S.Elementsᵒᵖ) :
    dsimp% (lastVertexMap.app S).app (op ⦋0⦌) (nerveEquiv.symm x) =
      S.map (SimplexCategory.const ⦋0⦌ x.unop.obj.unop (Fin.last _)).op x.unop.val := by
  have h := ComposableArrows.lastVertices_eq_const_zero
    (((Functor.Elements.π S).leftOp.mapComposableArrows 0).obj (nerveEquiv.symm x))
  exact congr(S.map (Quiver.Hom.op $h) x.unop.val)

/-! ### The edges that preserve the last vertex -/

variable (S) in
/-- The set of the edges of the nerve of the category of simplices of `S` that are given by the maps
`(n, x) ⟶ (m, y)` whose underlying map `α : ⦋n⦌ ⟶ ⦋m⦌` preserves the last vertex, `α n = m`. -/
def lastVertexEdges : Set ((simplicesNerve.obj S) _⦋1⦌) :=
  {e : ComposableArrows S.Elementsᵒᵖ 1 |
    TauCeti.SimplexCategory.preservesTop e.hom.unop.hom.unop}

lemma mem_lastVertexEdges_iff (e : ComposableArrows S.Elementsᵒᵖ 1) :
    e ∈ S.lastVertexEdges ↔ TauCeti.SimplexCategory.preservesTop e.hom.unop.hom.unop :=
  Iff.rfl

/-- The edge of a map of simplices is in `S.lastVertexEdges` exactly when the map preserves the last
vertex. -/
@[simp]
lemma mk₁_mem_lastVertexEdges_iff {x y : S.Elementsᵒᵖ} (g : x ⟶ y) :
    ComposableArrows.mk₁ g ∈ S.lastVertexEdges ↔
      TauCeti.SimplexCategory.preservesTop g.unop.hom.unop :=
  Iff.rfl

/-- The last vertex map sends an edge that preserves the last vertex to the degenerate edge at the
last vertex of its target. -/
lemma lastVertexMap_app_eq_σ {e : ComposableArrows S.Elementsᵒᵖ 1} (he : e ∈ S.lastVertexEdges) :
    dsimp% (lastVertexMap.app S).app (op ⦋1⦌) e =
      S.σ 0 (S.map (SimplexCategory.const ⦋0⦌ e.right.unop.obj.unop (Fin.last _)).op
        e.right.unop.val) := by
  refine .trans ?_ (S.map_comp_apply _ _ _)
  have h := ComposableArrows.lastVertices_eq_const_one
    (((Functor.Elements.π S).leftOp.mapComposableArrows 1).obj e)
    ((TauCeti.SimplexCategory.preservesTop_iff _).1 he)
  exact congr(S.map (Quiver.Hom.op $h) e.right.unop.val)

/-- The last vertex map sends the edges that preserve the last vertex to degenerate edges. -/
lemma lastVertexMap_app_mem_degenerate {e : (simplicesNerve.obj S) _⦋1⦌}
    (he : e ∈ S.lastVertexEdges) :
    dsimp% (lastVertexMap.app S).app (op ⦋1⦌) e ∈ S.degenerate 1 := by
  rw [lastVertexMap_app_eq_σ he]
  exact σ_mem_degenerate _ _ _

/-- For a map `f : S ⟶ T`, the image of an edge preserves the last vertex exactly when the edge
does. -/
@[simp]
lemma simplicesNerve_map_app_mem_lastVertexEdges_iff (f : S ⟶ T)
    (e : (simplicesNerve.obj S) _⦋1⦌) :
    (simplicesNerve.map f).app (op ⦋1⦌) e ∈ T.lastVertexEdges ↔ e ∈ S.lastVertexEdges :=
  Iff.rfl

/-- Let `f : S ⟶ T`. An edge of the nerve for `T` that preserves the last vertex and whose target
simplex is the image of a simplex `x` of `S` is the image of an edge of the nerve for `S` that
preserves the last vertex and has target `x`. -/
lemma exists_mem_lastVertexEdges_of_app_eq (f : S ⟶ T) {e : ComposableArrows T.Elementsᵒᵖ 1}
    (he : e ∈ T.lastVertexEdges) (x : S.obj e.right.unop.obj)
    (hx : f.app _ x = e.right.unop.val) :
    ∃ e' : ComposableArrows S.Elementsᵒᵖ 1, e' ∈ S.lastVertexEdges ∧ e'.right.unop = .mk x ∧
      (simplicesNerve.map f).app (op ⦋1⦌) e' = e := by
  obtain ⟨e', rfl, h⟩ := Functor.Elements.exists_mapComposableArrows_obj_eq f e x hx
  exact ⟨e', he, h, rfl⟩

/-! ### Monomorphisms and colimits -/

/-! By `CategoryTheory.Functor.Elements.composableArrowsOpEquiv`, the `k`-simplices of the nerve of
the category of simplices of `S` are the pairs of a string `⦋m₀⦌ ⟶ ⋯ ⟶ ⦋m_k⦌` of the simplex
category and an `m_k`-simplex of `S`, that is the coproduct over these strings of the sets of
`m_k`-simplices of `S`. -/

/-- The nerve of the category of simplices preserves monomorphisms. -/
instance : simplicesNerve.{u}.PreservesMonomorphisms where
  preserves f _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    exact Functor.Elements.injective_mapComposableArrows_obj fun X ↦
      (mono_iff_injective _).1 inferInstance

/-- The nerve of the category of simplices preserves all colimits. -/
instance : PreservesColimitsOfSize.{w, w'} simplicesNerve.{u} where
  preservesColimitsOfShape {J _} := by
    refine preservesColimitsOfShape_of_evaluation _ _ fun n ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    -- For a string `d` of the simplex category with last object `⦋m⦌`, the `m`-simplices of the
    -- colimit are the colimit of the `m`-simplices of the diagram.
    have hd (d : ComposableArrows SimplexCategory n.unop.len) :
        IsColimit (((evaluation _ _).obj (op d.right)).mapCocone c) := isColimitOfPreserves _ hc
    let e (S : SSet.{u}) := Functor.Elements.composableArrowsOpEquiv S n.unop.len
    have he {S T : SSet.{u}} (f : S ⟶ T) (d : ComposableArrows SimplexCategory n.unop.len)
        (x : S.obj (op d.right)) :
        (simplicesNerve.map f).app n ((e S).symm ⟨d, x⟩) = (e T).symm ⟨d, f.app _ x⟩ :=
      (congrArg ((simplicesNerve.map f).app n)
        (Functor.Elements.composableArrowsOpEquiv_symm_apply ⟨d, x⟩)).trans
        ((Functor.Elements.mapComposableArrows_obj_composableArrowsOpMk f d x).trans
          (Functor.Elements.composableArrowsOpEquiv_symm_apply ⟨d, _⟩).symm)
    -- A cocone `t` under the strings of simplices restricts to one under the simplices over `d`.
    let r (t : Cocone (K ⋙ simplicesNerve ⋙ (evaluation _ _).obj n))
        (d : ComposableArrows SimplexCategory n.unop.len) :
        Cocone (K ⋙ (evaluation _ _).obj (op d.right)) :=
      { pt := t.pt
        ι :=
          { app j := ↾fun x ↦ t.ι.app j ((e (K.obj j)).symm ⟨d, x⟩)
            naturality j j' f := ConcreteCategory.hom_ext _ _ fun x ↦
              (congrArg (t.ι.app j') (he (K.map f) d x)).symm.trans congr($(t.w f) _) } }
    let g (t : Cocone (K ⋙ simplicesNerve ⋙ (evaluation _ _).obj n))
        (p : Σ d : ComposableArrows SimplexCategory n.unop.len, c.pt.obj (op d.right)) :
        t.pt := (hd p.1).desc (r t p.1) p.2
    have hg (t) (j : J) (d : ComposableArrows SimplexCategory n.unop.len)
        (x : (K.obj j).obj (op d.right)) :
        g t (e c.pt ((simplicesNerve.map (c.ι.app j)).app n ((e (K.obj j)).symm ⟨d, x⟩))) =
          t.ι.app j ((e (K.obj j)).symm ⟨d, x⟩) := by
      refine (congrArg (fun s ↦ g t (e c.pt s)) (he (c.ι.app j) d x)).trans ?_
      refine (congrArg (g t) ((e c.pt).apply_symm_apply _)).trans ?_
      exact congr($((hd d).fac (r t d) j) x)
    refine ⟨{ desc t := ↾fun s ↦ g t (e c.pt s)
              fac t j := ConcreteCategory.hom_ext _ _ fun s ↦ ?_
              uniq t m hm := ConcreteCategory.hom_ext _ _ fun s ↦ ?_ }⟩
    · obtain ⟨⟨d, x⟩, rfl⟩ := (e (K.obj j)).symm.surjective s
      exact hg t j d x
    · obtain ⟨⟨d, y⟩, rfl⟩ := (e c.pt).symm.surjective s
      obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit (hd d) y
      have hx := he (c.ι.app j) d x
      exact (congrArg m hx).symm.trans (congr($(hm j) _).trans
        ((hg t j d x).symm.trans (congrArg (fun s ↦ g t (e c.pt s)) hx)))

end SSet

namespace CategoryTheory.nerve

/-! ### The last vertex map of a nerve -/

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The last object functor from the category of simplices of `nerve C` to `C`: it sends a string of
composable arrows to its last object, and a map `(n, x) ⟶ (m, y)` over `α : ⦋n⦌ ⟶ ⦋m⦌` to the arrow
of the string `y` from the position `α n` to the end. -/
def lastObject : (nerve C).Elementsᵒᵖ ⥤ C where
  obj x := x.unop.val.obj (Fin.last _)
  map {x y} g :=
    eqToHom (congrArg (fun s : ComposableArrows C _ ↦ s.obj (Fin.last _)) g.unop.map_val.symm) ≫
      y.unop.val.map (homOfLE (Fin.le_last (g.unop.hom.unop.toOrderHom (Fin.last _))))
  map_id x := (Category.id_comp _).trans (x.unop.val.map_id _)
  map_comp := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ ⟨⟨g, hg⟩⟩ ⟨⟨h, hh⟩⟩
    dsimp only at g h
    obtain rfl : (nerve C).map h z = y := hh
    obtain rfl : (nerve C).map g ((nerve C).map h z) = x := hg
    -- After substituting the strings `x` and `y`, the three `eqToHom` are identities.
    refine (Category.id_comp _).trans (.trans ?_
      (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.id_comp _)).symm)
    exact (congrArg z.map (Subsingleton.elim _ _)).trans (z.map_comp _ _)

/-- The last object functor sends a string to its last object. -/
@[simp]
lemma lastObject_obj (x : (nerve C).Elementsᵒᵖ) :
    (lastObject C).obj x = x.unop.val.obj (Fin.last _) :=
  (rfl)

/-- The last object functor sends a map `(n, x) ⟶ (m, y)` over `α` to the arrow of the string `y`
from the position `α n` to the end. This is an equality of total arrows of `C`, since the last
object of `x` is only propositionally the object of `y` at the position `α n`. -/
lemma totalMk_lastObject_map {x y : (nerve C).Elementsᵒᵖ} (g : x ⟶ y) :
    (⟨_, _, (lastObject C).map g⟩ : Quiver.Total C) =
      ComposableArrows.totalArrow y.unop.val (g.unop.hom.unop.toOrderHom (Fin.last _)) (Fin.last _)
        (Fin.le_last _) := by
  obtain ⟨⟨x⟩⟩ := x
  obtain ⟨⟨g, hg⟩⟩ := g
  dsimp only at g
  obtain rfl : (nerve C).map g y.unop.val = x := hg
  refine .trans ?_ (ComposableArrows.totalArrow_def _ _ _ _).symm
  exact Quiver.Total.ext rfl rfl (heq_of_eq (Category.id_comp _))

/-- A map `(n, x) ⟶ (m, y)` over `α` of the category of simplices of `nerve C` identifies the arrows
of the string `x` with arrows of the string `y`, by reindexing along `α`. -/
private lemma totalArrow_val_eq {x y : (nerve C).Elementsᵒᵖ} (g : x ⟶ y)
    (i j : Fin (x.unop.obj.unop.len + 1)) (hij : i ≤ j) :
    ComposableArrows.totalArrow x.unop.val i j hij =
      ComposableArrows.totalArrow y.unop.val (g.unop.hom.unop.toOrderHom i)
        (g.unop.hom.unop.toOrderHom j) (g.unop.hom.unop.toOrderHom.monotone hij) := by
  obtain ⟨⟨x⟩⟩ := x
  obtain ⟨⟨g, hg⟩⟩ := g
  dsimp only at g
  obtain rfl : (nerve C).map g y.unop.val = x := hg
  exact totalArrow_map _ _ _ _ _

variable (C) in
/-- The last vertex map of the nerve of a category `C` is the map of nerves of the last object
functor. -/
theorem lastVertexMap_app_nerve :
    SSet.lastVertexMap.app (nerve C) = nerveMapHetero (lastObject C) := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _
    fun (s : ComposableArrows _ n.len) ↦ ComposableArrows.ext_of_totalArrow fun i j hij ↦ ?_)
  -- Both sides are arrows of the last string of `s`, between the images of the last positions of
  -- the `i`-th and the `j`-th string.
  have hl : ComposableArrows.totalArrow ((SSet.lastVertexMap.app (nerve C)).app (op n) s) i j hij =
      ComposableArrows.totalArrow s.right.unop.val _ _ _ := totalArrow_map _ _ i j hij
  have hr : ComposableArrows.totalArrow ((nerveMapHetero (lastObject C)).app (op n) s) i j hij =
      ComposableArrows.totalArrow s.right.unop.val _ _ _ :=
    calc
      _ = (((lastObject C).mapComposableArrows n.len).obj s).totalArrow i j hij :=
        congrArg (fun t : ComposableArrows C n.len ↦ t.totalArrow i j hij) (nerveMapHetero_app _ s)
      _ = ⟨_, _, (lastObject C).map (s.map (homOfLE hij))⟩ :=
        ComposableArrows.totalArrow_def _ _ _ _
      _ = _ := totalMk_lastObject_map (s.map (homOfLE hij))
      _ = _ := totalArrow_val_eq (s.map (homOfLE (Fin.le_last j))) _ _ _
  have h : s.map (homOfLE (Fin.le_last i)) =
      s.map (homOfLE hij) ≫ s.map (homOfLE (Fin.le_last j)) :=
    (congrArg s.map (Subsingleton.elim _ _)).trans (s.map_comp _ _)
  have key {m : ℕ} (F : ComposableArrows C m) {a a' b b' : Fin (m + 1)} (ha : a = a') (hb : b = b')
      (hab : a ≤ b) (hab' : a' ≤ b') : F.totalArrow a b hab = F.totalArrow a' b' hab' := by
    subst ha hb
    rfl
  let d := ((Functor.Elements.π (nerve C)).leftOp.mapComposableArrows n.len).obj s
  exact hl.trans ((key _
    ((d.lastVertices_toOrderHom_apply i).trans congr(($h).unop.hom.unop.toOrderHom (Fin.last _)))
    (d.lastVertices_toOrderHom_apply j) _ _).trans hr.symm)

end CategoryTheory.nerve

namespace SSet

namespace stdSimplex

/-! ### The last vertex map of a standard simplex -/

variable (n : ℕ)

/-- The last object functor from the category of simplices of `Δ[n]` to `ULift (Fin (n + 1))`: it
sends a simplex to its last vertex. It is `CategoryTheory.nerve.lastObject` under the identification
`SSet.stdSimplex.isoNerve` of `Δ[n]` with a nerve. -/
def lastObject : (Δ[n] : SSet.{u}).Elementsᵒᵖ ⥤ ULift.{u} (Fin (n + 1)) :=
  (NatTrans.mapElements (isoNerve n).hom).op ⋙ nerve.lastObject _

variable {n} in
/-- The last object functor sends a simplex of `Δ[n]` to its last vertex. -/
@[simp]
lemma lastObject_obj_op_mk {d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    (lastObject n).obj (op (.mk x)) = ULift.up (x (Fin.last d)) :=
  (rfl)

/-- The last vertex map of `Δ[n]` is the map of nerves of the last object functor, under the
identification of `Δ[n]` with a nerve. -/
theorem lastVertexMap_app_comp_isoNerve_hom :
    lastVertexMap.app Δ[n] ≫ (isoNerve.{u} n).hom = nerveMapHetero.{u, u} (lastObject n) := by
  refine (lastVertexMap.naturality (isoNerve.{u} n).hom).symm.trans ?_
  rw [nerve.lastVertexMap_app_nerve, simplicesNerve_map]
  exact nerveMap_comp_nerveMapHetero _ _

/-- Two maps of simplices of `Δ[n]` to the inclusion of an initial segment are equal, because the
inclusion is injective. -/
private lemma subsingleton_hom_initialSegment {n m : ℕ} (h : 0 + m ≤ n)
    (x : (Δ[n] : SSet.{u}).Elementsᵒᵖ) :
    Subsingleton (x ⟶ op (.mk (objEquiv.{u}.symm (SimplexCategory.subinterval 0 m h)))) := by
  refine ⟨fun f g ↦ Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj ?_))⟩
  have hfg : f.unop.hom.unop ≫ SimplexCategory.subinterval 0 m h =
      g.unop.hom.unop ≫ SimplexCategory.subinterval 0 m h :=
    objEquiv.symm.injective (f.unop.map_val.trans g.unop.map_val.symm)
  simpa using congr($hfg ≫ SimplexCategory.subintervalRetraction n 0 m)

/-- The functor that sends `i` to the inclusion `⦋i⦌ ⟶ ⦋n⦌` of the initial segment `0, …, i`, a
simplex of `Δ[n]`. It is right adjoint to `SSet.stdSimplex.lastObject`. -/
-- The objects must reduce, so that the underlying maps have their stated sources and targets.
@[expose]
def initialSegment : ULift.{u} (Fin (n + 1)) ⥤ (Δ[n] : SSet.{u}).Elementsᵒᵖ where
  obj i := op (.mk (objEquiv.{u}.symm (SimplexCategory.subinterval 0 i.down (by omega))))
  map {i j} h := (Functor.Elements.homMk
    (SimplexCategory.subinterval 0 i.down (by simpa using h.le)).op (by
      exact congrArg objEquiv.{u}.symm (TauCeti.SimplexCategory.subinterval_comp_subinterval
        0 i.down 0 0 (by simpa using h.le) (by omega) rfl))).op
  map_id i := by exact (subsingleton_hom_initialSegment _ _).elim _ _
  map_comp _ _ := by exact (subsingleton_hom_initialSegment _ _).elim _ _

@[simp]
lemma initialSegment_obj (i : ULift.{u} (Fin (n + 1))) :
    (initialSegment n).obj i =
      op (.mk (objEquiv.{u}.symm (SimplexCategory.subinterval 0 i.down (by omega)))) :=
  (rfl)

/-- The functor of initial segments sends `i ≤ j` to the inclusion of the segment `0, …, i` in the
segment `0, …, j`. -/
@[simp]
lemma initialSegment_map_unop_hom_unop {i j : ULift.{u} (Fin (n + 1))} (h : i ⟶ j) :
    ((initialSegment n).map h).unop.hom.unop =
      SimplexCategory.subinterval 0 i.down (by simpa using h.le) :=
  (rfl)

/-- The last vertex of the initial segment `0, …, i` is `i`. -/
@[simp]
lemma initialSegment_comp_lastObject : initialSegment.{u} n ⋙ lastObject n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ ULift.ext (Fin.ext rfl)) fun _ _ _ ↦ Subsingleton.elim _ _

variable {n} in
/-- The map from a simplex `x` of `Δ[n]` to the initial segment that ends at the last vertex of `x`:
`x` factors through this segment. -/
private def toInitialSegment (x : (Δ[n] : SSet.{u}).Elementsᵒᵖ) :
    x ⟶ (initialSegment n).obj ((lastObject n).obj x) :=
  (Functor.Elements.homMk
    ((objEquiv x.unop.val).restrictFront (Fin.last x.unop.obj.unop.len)).op (by
      refine objEquiv.injective (((objEquiv x.unop.val).restrictFront_comp_subinterval
        (Fin.last x.unop.obj.unop.len)).trans ?_)
      exact congr($(TauCeti.SimplexCategory.subinterval_zero_eq_id _) ≫ objEquiv x.unop.val).trans
        (Category.id_comp _))).op

/-- The last object functor from the category of simplices of `Δ[n]` is left adjoint to the functor
of initial segments. -/
def lastObjectAdjunction : lastObject.{u} n ⊣ initialSegment n :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := toInitialSegment
          naturality _ _ _ := (subsingleton_hom_initialSegment _ _).elim _ _ }
      counit := eqToHom (initialSegment_comp_lastObject n)
      left_triangle := by ext; exact Subsingleton.elim _ _
      right_triangle := NatTrans.ext (funext fun _ ↦
        (subsingleton_hom_initialSegment _ _).elim _ _) }

variable {n} in
/-- The unit of the adjunction, from a simplex to the initial segment that ends at its last vertex,
preserves the last vertex. -/
lemma preservesTop_lastObjectAdjunction_unit_app (x : (Δ[n] : SSet.{u}).Elementsᵒᵖ) :
    TauCeti.SimplexCategory.preservesTop
      ((lastObjectAdjunction n).unit.app x).unop.hom.unop :=
  (TauCeti.SimplexCategory.preservesTop_iff _).2 (Fin.ext
    ((objEquiv x.unop.val).val_restrictFront_toOrderHom_apply (Fin.last x.unop.obj.unop.len)
      (Fin.last _)))

/-- The map from `Δ[n]` to the nerve of its category of simplices given by the string of the initial
segments `⦋0⦌ ⟶ ⋯ ⟶ ⦋n⦌` of `Δ[n]`. It is a section of the last vertex map. -/
def toSimplicesNerve : (Δ[n] : SSet.{u}) ⟶ simplicesNerve.obj Δ[n] :=
  yonedaEquiv.symm (ULift.orderIso.symm.monotone.functor ⋙ initialSegment.{u} n :
    ComposableArrows (Δ[n] : SSet.{u}).Elementsᵒᵖ n)

variable {n} in
/-- The section of the last vertex map sends a simplex of `Δ[n]`, seen as a monotone string of
vertices, to the string of the initial segments that end at these vertices. -/
lemma toSimplicesNerve_app {d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    (toSimplicesNerve n).app (op ⦋d⦌) x = (isoNerve n).hom.app (op ⦋d⦌) x ⋙ initialSegment n :=
  (rfl)

/-- The last vertex map is a retraction of `SSet.stdSimplex.toSimplicesNerve`. -/
@[reassoc (attr := simp)]
theorem toSimplicesNerve_comp_lastVertexMap_app :
    toSimplicesNerve.{u} n ≫ lastVertexMap.app Δ[n] = 𝟙 _ := by
  rw [← cancel_mono (isoNerve.{u} n).hom, Category.assoc, lastVertexMap_app_comp_isoNerve_hom]
  refine NatTrans.ext (funext fun ⟨d⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  induction d using SimplexCategory.rec with | _ d
  have h := congrArg (fun F ↦ ((isoNerve.{u} n).hom.app (op ⦋d⦌) x : ComposableArrows _ d) ⋙ F)
    (initialSegment_comp_lastObject.{u} n)
  exact (congrArg ((nerveMapHetero.{u, u} (lastObject n)).app (op ⦋d⦌))
    (toSimplicesNerve_app x)).trans ((nerveMapHetero_app _ _).trans h)

/-- The last vertex map of `Δ[n]` followed by `SSet.stdSimplex.toSimplicesNerve` is the map of
nerves of the endofunctor of the category of simplices that sends a simplex to the initial segment
that ends at its last vertex. -/
@[reassoc]
theorem lastVertexMap_app_comp_toSimplicesNerve :
    lastVertexMap.app Δ[n] ≫ toSimplicesNerve.{u} n =
      nerveMap (lastObject n ⋙ initialSegment n) := by
  refine NatTrans.ext (funext fun ⟨d⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  induction d using SimplexCategory.rec with | _ d
  have h : (isoNerve.{u} n).hom.app (op ⦋d⦌) ((lastVertexMap.app Δ[n]).app _ s) =
      (nerveMapHetero.{u, u} (lastObject n)).app (op ⦋d⦌) s :=
    congr(($(lastVertexMap_app_comp_isoNerve_hom.{u} n)).app (op ⦋d⦌) s)
  exact (toSimplicesNerve_app _).trans
    (congrArg (fun F : ComposableArrows _ d ↦ F ⋙ initialSegment.{u} n)
      (h.trans (nerveMapHetero_app _ _)))

end stdSimplex

end SSet
