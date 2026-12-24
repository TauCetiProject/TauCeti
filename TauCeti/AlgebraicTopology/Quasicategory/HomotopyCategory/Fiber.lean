/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage
import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# Edges and fibres in homotopy categories over a strict Segal base

Let `q : Y ⟶ T` be a map from a quasicategory to a strict Segal simplicial set, such as the nerve
of a category or a simplicial set of functors into a nerve. The base then has no nontrivial
homotopies of edges, so that edges of `Y` lying over edges of `T`, and the fibres of `q`, are
visible in the functor `h Y ⥤ h T` of homotopy categories.

## Main results

* `SSet.HomotopyCategory.isHomLift_homMk_iff`: the class of an edge `e` lies over the class of an
  edge `g` exactly when `e` lies over `g`.
* `SSet.HomotopyCategory.existsUnique_map_eq_of_isPullback`: the morphisms of the homotopy category
  of a fibre of `q` are the morphisms of `h Y` over the corresponding identity.

Over a general base both statements fail, since the homotopy category of `Y` forgets the homotopies
of `T` over which its homotopies lie.

-/

public section

universe u

open CategoryTheory Functor Limits Simplicial

namespace SSet

variable {Y T : SSet.{u}} [T.IsStrictSegal]

namespace HomotopyCategory

omit [T.IsStrictSegal] in
/-- The class of an edge `e` lies over the class of an edge `g` when `e` lies over `g`. -/
lemma isHomLift_homMk {q : Y ⟶ T} {v w : T _⦋0⦌} {g : Edge v w} {x y : Y _⦋0⦌} {e : Edge x y}
    (h : (e.map q).edge = g.edge) : (mapHomotopyCategory q).IsHomLift (homMk g) (homMk e) := by
  cases Edge.sigma_ext h
  -- The functor `h q` sends the class of `e` to the class of its image, by definition.
  exact IsHomLift.map (homMk e)

/-- Over a strict Segal simplicial set, the class of an edge `e` lies over the class of an edge `g`
exactly when `e` lies over `g`. -/
lemma isHomLift_homMk_iff {q : Y ⟶ T} {v w : T _⦋0⦌} (g : Edge v w) {x y : Y _⦋0⦌} (e : Edge x y) :
    (mapHomotopyCategory q).IsHomLift (homMk g) (homMk e) ↔ (e.map q).edge = g.edge := by
  refine ⟨fun h ↦ ?_, isHomLift_homMk⟩
  rw [isHomLift_iff_arrow_mk_eq, mapHomotopyCategory_map_homMk] at h
  exact arrowMk_homMk_eq_arrowMk_homMk_iff.1 h

/-- Over a strict Segal simplicial set, the class of an edge `e` lies over the identity of the class
of a vertex `v` exactly when `e` lies over the degenerate edge at `v`. -/
lemma isHomLift_id_homMk_iff {q : Y ⟶ T} {v : T _⦋0⦌} {x y : Y _⦋0⦌} (e : Edge x y) :
    (mapHomotopyCategory q).IsHomLift (𝟙 (mk v)) (homMk e) ↔
      (e.map q).edge = (Edge.id v).edge := by
  rw [← homMk_id, isHomLift_homMk_iff]

section fiber

variable {F P : SSet.{u}} {j : F ⟶ Y} {r : F ⟶ P} {q : Y ⟶ T} {t : P ⟶ T}

omit [T.IsStrictSegal] in
/-- Simplices of the fibre lie over a constant simplex of the base. -/
private lemma map_comp_eq_const (w : j ≫ q = r ≫ t) (hP : IsTerminal P) (a : F _⦋0⦌) {Z : SSet.{u}}
    (g : Z ⟶ P) : g ≫ t = const (q.app _ (j.app _ a)) := by
  obtain rfl : g = const a ≫ r := hP.hom_ext _ _
  rw [Category.assoc, ← w, const_comp, NatTrans.comp_app_apply]

omit [T.IsStrictSegal] in
/-- The morphisms of the homotopy category of a fibre of `q` lie over identities. -/
lemma isHomLift_id_map (w : j ≫ q = r ≫ t) (hP : IsTerminal P) {a b : F _⦋0⦌} (θ : mk a ⟶ mk b) :
    (mapHomotopyCategory q).IsHomLift (𝟙 (mk (q.app _ (j.app _ a))))
      ((mapHomotopyCategory j).map θ) := by
  -- The base vertex is that of `a`, also for the intermediate vertices of a composite.
  have key {a' b' : F.HomotopyCategory} (θ : a' ⟶ b') : (mapHomotopyCategory q).IsHomLift
      (𝟙 (mk (q.app _ (j.app _ a)))) ((mapHomotopyCategory j).map θ) := by
    induction θ using HomotopyCategory.hom_rec with
    | homMk e =>
      rw [← homMk_id]
      refine isHomLift_homMk (e := e.map j) ?_
      have := map_comp_eq_const w hP a (yonedaEquiv.symm e.edge ≫ r)
      rw [Category.assoc, ← w] at this
      rw [← yonedaEquiv_const_one, ← this, yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [Edge.map_edge, Edge.map_edge, NatTrans.comp_app_apply]
    | comp φ ψ hφ hψ =>
      rw [Functor.map_comp]
      infer_instance
  exact key θ

/-- **Homotopy categories of fibres over a strict Segal base.** Let `q : Y ⟶ T` be a map from a
quasicategory to a strict Segal simplicial set and let `j : F ⟶ Y` be the inclusion of a fibre of
`q`, given as a pullback of `q` along a vertex of `T`. For vertices `a` and `b` of `F`, every
morphism `j a ⟶ j b` of the homotopy category of `Y` lying over an identity is the image of a unique
morphism `a ⟶ b` of the homotopy category of `F`. -/
theorem existsUnique_map_eq_of_isPullback [Quasicategory Y] (sq : IsPullback j r q t)
    (hP : IsTerminal P) {a b : F _⦋0⦌} (θ : mk (j.app _ a) ⟶ mk (j.app _ b))
    (hθ : (mapHomotopyCategory q).IsHomLift (𝟙 (mk (q.app _ (j.app _ a)))) θ) :
    ∃! θ' : mk a ⟶ mk b, (mapHomotopyCategory j).map θ' = θ := by
  have : Quasicategory F := (quasicategory_iff_of_isTerminal r hP).2
    ⟨MorphismProperty.of_isPullback sq (mem_innerFibrations q)⟩
  -- Simplices of `Y` over a constant simplex lift to `F`.
  have hlift {n : ℕ} (s : Y _⦋n⦌) (hs : yonedaEquiv.symm s ≫ q = const (q.app _ (j.app _ a))) :
      ∃ s' : F _⦋n⦌, j.app _ s' = s := by
    refine ⟨yonedaEquiv (sq.lift (yonedaEquiv.symm s) (hP.from _)
      (hs.trans (map_comp_eq_const sq.w hP a _).symm)), ?_⟩
    rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have : Mono j := sq.mono_fst_of_mono (hP.mono_from t)
  have hj {n : ℕ} : Function.Injective (j.app (Opposite.op ⦋n⦌)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  obtain ⟨e, rfl⟩ := homMk_surjective θ
  have he := (isHomLift_id_homMk_iff e).1 hθ
  obtain ⟨e', he'⟩ := hlift e.edge (yonedaEquiv.injective (by
    rw [yonedaEquiv_const_one, ← he, yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]))
  let ε : Edge a b := .mk e' (hj (by rw [δ_naturality_apply, he', e.src_eq]))
    (hj (by rw [δ_naturality_apply, he', e.tgt_eq]))
  have hε : (mapHomotopyCategory j).map (homMk ε) = homMk e :=
    (mapHomotopyCategory_map_homMk _ _).trans (congrArg homMk (Edge.ext (e := ε.map j) he'))
  refine ⟨homMk ε, hε, fun ψ hψ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := homMk_surjective ψ
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct (.id _) (ψ.map j) (ε.map j)) :=
    -- The objects `(h j).obj (mk a)` and `mk (j a)` agree only by definition, so the images of
    -- classes of edges are computed by transitivity rather than by rewriting.
    (homMk_eq_homMk_iff _ _).1 ((mapHomotopyCategory_map_homMk _ _).symm.trans
      ((hψ.trans hε.symm).trans (mapHomotopyCategory_map_homMk _ _)))
  -- The homotopy `c` in `Y` lies over a degenerate simplex, since its spine does.
  have hc : yonedaEquiv.symm c.simplex ≫ q = const (q.app _ (j.app _ a)) := by
    have hδ (i : Fin 3) : T.δ i (yonedaEquiv (const (q.app _ (j.app _ a)))) =
        (Edge.id (q.app _ (j.app _ a))).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, comp_const, yonedaEquiv_const_one]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0) ((c.map q).d₀.trans ?_)
      ((c.map q).d₂.trans ?_)
    · exact ((isHomLift_id_homMk_iff (ψ.map j)).1
        (isHomLift_id_map sq.w hP (homMk ψ))).trans (hδ 0).symm
    · exact (congrArg Edge.edge (Edge.map_id _ q)).trans (hδ 2).symm
  obtain ⟨c', hc'⟩ := hlift _ hc
  refine (homMk_eq_homMk_iff _ _).2 ⟨.mk c' (hj ?_) (hj ?_) (hj ?_)⟩ <;>
    rw [δ_naturality_apply, hc']
  · exact c.d₂.trans (by rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply])
  · exact c.d₀
  · exact c.d₁

end fiber

end HomotopyCategory

end SSet
