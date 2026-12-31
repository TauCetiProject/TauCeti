/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Types.Limits
import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Function complexes out of colimits

For a simplicial set `E` the function complexes `Fun(K, E)` turn colimits in `K` into limits: this
is Mathlib's instance for the functor `K ↦ [K, A]` of a braided monoidal closed category. This file
records what the statement says about the simplices of `Fun(K, E)`, for the shapes along which
functors are glued in the theory of quasicategories.

## Main results

* `SSet.existsUnique_pre_app_app_eq`: compatible simplices of the function complexes out of a
  diagram are the restrictions of a unique simplex of the function complex out of the colimit.
* `SSet.existsUnique_pre_app_app_eq_of_cofan`: the case of a coproduct.
* `SSet.existsUnique_pre_app_app_eq_of_nat`: the case of the colimit of a sequence.
* `SSet.Edge.exists_map_pre_app_eq_of_cofan`: families of edges of the function complexes out of the
  summands of a coproduct are the restrictions of an edge.
* `SSet.Edge.nonempty_compStruct_of_cofan`: composites in the function complex out of a coproduct
  are detected on the summands.

The case of a pushout, as a pullback square of function complexes, holds in any braided monoidal
closed category: see `CategoryTheory.IsPushout.isPullback_pre_app`.
-/

public section

universe w u

open CategoryTheory Limits MonoidalClosed Opposite Simplicial

namespace SSet

/-- **Function complexes out of a colimit.** Let `c` be a colimit cocone of a diagram `F` of
simplicial sets. A compatible family `s` of simplices of the function complexes `Fun(F j, E)` is
the family of restrictions of a unique simplex of `Fun(c.pt, E)`. -/
lemma existsUnique_pre_app_app_eq {J : Type*} [Category* J] {F : J ⥤ SSet.{u}}
    {c : Cocone F} (hc : IsColimit c) (E : SSet.{u}) {m : SimplexCategoryᵒᵖ}
    (s : ∀ j, ((ihom (F.obj j)).obj E).obj m)
    (hs : ∀ ⦃i j : J⦄ (f : i ⟶ j), ((pre (F.map f)).app E).app _ (s j) = s i) :
    ∃! x : ((ihom c.pt).obj E).obj m, ∀ j, ((pre (c.ι.app j)).app E).app _ x = s j := by
  have hc' : IsLimit ((internalHom.flip.obj E ⋙ (evaluation _ _).obj m).mapCone c.op) :=
    isLimitOfPreserves _ hc.op
  obtain ⟨x, hx, hx'⟩ := (Types.isLimit_iff _).1 ⟨hc'⟩ (fun j ↦ s j.unop) fun f ↦ hs f.unop
  exact ⟨x, fun j ↦ hx (op j), fun y hy ↦ hx' y fun j ↦ hy j.unop⟩

/-- **Function complexes out of a coproduct.** A family of simplices of the function complexes
`Fun(X j, E)` is the family of restrictions of a unique simplex of the function complex out of the
coproduct. -/
lemma existsUnique_pre_app_app_eq_of_cofan {ι : Type w} {X : ι → SSet.{u}} {c : Cofan X}
    (hc : IsColimit c) (E : SSet.{u}) {m : SimplexCategoryᵒᵖ}
    (s : ∀ j, ((ihom (X j)).obj E).obj m) :
    ∃! x : ((ihom c.pt).obj E).obj m, ∀ j, ((pre (c.inj j)).app E).app _ x = s j := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_pre_app_app_eq hc E (fun j ↦ s j.as) fun i j f ↦ by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id, pre_id, NatTrans.id_app, NatTrans.id_app,
      ConcreteCategory.id_apply]
  exact ⟨x, fun j ↦ hx ⟨j⟩, fun y hy ↦ hx' y fun j ↦ hy j.as⟩

/-- **Function complexes out of the colimit of a sequence.** Let `c` be a colimit cocone of a
sequence `F 0 ⟶ F 1 ⟶ ⋯`. Simplices `s n` of the function complexes `Fun(F n, E)`, each the
restriction of the next one, are the restrictions of a unique simplex of `Fun(c.pt, E)`. -/
lemma existsUnique_pre_app_app_eq_of_nat {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (E : SSet.{u}) {m : SimplexCategoryᵒᵖ} (s : ∀ n, ((ihom (F.obj n)).obj E).obj m)
    (hs : ∀ n, ((pre (F.map (homOfLE (n.le_add_right 1)))).app E).app _ (s (n + 1)) = s n) :
    ∃! x : ((ihom c.pt).obj E).obj m, ∀ n, ((pre (c.ι.app n)).app E).app _ x = s n := by
  have key {i j : ℕ} (h : i ≤ j) : ((pre (F.map (homOfLE h))).app E).app _ (s j) = s i := by
    induction j, h using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim (homOfLE _) (𝟙 i), CategoryTheory.Functor.map_id, pre_id,
        NatTrans.id_app, NatTrans.id_app, ConcreteCategory.id_apply]
    | succ j hij ih =>
      rw [← homOfLE_comp hij (j.le_add_right 1), Functor.map_comp, pre_map, NatTrans.comp_app,
        NatTrans.comp_app_apply, hs, ih]
  exact existsUnique_pre_app_app_eq hc E s fun _ _ f ↦ key (leOfHom f)

/-- **Edges of the function complex out of a coproduct.** A family of edges between the
restrictions of two vertices to the summands is the family of restrictions of an edge. -/
lemma Edge.exists_map_pre_app_eq_of_cofan {ι : Type w} {X : ι → SSet.{u}} {c : Cofan X}
    (hc : IsColimit c) {E : SSet.{u}} {x y : ((ihom c.pt).obj E) _⦋0⦌}
    (e : ∀ j, Edge (((pre (c.inj j)).app E).app _ x) (((pre (c.inj j)).app E).app _ y)) :
    ∃ e' : Edge x y, ∀ j, e'.map ((pre (c.inj j)).app E) = e j :=
  exists_map_eq_of_forall_app_eq
    (fun _ _ h ↦ (existsUnique_pre_app_app_eq_of_cofan hc E _).unique h fun _ ↦ rfl) e
    (existsUnique_pre_app_app_eq_of_cofan hc E fun j ↦ (e j).edge).exists

/-- **Composition triangles of the function complex out of a coproduct.** An edge `g` is a composite
of `e` and `f` if this holds after restriction to every summand. -/
lemma Edge.nonempty_compStruct_of_cofan {ι : Type w} {X : ι → SSet.{u}} {c : Cofan X}
    (hc : IsColimit c) {E : SSet.{u}} {x y z : ((ihom c.pt).obj E) _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z}
    (h : ∀ j, Nonempty (CompStruct (e.map ((pre (c.inj j)).app E)) (f.map ((pre (c.inj j)).app E))
      (g.map ((pre (c.inj j)).app E)))) : Nonempty (CompStruct e f g) := by
  have t j := (h j).some
  obtain ⟨s, hs⟩ := (existsUnique_pre_app_app_eq_of_cofan hc E fun j ↦ (t j).simplex).exists
  have hext {a b : ((ihom c.pt).obj E) _⦋1⦌} (hab : ∀ j, ((pre (c.inj j)).app E).app _ a =
      ((pre (c.inj j)).app E).app _ b) : a = b :=
    (existsUnique_pre_app_app_eq_of_cofan hc E _).unique hab fun _ ↦ rfl
  exact ⟨.mk s (hext fun j ↦ by rw [δ_naturality_apply, hs, (t j).d₂, map_edge])
    (hext fun j ↦ by rw [δ_naturality_apply, hs, (t j).d₀, map_edge])
    (hext fun j ↦ by rw [δ_naturality_apply, hs, (t j).d₁, map_edge])⟩

end SSet
