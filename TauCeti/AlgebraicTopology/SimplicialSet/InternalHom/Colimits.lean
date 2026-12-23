/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Function complexes out of colimits

For a simplicial set `E` the function complexes `Fun(K, E)` turn colimits in `K` into limits: this
is Mathlib's instance for the functor `K ↦ [K, A]` of a braided monoidal closed category. This file
records what the statement says about the simplices of `Fun(K, E)`, for the shapes along which
functors are glued in the theory of quasicategories.

## Main results

* `SSet.isPullback_pre_app`: a pushout of simplicial sets gives a pullback of function complexes.
* `SSet.existsUnique_pre_app_app_eq`: compatible simplices of the function complexes out of a
  diagram are the restrictions of a unique simplex of the function complex out of the colimit.
* `SSet.existsUnique_pre_app_app_eq_of_cofan`: the case of a coproduct.
* `SSet.existsUnique_pre_app_app_eq_of_nat`: the case of the colimit of a sequence.
-/

public section

universe w u

open CategoryTheory Limits MonoidalClosed Opposite Simplicial

namespace SSet

/-- **Function complexes out of a pushout.** A pushout square of simplicial sets induces a pullback
square of function complexes with values in `E`. -/
lemma isPullback_pre_app {X₀ X₁ X₂ X : SSet.{u}} {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X}
    {b : X₂ ⟶ X} (sq : IsPushout t l r b) (E : SSet.{u}) :
    IsPullback ((pre r).app E) ((pre b).app E) ((pre t).app E) ((pre l).app E) :=
  (sq.op.map (internalHom.flip.obj E)).flip

/-- **Function complexes out of a colimit.** Let `c` be a colimit cocone of a diagram `F` of
simplicial sets. A compatible family `π` of simplices of the function complexes `Fun(F j, E)` is
the family of restrictions of a unique simplex of `Fun(c.pt, E)`. -/
lemma existsUnique_pre_app_app_eq {J : Type*} [Category* J] {F : J ⥤ SSet.{u}}
    {c : Cocone F} (hc : IsColimit c) (E : SSet.{u}) {m : SimplexCategoryᵒᵖ}
    (π : (Functor.const Jᵒᵖ).obj PUnit ⟶
      F.op ⋙ internalHom.flip.obj E ⋙ (evaluation _ _).obj m) :
    ∃! x : ((ihom c.pt).obj E).obj m,
      ∀ j, ((pre (c.ι.app j)).app E).app _ x = π.app (op j) PUnit.unit := by
  have hc' : IsLimit ((internalHom.flip.obj E ⋙ (evaluation _ _).obj m).mapCone c.op) :=
    isLimitOfPreserves _ hc.op
  refine ⟨hc'.lift ⟨_, π⟩ PUnit.unit, fun j ↦ congr($(hc'.fac ⟨_, π⟩ (op j)) PUnit.unit),
    fun y hy ↦ ?_⟩
  have : (↾fun _ ↦ y) = hc'.lift ⟨_, π⟩ := hc'.hom_ext fun ⟨j⟩ ↦ by
    rw [hc'.fac]
    ext _
    exact hy j
  exact congr($this PUnit.unit)

/-- **Function complexes out of a coproduct.** A family of simplices of the function complexes
`Fun(X j, E)` is the family of restrictions of a unique simplex of the function complex out of the
coproduct. -/
lemma existsUnique_pre_app_app_eq_of_cofan {ι : Type w} {X : ι → SSet.{u}} {c : Cofan X}
    (hc : IsColimit c) (E : SSet.{u}) {m : SimplexCategoryᵒᵖ}
    (s : ∀ j, ((ihom (X j)).obj E).obj m) :
    ∃! x : ((ihom c.pt).obj E).obj m, ∀ j, ((pre (c.inj j)).app E).app _ x = s j := by
  obtain ⟨x, hx, hx'⟩ := existsUnique_pre_app_app_eq hc E (m := m)
    { app := fun j ↦ ↾fun _ ↦ s j.unop.as
      naturality := by
        rintro ⟨⟨i⟩⟩ ⟨⟨_⟩⟩ ⟨⟨⟨⟨⟩⟩⟩⟩
        exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
          (congrArg _ (CategoryTheory.Functor.map_id _ _).symm) }
  exact ⟨x, fun j ↦ hx ⟨j⟩, fun y hy ↦ hx' y fun j ↦ hy j.as⟩

/-- **Function complexes out of the colimit of a sequence.** Let `c` be a colimit cocone of a
sequence `F 0 ⟶ F 1 ⟶ ⋯`. Simplices `s n` of the function complexes `Fun(F n, E)`, each the
restriction of the next one, are the restrictions of a unique simplex of `Fun(c.pt, E)`. -/
lemma existsUnique_pre_app_app_eq_of_nat {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (E : SSet.{u}) {m : SimplexCategoryᵒᵖ} (s : ∀ n, ((ihom (F.obj n)).obj E).obj m)
    (hs : ∀ n, ((pre (F.map (homOfLE (n.le_add_right 1)))).app E).app _ (s (n + 1)) = s n) :
    ∃! x : ((ihom c.pt).obj E).obj m, ∀ n, ((pre (c.ι.app n)).app E).app _ x = s n :=
  existsUnique_pre_app_app_eq hc E (NatTrans.ofOpSequence (fun n ↦ ↾fun _ ↦ s n) fun n ↦ by
    ext _
    exact (hs n).symm)

end SSet
