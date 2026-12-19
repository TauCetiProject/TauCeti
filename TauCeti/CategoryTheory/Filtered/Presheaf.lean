/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Common stages in cofiltered diagrams of presheaf sections

For a finite family of cofiltered diagrams, sections that lift individually can be lifted
at the same stage. Likewise, eventual equality in each diagram holds at a common stage.
-/

public section

open CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.Functor

/-- Presheaf restriction commutes with the components of a natural transformation. -/
theorem map_natTrans_naturality {C D : Type*} [Category* C] [Category* D]
    (P : Dᵒᵖ ⥤ Type u) {F G : C ⥤ D} (η : F ⟶ G) {U V : C} (g : U ⟶ V)
    (x : P.obj (op (G.obj V))) :
    P.map (F.map g).op (P.map (η.app V).op x) = P.map (η.app U).op (P.map (G.map g).op x) := by
  rw [← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun k ↦ P.map k.op x) (η.naturality g)

variable {I : Type*} [Category* I] [IsFiltered I] {A : Type*} [Finite A]

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Type u)
  (D : A → Iᵒᵖ ⥤ C) (c : ∀ t, Cone (D t)) (i : I)

/-- Lifts of sections along finitely many cofiltered cones can be taken at one stage. -/
theorem exists_common_lifts (x : ∀ t, P.obj (op (c t).pt))
    (h : ∀ t, ∃ (j : I) (_ : i ⟶ j) (y : P.obj (op ((D t).obj (op j)))),
      P.map ((c t).π.app (op j)).op y = x t) :
    ∃ (k : I) (_ : i ⟶ k) (y : ∀ t, P.obj (op ((D t).obj (op k)))),
      ∀ t, P.map ((c t).π.app (op k)).op (y t) = x t := by
  choose j a y hy using h
  obtain ⟨k, b, d, _⟩ := IsFiltered.wideSpan a
  refine ⟨k, b, fun t ↦ P.map ((D t).map (d t).op).op (y t), fun t ↦ ?_⟩
  rw [← P.map_comp_apply, ← op_comp, (c t).w]
  exact hy t

/-- Eventual equality of finitely many pairs of sections holds at one common stage. -/
theorem exists_common_equalities (x y : ∀ t, P.obj (op ((D t).obj (op i))))
    (h : ∀ t, ∃ (j : I) (a : i ⟶ j),
      P.map ((D t).map a.op).op (x t) = P.map ((D t).map a.op).op (y t)) :
    ∃ (k : I) (b : i ⟶ k), ∀ t,
      P.map ((D t).map b.op).op (x t) = P.map ((D t).map b.op).op (y t) := by
  choose j a ha using h
  obtain ⟨k, b, d, hd⟩ := IsFiltered.wideSpan a
  refine ⟨k, b, fun t ↦ ?_⟩
  simpa only [← P.map_comp_apply, ← op_comp, ← (D t).map_comp, ← op_comp, hd] using
    congrArg (P.map ((D t).map (d t).op).op) (ha t)

end CategoryTheory.Functor
