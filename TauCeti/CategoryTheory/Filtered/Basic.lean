/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Common refinements and eventual properties in filtered and cofiltered categories

A finite family of cospans with fixed endpoints in a filtered category admits a common
refinement by filteredness of the category of such cospans.

In a cofiltered category, a property of morphisms into a fixed object `i` which is stable under
precomposition holds *eventually* once it holds for some morphism into `i`. Two such properties
which each hold eventually hold together eventually
(`CategoryTheory.IsCofiltered.exists_and_of_stable`). More generally, a finite family of such
conditions is realised along a common morphism
(`CategoryTheory.IsCofiltered.exists_forall_of_stable`). This is how statements about a
cofiltered limit, each of which holds at some member of the diagram, are combined at a single
member.

For a finite family of cofiltered diagrams, eventual equality of presheaf sections in each
diagram holds at a common stage (`CategoryTheory.Functor.exists_common_equalities`).
-/

public section

namespace CategoryTheory.IsCofiltered

variable {I : Type*} [Category* I] [IsCofilteredOrEmpty I]

/-- In a cofiltered category, two properties of morphisms to `i` which are stable under
precomposition and each hold for some morphism to `i` hold together for some morphism to `i`. -/
theorem exists_and_of_stable {i : I} {R₁ R₂ : ∀ {k : I}, (k ⟶ i) → Prop}
    (hR₁ : ∀ {k l : I} {g : k ⟶ i} (h : l ⟶ k), R₁ g → R₁ (h ≫ g))
    (hR₂ : ∀ {k l : I} {g : k ⟶ i} (h : l ⟶ k), R₂ g → R₂ (h ≫ g))
    (h₁ : ∃ (k : I) (g : k ⟶ i), R₁ g) (h₂ : ∃ (k : I) (g : k ⟶ i), R₂ g) :
    ∃ (k : I) (g : k ⟶ i), R₁ g ∧ R₂ g := by
  obtain ⟨k₁, g₁, r₁⟩ := h₁
  obtain ⟨k₂, g₂, r₂⟩ := h₂
  obtain ⟨l, a₁, a₂, ha⟩ := cospan g₁ g₂
  exact ⟨l, a₁ ≫ g₁, hR₁ a₁ r₁, ha ▸ hR₂ a₂ r₂⟩

/-- A finite family of precomposition-stable properties of arrows to `i`, each realised along
some arrow, is realised along a single arrow. -/
theorem exists_forall_of_stable {α : Type*} [Finite α] {i : I}
    {R : α → ∀ {k : I}, (k ⟶ i) → Prop}
    (hR : ∀ a, ∀ {k l : I} {g : k ⟶ i} (h : l ⟶ k), R a g → R a (h ≫ g))
    (h : ∀ a, ∃ (k : I) (g : k ⟶ i), R a g) :
    ∃ (k : I) (g : k ⟶ i), ∀ a, R a g := by
  classical
  let := Fintype.ofFinite α
  have aux (s : Finset α) : ∃ (k : I) (g : k ⟶ i), ∀ a ∈ s, R a g := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i, 𝟙 i, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨k, g, ha, hs⟩ := exists_and_of_stable (hR a)
        (fun f hs b hb ↦ hR b f (hs b hb)) (h a) ih
      exact ⟨k, g, by simpa only [Finset.mem_insert, forall_eq_or_imp] using And.intro ha hs⟩
  obtain ⟨k, g, hg⟩ := aux Finset.univ
  exact ⟨k, g, fun a ↦ hg a (Finset.mem_univ a)⟩

end CategoryTheory.IsCofiltered

open Opposite

universe u

namespace CategoryTheory.Functor

variable {I : Type*} [Category* I] [IsFiltered I] {A : Type*} [Finite A]

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Type u)
  (D : A → Iᵒᵖ ⥤ C) (i : I)

/-- Eventual equality of finitely many pairs of sections holds at one common stage. -/
theorem exists_common_equalities (x y : ∀ t, P.obj (op ((D t).obj (op i))))
    (h : ∀ t, ∃ (j : I) (a : i ⟶ j),
      P.map ((D t).map a.op).op (x t) = P.map ((D t).map a.op).op (y t)) :
    ∃ (k : I) (b : i ⟶ k), ∀ t,
      P.map ((D t).map b.op).op (x t) = P.map ((D t).map b.op).op (y t) := by
  obtain ⟨k, b, hb⟩ := IsCofiltered.exists_forall_of_stable (I := Iᵒᵖ) (i := op i)
    (R := fun t {_} g ↦ P.map ((D t).map g).op (x t) = P.map ((D t).map g).op (y t))
    (by
      intro t k l g a hg
      rw [(D t).map_comp, op_comp, P.map_comp_apply, P.map_comp_apply]
      exact congrArg (P.map ((D t).map a).op) hg)
    (fun t ↦ by
      obtain ⟨j, a, ha⟩ := h t
      exact ⟨op j, a.op, ha⟩)
  exact ⟨k.unop, b.unop, hb⟩

end CategoryTheory.Functor

namespace CategoryTheory.IsFiltered

/-- A finite family of cospans with the same two endpoints admits one common refinement. -/
theorem exists_common_refinement {J : Type*} [Category* J] [IsFilteredOrEmpty J]
    {I : Type*} [Finite I] {i j : J} {k : I → J}
    (a : ∀ t, i ⟶ k t) (b : ∀ t, j ⟶ k t) :
    ∃ (l : J) (x : i ⟶ l) (y : j ⟶ l) (c : ∀ t, k t ⟶ l),
      (∀ t, a t ≫ c t = x) ∧ (∀ t, b t ≫ c t = y) := by
  cases nonempty_fintype I
  let T (t : I) : StructuredArrow (i, j) (Functor.diag J) :=
    StructuredArrow.mk (Y := k t) (a t, b t)
  let s := IsFiltered.cocone (Discrete.functor T)
  let c (t : I) := (s.ι.app ⟨t⟩).right
  have h (t : I) : (a t ≫ c t, b t ≫ c t) = (s.pt.hom.1, s.pt.hom.2) :=
    StructuredArrow.w (s.ι.app ⟨t⟩)
  exact ⟨s.pt.right, s.pt.hom.1, s.pt.hom.2, c,
    fun t ↦ congrArg _root_.Prod.fst (h t), fun t ↦ congrArg _root_.Prod.snd (h t)⟩

end CategoryTheory.IsFiltered
