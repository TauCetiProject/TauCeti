/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.Order.CompleteLattice.MulticoequalizerDiagram
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import TauCeti.CategoryTheory.Thin

/-!
# Finite gluing for presheaves of types on a distributive lattice

Let `G` be a presheaf of types on a distributive lattice with a bottom element. Suppose that `G ⊥`
is terminal and that `G` takes the square of `b ⊓ c ≤ b, c ≤ b ⊔ c` to a pullback square. Then
sections glue uniquely along every finite supremum, by induction on the number of members. On a
Boolean algebra, the pullback condition follows if `G` takes disjoint joins to products.

## Main results

* `CategoryTheory.Functor.isPullback_of_bijective_map_sup`: the pullback condition on a Boolean
  algebra.
* `CategoryTheory.Functor.eq_of_forall_map_eq_of_finset`: uniqueness of gluing.
* `CategoryTheory.Functor.exists_forall_map_eq_of_finset`: existence of gluing.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.Functor

section BooleanAlgebra

variable {α : Type u} [GeneralizedBooleanAlgebra α] (G : αᵒᵖ ⥤ Type v)
  (h2 : ∀ U V : α, Disjoint U V → Function.Bijective fun s : G.obj (op (U ⊔ V)) =>
    (G.map (homOfLE le_sup_left).op s, G.map (homOfLE le_sup_right).op s))

include h2

/-- The condition on disjoint joins, for an element that is equal to a disjoint join. -/
private theorem bijective_of_sup_eq {U V W : α} (hd : Disjoint U V) (hU : U ≤ W)
    (hV : V ≤ W) (hW : U ⊔ V = W) : Function.Bijective fun s : G.obj (op W) =>
      (G.map (homOfLE hU).op s, G.map (homOfLE hV).op s) := by
  subst hW
  exact h2 U V hd

/-- Two sections over `U ⊔ V` that agree on `U` and on `V` are equal. -/
private theorem eq_of_map_sup {U V : α} {s s' : G.obj (op (U ⊔ V))}
    (hU : G.map (homOfLE le_sup_left).op s = G.map (homOfLE le_sup_left).op s')
    (hV : G.map (homOfLE le_sup_right).op s = G.map (homOfLE le_sup_right).op s') : s = s' := by
  have hle : V \ U ≤ V := sdiff_le
  refine (bijective_of_sup_eq G h2 disjoint_sdiff_self_right le_sup_left (hle.trans le_sup_right)
    (sup_sdiff_self_right _ _)).1 (Prod.ext hU ?_)
  exact (G.map_map_apply _ (homOfLE hle).op _ s).symm.trans
    ((congrArg (G.map (homOfLE hle).op) hV).trans (G.map_map_apply _ _ _ s'))

/-- Sections over `U` and `V` that agree on `U ⊓ V` glue to a section over `U ⊔ V`. -/
private theorem exists_map_sup {U V : α} (a : G.obj (op U)) (b : G.obj (op V))
    (hab : G.map (homOfLE inf_le_left).op a = G.map (homOfLE inf_le_right).op b) :
    ∃ s : G.obj (op (U ⊔ V)),
      G.map (homOfLE le_sup_left).op s = a ∧ G.map (homOfLE le_sup_right).op s = b := by
  have hle : V \ U ≤ V := sdiff_le
  obtain ⟨s, hs⟩ := (bijective_of_sup_eq G h2 disjoint_sdiff_self_right le_sup_left
    (hle.trans le_sup_right) (sup_sdiff_self_right _ _)).2 (a, G.map (homOfLE hle).op b)
  obtain ⟨hsa, hsb⟩ := Prod.ext_iff.1 hs
  refine ⟨s, hsa, (bijective_of_sup_eq G h2 (disjoint_sdiff_self_right.mono_left
    (inf_le_left : U ⊓ V ≤ U)) inf_le_right hle (by rw [inf_comm]; exact sup_inf_sdiff V U)).1
    (Prod.ext ?_ ?_)⟩
  · refine (G.map_map_apply _ _ (homOfLE ((inf_le_left : U ⊓ V ≤ U).trans le_sup_left)).op
      s).trans ?_
    exact (G.map_map_apply _ _ _ s).symm.trans
      ((congrArg (G.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) hsa).trans hab)
  · exact (G.map_map_apply _ _ (homOfLE (hle.trans le_sup_right)).op s).trans hsb

/-- A presheaf of types which takes disjoint joins to products takes every bicartesian square to a
pullback square. -/
theorem isPullback_of_bijective_map_sup {a b c d : α} (h : Lattice.BicartSq a b c d) :
    IsPullback (G.map (homOfLE h.le₂₄).op) (G.map (homOfLE h.le₃₄).op) (G.map (homOfLE h.le₁₂).op)
      (G.map (homOfLE h.le₁₃).op) := by
  obtain ⟨rfl, rfl⟩ : d = b ⊔ c ∧ a = b ⊓ c := ⟨h.sup_eq.symm, h.inf_eq.symm⟩
  refine (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, fun s s' hs => eq_of_map_sup G h2 hs.1 hs.2,
    fun s t hst => exists_map_sup G h2 s t hst⟩
  simp only [← G.map_comp, ← op_comp, homOfLE_comp]

end BooleanAlgebra

variable {α : Type u} [DistribLattice α] (G : αᵒᵖ ⥤ Type v)

variable [OrderBot α]
  (hG₀ : Nonempty (Limits.IsTerminal (G.obj (op ⊥))))
  (hG : ∀ {a b c d : α} (h : Lattice.BicartSq a b c d),
    IsPullback (G.map (homOfLE h.le₂₄).op) (G.map (homOfLE h.le₃₄).op) (G.map (homOfLE h.le₁₂).op)
      (G.map (homOfLE h.le₁₃).op))
  {ι : Type*} (K : ι → α)

include hG₀ hG

/-- Uniqueness of gluing: two elements of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`,
agree if they agree on every element below `L` lying in a single member. -/
theorem eq_of_forall_map_eq_of_finset (s : Finset ι) {L : α} (hL : L ≤ s.sup K)
    {x y : G.obj (op L)}
    (h : ∀ i ∈ s, ∀ (M : α) (hM : M ≤ L), M ≤ K i →
      G.map (homOfLE hM).op x = G.map (homOfLE hM).op y) : x = y := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    have := Limits.Types.isTerminalEquivUnique _ hG₀.some
    exact Subsingleton.elim x y
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    refine Types.ext_of_isPullback (hG ⟨hL', rfl⟩)
      (h a (Finset.mem_insert_self a s) _ inf_le_left inf_le_right) ?_
    refine ih inf_le_right fun i hi M hM hMi ↦ ?_
    simp only [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, homOfLE_comp]
    exact h i (Finset.mem_insert_of_mem hi) _ _ hMi

/-- Existence of gluing: a family of elements of `G(K i)` agreeing on every element lying below two
members glues to an element of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`. -/
theorem exists_forall_map_eq_of_finset (x : ∀ i, G.obj (op (K i)))
    (hx : ∀ i j (M : α) (hi : M ≤ K i) (hj : M ≤ K j),
      G.map (homOfLE hi).op (x i) = G.map (homOfLE hj).op (x j)) (s : Finset ι) {L : α}
    (hL : L ≤ s.sup K) : ∃ y : G.obj (op L),
      ∀ i ∈ s, ∀ (M : α) (hM : M ≤ L) (hMi : M ≤ K i),
        G.map (homOfLE hM).op y = G.map (homOfLE hMi).op (x i) := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    exact ⟨(Limits.Types.isTerminalEquivUnique _ hG₀.some).default,
      fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    obtain ⟨y₂, hy₂⟩ := ih (L := L ⊓ s.sup K) inf_le_right
    obtain ⟨y, hy₁, hy₂'⟩ := Types.exists_of_isPullback
      (hG (a := L ⊓ K a ⊓ (L ⊓ s.sup K)) ⟨hL', rfl⟩)
      (G.map (homOfLE (inf_le_right : L ⊓ K a ≤ K a)).op (x a)) y₂ <| by
        -- both sides agree on every element below a member `K i` with `i ∈ s`
        refine eq_of_forall_map_eq_of_finset G hG₀ hG K s (inf_le_right.trans inf_le_right)
          fun i hi M hM hMi ↦ ?_
        simp only [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, homOfLE_comp]
        exact (hx a i M _ hMi).trans (hy₂ i hi M _ hMi).symm
    refine ⟨y, fun i hi M hM hMi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hM' : M ≤ L ⊓ K i := le_inf hM hMi
      exact (G.map_map_apply (homOfLE (inf_le_left : L ⊓ K i ≤ L)).op (homOfLE hM').op _
        y).symm.trans ((congrArg (G.map (homOfLE hM').op) hy₁).trans (G.map_map_apply _ _ _ (x i)))
    · have hM' : M ≤ L ⊓ s.sup K := le_inf hM (hMi.trans (Finset.le_sup hi))
      exact (G.map_map_apply (homOfLE (inf_le_left : L ⊓ s.sup K ≤ L)).op (homOfLE hM').op _
        y).symm.trans ((congrArg (G.map (homOfLE hM').op) hy₂').trans (hy₂ i hi M hM' hMi))

end CategoryTheory.Functor
