/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Simultaneous nonvanishing of additive maps

A finite family of additive maps into commutative monoids has a point at which
every map is nonzero if no positive multiple of any map vanishes. It suffices
that the maps are nonzero if no positive multiple kills a nonzero target element.

For a family of size `k` with arbitrary additive monoid targets, the insertion
lemma allows one further nonzero map if the old values at a common point all
remain nonzero after multiplication by `k!`.

`Set.Finite.exists_injOn_apply_of_injective` separates any finite set of indices
by evaluation at a single point. The maps must depend additively and injectively
on the index, multiplication by each positive integer must be injective on the
indices, and the target is a cancellative commutative monoid.
-/

public section

namespace AddMonoidHom

variable {N ι : Type*} [AddMonoid N]

/-- Suppose that `f i` is nonzero and that at some `x`, all `k` maps indexed by `s`
have values that remain nonzero after multiplication by `k!`. Then there exists
a point `z` at which every map indexed by `insert i s` is nonzero. -/
theorem exists_forall_apply_ne_zero_insert [DecidableEq ι]
    {A : ι → Type*} [∀ j, AddMonoid (A j)] (f : ∀ j, N →+ A j)
    {i : ι} {s : Finset ι} (hi : f i ≠ 0)
    {x : N} (hx : ∀ j ∈ s, s.card.factorial • f j x ≠ 0) :
    ∃ z, ∀ j ∈ insert i s, f j z ≠ 0 := by
  classical
  by_cases hix : f i x = 0
  · obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hi
    rw [_root_.zero_apply] at hy
    -- Each old map rules out at most one of y + n • x, and the new map rules out none.
    by_contra! h
    have bad (n : Fin (s.card + 1)) : ∃ j : s, f j (y + n.val • x) = 0 := by
      obtain ⟨j, hj, he⟩ := h (y + n.val • x)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hix, hy] at he
      exact ⟨⟨j, hj⟩, he⟩
    choose j hj using bad
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
    wlog hab : a.val < b.val generalizing a b
    · exact this b a hne.symm he.symm (by omega)
    have ha := hj a
    rw [he] at ha
    have hb := hj b
    generalize j b = u at ha hb
    rw [map_add, map_nsmul] at ha hb
    rw [← Nat.add_sub_of_le hab.le, add_nsmul, ← add_assoc, ha, zero_add] at hb
    apply hx u u.prop
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (show 0 < b.val - a.val by omega)
      (show b.val - a.val ≤ s.card by omega)
    rw [hk, mul_nsmul, hb, smul_zero]
  · refine ⟨x, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hix
    exact fun h ↦ hx j hj (by rw [h, smul_zero])

/-- A finite family of additive homomorphisms of infinite additive order has a
common point at which none vanishes. The target monoids may have torsion. -/
theorem exists_forall_apply_ne_zero_of_nsmul_ne_zero [Finite ι]
    {A : ι → Type*} [∀ j, AddCommMonoid (A j)] (f : ∀ j, N →+ A j)
    (hf : ∀ j, ∀ n : ℕ, n ≠ 0 → n • f j ≠ 0) :
    ∃ x, ∀ j, f j x ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ x, ∀ j ∈ s, f j x ≠ 0 by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, hx⟩ := ih (fun j ↦ s.card.factorial • f j) fun j n hn ↦ by
      rw [← mul_smul]
      exact hf j _ (mul_ne_zero hn (Nat.factorial_ne_zero _))
    apply exists_forall_apply_ne_zero_insert f (by simpa using hf i 1 one_ne_zero) (x := x)
    simpa only [_root_.smul_apply] using hx

/-- A finite family of nonzero additive maps into commutative monoids has a common
point of nonvanishing if no positive multiple kills a nonzero element of a target. -/
theorem exists_forall_apply_ne_zero [Finite ι] {A : ι → Type*} [∀ j, AddCommMonoid (A j)]
    [∀ j, NoZeroSMulDivisors ℕ (A j)] (f : ∀ j, N →+ A j) (hf : ∀ j, f j ≠ 0) :
    ∃ n, ∀ j, f j n ≠ 0 := by
  apply exists_forall_apply_ne_zero_of_nsmul_ne_zero f
  intro j n hn h
  apply hf j
  ext x
  have he : n • f j x = 0 := by
    simpa only [_root_.smul_apply, _root_.zero_apply] using DFunLike.congr_fun h x
  exact (eq_zero_or_eq_zero_of_smul_eq_zero he).resolve_left hn

end AddMonoidHom

namespace Set.Finite

/-- Suppose the additive map `ev x` depends additively and injectively on the index `x`,
and multiplication by every positive integer is injective on the indexing monoid.
Each finite family admits a single element distinguishing its members. The target
may have torsion and is assumed cancellative. -/
theorem exists_injOn_apply_of_injective {X V B : Type*} [AddMonoid X] [HasUniqueDiv X]
    [AddMonoid V] [AddCommMonoid B] [IsCancelAdd B] {s : Set X} (hs : s.Finite)
    (ev : X →+ (V →+ B)) (he : Function.Injective ev) :
    ∃ v : V, s.InjOn fun x ↦ ev x v := by
  classical
  let ι : B →+ Algebra.GrothendieckAddGroup B := Algebra.GrothendieckAddGroup.of
  have hι : Function.Injective ι := Algebra.GrothendieckAddGroup.of_injective
  let g : X →+ (V →+ Algebra.GrothendieckAddGroup B) := (AddMonoidHom.compHom ι).comp ev
  have hg_apply (x : X) (v : V) : g x v = ι (ev x v) := by
    simp only [g, AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply]
  have hg : Function.Injective g := by
    intro x y h
    apply he
    ext v
    apply hι
    simpa only [hg_apply] using DFunLike.congr_fun h v
  let P := {p : s × s // p.1 ≠ p.2}
  let := hs.to_subtype
  let f (p : P) := g p.val.1 - g p.val.2
  have hf (p : P) (n : ℕ) (hn : n ≠ 0) : n • f p ≠ 0 := by
    intro h
    apply p.prop
    refine Subtype.ext (nsmul_right_injective hn (hg ?_))
    simpa only [f, nsmul_sub, sub_eq_zero, map_nsmul] using h
  obtain ⟨v, hv⟩ := AddMonoidHom.exists_forall_apply_ne_zero_of_nsmul_ne_zero f hf
  refine ⟨v, fun x hx y hy hxy ↦ by_contra fun hne ↦ ?_⟩
  apply hv ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hne (congrArg Subtype.val h)⟩
  simp only [f, _root_.sub_apply, sub_eq_zero, hg_apply]
  exact congrArg ι hxy

end Set.Finite
