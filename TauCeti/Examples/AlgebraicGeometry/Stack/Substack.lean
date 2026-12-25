/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Substack

/-!
# Different open substacks which are equivalent stacks

For a nonempty scheme `S`, for instance the spectrum of a field, the two summands of `S ⨿ S` define
two open substacks of the stack of `S ⨿ S`. Both are equivalent to the stack of `S`, and they are
different substacks. So substacks have to be compared by their objects, or by equivalences over the
ambient stack, and not by equivalences of stacks.
-/

public section

open CategoryTheory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids

universe u

/-- For a nonempty scheme `S`, the two summands of `S ⨿ S` are different substacks. -/
theorem ofOpenImmersion_inl_ne_inr (S : Scheme.{u}) [Nonempty S] :
    ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S) ≠ ofOpenImmersion coprod.inr := by
  intro h
  let M : (ofScheme (S ⨿ S)).toSchPseudofunctor.obj (.mk (op S)) :=
    (ofScheme.objEquiv _ S).symm coprod.inl
  -- The inclusion of the first summand belongs to the first substack, so it factors through the
  -- second summand.
  have hM : (ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S)).prop _ M :=
    (ofOpenImmersion_prop_iff _ M).2 ⟨𝟙 S, by simp [M]⟩
  rw [h, ofOpenImmersion_prop_iff] at hM
  obtain ⟨t, ht⟩ := hM
  replace ht : t ≫ (coprod.inr : S ⟶ S ⨿ S) = coprod.inl := by simpa [M] using ht
  obtain ⟨x⟩ := ‹Nonempty S›
  exact Set.disjoint_left.1 (isCompl_range_inl_inr S S).disjoint ⟨x, rfl⟩
    ⟨t x, by rw [← Scheme.Hom.comp_apply, ht]⟩

/-- For a scheme `S`, the two summands of `S ⨿ S` are equivalent as stacks. -/
theorem exists_isFiberwiseEquiv_inl_inr (S : Scheme.{u}) :
    ∃ e : (ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S)).toStack.Hom
        (ofOpenImmersion (coprod.inr : S ⟶ S ⨿ S)).toStack, e.IsFiberwiseEquiv := by
  obtain ⟨a, ha⟩ := exists_isFiberwiseEquiv_ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S)
  obtain ⟨b, hb⟩ := exists_isFiberwiseEquiv_ofOpenImmersion (coprod.inr : S ⟶ S ⨿ S)
  obtain ⟨e, he, -⟩ := ha.exists_inv
  exact ⟨_, he.comp hb⟩

end TauCeti.AlgebraicGeometry.Substack
