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

/-- An open subscheme of `X`, given by an open immersion `j`, defines an open immersion of
stacks. -/
private lemma isOpenImmersion_stackMap {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Hom.IsOpenImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map j)) :=
  (isOpenImmersion_ofSheafMap_yoneda_map_iff j).2 inferInstance

/-- The open substack of the stack of `X` given by an open immersion `j : U ⟶ X`. -/
def ofOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] : Substack (ofScheme X) :=
  range _ (isOpenImmersion_stackMap j).isImmersion.isFiberwiseFullyFaithful

lemma isOpen_ofOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (ofOpenImmersion j).IsOpen :=
  (isOpen_range_iff _ _).2 (isOpenImmersion_stackMap j)

/-- For a nonempty scheme `S`, the two summands of `S ⨿ S` are different substacks. -/
theorem ofOpenImmersion_inl_ne_inr (S : Scheme.{u}) [Nonempty S] :
    ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S) ≠ ofOpenImmersion coprod.inr := by
  intro h
  let M : (ofScheme (S ⨿ S)).toSchPseudofunctor.obj (.mk (op S)) :=
    (ofSheaf.objEquiv _ S).symm coprod.inl
  -- The inclusion of the first summand belongs to the first substack, so it factors through the
  -- second summand.
  have hM : (ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S)).prop _ M :=
    (range_ofSheafMap_prop_iff _ _ M).2 ⟨𝟙 S, by simp [M]⟩
  rw [h] at hM
  obtain ⟨s, hs⟩ := (range_ofSheafMap_prop_iff _ _ M).1 hM
  let t : S ⟶ S := s
  have ht : t ≫ (coprod.inr : S ⟶ S ⨿ S) = coprod.inl := by simpa [M] using hs
  obtain ⟨x⟩ := ‹Nonempty S›
  exact Set.disjoint_left.1 (isCompl_range_inl_inr S S).disjoint ⟨x, rfl⟩
    ⟨t x, by rw [← Scheme.Hom.comp_apply, ht]⟩

/-- Two targets of equivalences from the same stack are equivalent. -/
private lemma exists_isFiberwiseEquiv {A B C : StackInGroupoids.{u}} {a : A.Hom B} {b : A.Hom C}
    (ha : a.IsFiberwiseEquiv) (hb : b.IsFiberwiseEquiv) :
    ∃ e : B.Hom C, e.IsFiberwiseEquiv := by
  rw [Hom.isFiberwiseEquiv_iff] at ha
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (a.app S).toFunctor.IsEquivalence := ha S.as.unop
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence a
  have hE : Hom.IsFiberwiseEquiv (X := B) (Y := A) E.inv :=
    (Hom.isFiberwiseEquiv_iff _).2 fun T ↦ E.isEquivalence_inv_app (.mk (op T))
  exact ⟨_, hE.comp hb⟩

/-- For a scheme `S`, the two summands of `S ⨿ S` are equivalent as stacks. -/
theorem exists_isFiberwiseEquiv_inl_inr (S : Scheme.{u}) :
    ∃ e : (ofOpenImmersion (coprod.inl : S ⟶ S ⨿ S)).toStack.Hom
        (ofOpenImmersion (coprod.inr : S ⟶ S ⨿ S)).toStack, e.IsFiberwiseEquiv :=
  exists_isFiberwiseEquiv
    (isFiberwiseEquiv_toRange _ (isOpenImmersion_stackMap _).isImmersion.isFiberwiseFullyFaithful)
    (isFiberwiseEquiv_toRange _ (isOpenImmersion_stackMap _).isImmersion.isFiberwiseFullyFaithful)

end TauCeti.AlgebraicGeometry.Substack
