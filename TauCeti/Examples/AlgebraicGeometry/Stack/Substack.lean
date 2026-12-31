/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Stack.Substack.Support
import TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme

/-!
# Examples of substacks

## Different open substacks which are equivalent stacks

For a nonempty scheme `S`, for instance the spectrum of a field, the two summands of `S ⨿ S` define
two open substacks of the stack of `S ⨿ S`. Both are equivalent to the stack of `S`, and they are
different substacks. So substacks have to be compared by their objects, or by equivalences over the
ambient stack, and not by equivalences of stacks.

## Different closed substacks with the same points

The point `V(t)` and the double point `V(t²)` of the affine line over a field are different closed
substacks with the same set of points. So a closed substack, unlike an open one, is not determined
by its points.
-/

public section

open CategoryTheory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

/-- For a nonempty scheme `S`, the two summands of `S ⨿ S` are different substacks. -/
theorem ofMono_inl_ne_inr (S : Scheme.{u}) [Nonempty S] :
    ofMono (coprod.inl : S ⟶ S ⨿ S) ≠ ofMono coprod.inr := by
  intro h
  let M : (ofScheme (S ⨿ S)).toSchPseudofunctor.obj (.mk (op S)) :=
    (ofScheme.objEquiv _ S).symm coprod.inl
  -- The inclusion of the first summand belongs to the first substack, so it factors through the
  -- second summand.
  have hM : (ofMono (coprod.inl : S ⟶ S ⨿ S)).prop _ M :=
    (ofMono_prop_iff _ M).2 ⟨𝟙 S, by simp [M]⟩
  rw [h, ofMono_prop_iff] at hM
  obtain ⟨t, ht⟩ := hM
  replace ht : t ≫ (coprod.inr : S ⟶ S ⨿ S) = coprod.inl := by simpa [M] using ht
  obtain ⟨x⟩ := ‹Nonempty S›
  exact Set.disjoint_left.1 (isCompl_range_inl_inr S S).disjoint ⟨x, rfl⟩
    ⟨t x, by rw [← Scheme.Hom.comp_apply, ht]⟩

/-- For a scheme `S`, the two summands of `S ⨿ S` are equivalent as stacks. -/
theorem exists_isFiberwiseEquiv_inl_inr (S : Scheme.{u}) :
    ∃ e : (ofMono (coprod.inl : S ⟶ S ⨿ S)).toStack.Hom
        (ofMono (coprod.inr : S ⟶ S ⨿ S)).toStack, e.IsFiberwiseEquiv := by
  obtain ⟨a, ha⟩ := exists_isFiberwiseEquiv_ofMono (coprod.inl : S ⟶ S ⨿ S)
  obtain ⟨b, hb⟩ := exists_isFiberwiseEquiv_ofMono (coprod.inr : S ⟶ S ⨿ S)
  obtain ⟨e, he, -⟩ := ha.exists_inv
  exact ⟨_, he.comp hb⟩

/-- The closed substacks `V(t)` and `V(t²)` of the affine line over a field are different and have
the same points. -/
theorem exists_isClosed_ne_support_eq (K : Type u) [Field K] :
    ∃ Z Z' : Substack (ofScheme (Spec (.of (Polynomial K)))),
      Z.IsClosed ∧ Z'.IsClosed ∧ Z ≠ Z' ∧ Z.support = Z'.support := by
  let S := Spec (.of (Polynomial K))
  let e : S.IdealSheafData ≃+*o Ideal Γ(S, ⊤) := Scheme.IdealSheafData.equivOfIsAffine
  let φ : Polynomial K ≃+* Γ(S, ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).commRingCatIsoToRingEquiv.symm
  let I : S.IdealSheafData := e.symm (Ideal.span {φ Polynomial.X})
  refine ⟨ofMono I.subschemeι, ofMono (I ^ 2).subschemeι, (isClosed_ofMono_iff _).2 inferInstance,
    (isClosed_ofMono_iff _).2 inferInstance, fun h ↦ ?_, ?_⟩
  · have h' := congrArg e (ofMono_subschemeι_inj.1 h)
    rw [map_pow, OrderRingIso.apply_symm_apply, Ideal.span_singleton_pow, ← map_pow,
      Ideal.span_singleton_eq_span_singleton] at h'
    have h2 : (Polynomial.X : Polynomial K) ^ 2 ∣ Polynomial.X ^ 1 := by
      simpa using (map_dvd_iff φ).1 h'.symm.dvd
    exact absurd ((pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X).1 h2) (by simp)
  · refine (schemeEquivPointSet S).surjective.preimage_injective ?_
    rw [preimage_support_ofMono, preimage_support_ofMono, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.range_subschemeι]
    simp

end TauCeti.AlgebraicGeometry.Substack
