/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.Data.Finset.Basic

/-!
# Object properties containing zero

This file supplements `Mathlib.CategoryTheory.ObjectProperty.ContainsZero`.

## Main definitions

* `CategoryTheory.ObjectProperty.NotIsZero`: the objects of `P` are nonzero. It is
  `¬ P.ContainsZero` (`CategoryTheory.ObjectProperty.notIsZero_iff_not_containsZero`), as a class.

## Main results

* `CategoryTheory.ObjectProperty.prop_of_mem_or_isZero`: if `P` contains zero and is closed under
  isomorphisms, a family of objects lying in `P` on a finite set `s` and zero outside `s` lies in
  `P` everywhere.
* `CategoryTheory.ObjectProperty.forall_prop_iff_of_isZero` and
  `CategoryTheory.ObjectProperty.forall_prop_iff_of_isZero₂`: a family of objects which is zero
  except at one index, or at two, lies in `P` exactly when the remaining objects do.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

universe u v

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

/-- If `P` contains zero and is closed under isomorphisms, an indexed family `X : ι → C` that
lies in `P` on a finite set `s` and consists of zero objects outside `s` lies in `P`
everywhere. -/
lemma prop_of_mem_or_isZero [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {ι : Type*} {X : ι → C} {s : Finset ι}
    (hs : ∀ i : ι, i ∉ s → IsZero (X i)) (hsP : ∀ i ∈ s, P (X i)) (i : ι) :
    P (X i) := by
  classical
  exact if hi : i ∈ s then hsP i hi else P.prop_of_isZero (hs i hi)

/-- If `P` contains zero and is closed under isomorphisms, a family `X : ι → C` consisting of zero
objects except at `i₀` and `i₁`, where it is isomorphic to `Y₀` and `Y₁`, lies in `P` exactly when
`Y₀` and `Y₁` do. -/
lemma forall_prop_iff_of_isZero₂ [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {ι : Type*} {X : ι → C} {i₀ i₁ : ι} {Y₀ Y₁ : C} (e₀ : X i₀ ≅ Y₀) (e₁ : X i₁ ≅ Y₁)
    (h : ∀ i, i ≠ i₀ → i ≠ i₁ → IsZero (X i)) : (∀ i, P (X i)) ↔ P Y₀ ∧ P Y₁ := by
  classical
  rw [← P.prop_iff_of_iso e₀, ← P.prop_iff_of_iso e₁]
  exact ⟨fun hX ↦ ⟨hX i₀, hX i₁⟩, fun hX ↦ P.prop_of_mem_or_isZero (s := {i₀, i₁})
    (fun i hi ↦ by simp_all) (by simpa using hX)⟩

/-- If `P` contains zero and is closed under isomorphisms, a family `X : ι → C` consisting of zero
objects except at `i₀`, where it is isomorphic to `Y`, lies in `P` exactly when `Y` does. -/
lemma forall_prop_iff_of_isZero [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {ι : Type*} {X : ι → C} {i₀ : ι} {Y : C} (e : X i₀ ≅ Y) (h : ∀ i, i ≠ i₀ → IsZero (X i)) :
    (∀ i, P (X i)) ↔ P Y :=
  (P.forall_prop_iff_of_isZero₂ e e fun i hi _ ↦ h i hi).trans and_self_iff

/-- The objects of `P` are nonzero. This is `¬ P.ContainsZero`
(`ObjectProperty.notIsZero_iff_not_containsZero`), stated as a class so that it can be an instance
argument. -/
class NotIsZero : Prop where
  /-- Objects of `P` are nonzero. -/
  not_isZero ⦃X : C⦄ : P X → ¬ IsZero X

/-- Objects of `P` are nonzero exactly when `P` contains no zero object. -/
lemma notIsZero_iff_not_containsZero : P.NotIsZero ↔ ¬ P.ContainsZero :=
  ⟨fun hP ⟨_, hZ, hPZ⟩ => hP.not_isZero hPZ hZ, fun h => ⟨fun X hX hZ => h ⟨X, hZ, hX⟩⟩⟩

end CategoryTheory.ObjectProperty
