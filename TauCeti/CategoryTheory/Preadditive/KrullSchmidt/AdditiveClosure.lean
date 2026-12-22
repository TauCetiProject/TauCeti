/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Additive closures in a Krull-Schmidt category

An object with a local endomorphism ring lies in the additive closure `add G` exactly when it is a
direct summand of `G` (`TauCeti.additiveClosure_iff_nonempty_retract`), since the identity is a
finite sum of composites through the copies of `G` and one of them is invertible; and it lies in
`add (⨁ P)`, for a finite biproduct `⨁ P` of objects with local endomorphism rings, exactly when it
is isomorphic to some `P j` (`TauCeti.additiveClosure_biproduct_iff_exists_iso`).

Hence, in a Krull-Schmidt category, an object `X` lies in `add M` exactly when every
indecomposable direct summand of `X` is a direct summand of `M`
(`TauCeti.additiveClosure_iff_forall_indecomposable`): `X` is a finite biproduct of indecomposable
objects, each a direct summand of `X`.
Thus one can compare additive closures by comparing the sets of isomorphism classes of
indecomposable summands, ignoring multiplicities.

## Main results

* `TauCeti.additiveClosure_iff_nonempty_retract`: an object with a local endomorphism ring lies in
  `add G` exactly when it is a direct summand of `G`.
* `TauCeti.additiveClosure_biproduct_iff_exists_iso`: for a finite family `P` of objects with
  local endomorphism rings, the objects of `add (⨁ P)` with local endomorphism rings are the `P j`,
  up to isomorphism.
* `TauCeti.additiveClosure_iff_forall_indecomposable`: in a Krull-Schmidt category, `X ∈ add M`
  exactly when every indecomposable direct summand of `X` is a direct summand of `M`.
* `TauCeti.additiveClosure_eq_iff_forall_indecomposable` characterizes equality of additive
  closures in a Krull-Schmidt category by equality of the indecomposable summands up to isomorphism.
* `TauCeti.additiveClosure_biproduct_le_iff_range_subset` compares the additive closures of finite
  biproducts of objects with local endomorphism rings by inclusion of their sets of isomorphism
  classes.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w w' v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- An object with a local endomorphism ring lies in the additive closure of `G` exactly when it
is a direct summand of `G`. -/
theorem additiveClosure_iff_nonempty_retract {G X : C} [IsLocalRing (End X)] :
    additiveClosure G X ↔ Nonempty (Retract X G) := by
  refine ⟨fun hX ↦ ?_, fun ⟨h⟩ ↦ (additiveClosure G).prop_of_retract h (additiveClosure_self G)⟩
  obtain ⟨n, ⟨h⟩⟩ := additiveClosure_iff.1 hX
  exact (exists_nonempty_retract_of_retract_biproduct _ h).choose_spec

/-- **The objects of `add (⨁ P)` with local endomorphism rings**: for a finite family `P` of objects
with local endomorphism rings and `X` with a local endomorphism ring, `X` lies in the additive
closure of the finite biproduct `⨁ P` exactly when it is isomorphic to some `P j`. -/
theorem additiveClosure_biproduct_iff_exists_iso {κ : Type w} [Finite κ] (P : κ → C)
    (hP : ∀ j, IsLocalRing (End (P j))) {X : C} [IsLocalRing (End X)] :
    additiveClosure (⨁ P) X ↔ ∃ j, Nonempty (X ≅ P j) := by
  rw [additiveClosure_iff_nonempty_retract]
  refine ⟨fun ⟨h⟩ ↦ ?_, fun ⟨j, ⟨e⟩⟩ ↦
    ⟨(Retract.ofIso e).trans ⟨biproduct.ι P j, biproduct.π P j, by simp⟩⟩⟩
  obtain ⟨j, hj⟩ := exists_isIso_comp_π_of_retract P hP h
  exact ⟨j, ⟨asIso (h.i ≫ biproduct.π P j)⟩⟩

/-- For finite biproducts of objects with local endomorphism rings, inclusion of additive
closures is inclusion of the sets of isomorphism classes of the summands. -/
theorem additiveClosure_biproduct_le_iff_range_subset {ι : Type w} {κ : Type w'} [Finite ι]
    [Finite κ] (P : ι → C) (Q : κ → C)
    (hP : ∀ i, IsLocalRing (End (P i))) (hQ : ∀ j, IsLocalRing (End (Q j))) :
    additiveClosure (⨁ P) ≤ additiveClosure (⨁ Q) ↔
      Set.range (toSkeleton ∘ P) ⊆ Set.range (toSkeleton ∘ Q) := by
  rw [Set.range_subset_iff]
  constructor
  · intro h i
    have := hP i
    obtain ⟨j, ⟨e⟩⟩ := (additiveClosure_biproduct_iff_exists_iso Q hQ).1
      (h _ ((additiveClosure_biproduct_iff_exists_iso P hP).2 ⟨i, ⟨Iso.refl _⟩⟩))
    exact ⟨j, congr_toSkeleton_of_iso e.symm⟩
  · intro h
    refine additiveClosure_le_iff.2 ((additiveClosure (⨁ Q)).prop_of_isLimit_fan
      (biproduct.isLimit P) fun i ↦ ?_)
    have := hP i
    obtain ⟨j, hj⟩ := h i
    exact (additiveClosure_biproduct_iff_exists_iso Q hQ).2 ⟨j, ⟨Skeleton.isoOfEq hj.symm⟩⟩

/-- **Additive closures through indecomposable summands**: in a Krull-Schmidt category, `X` lies in
`add M` exactly when every indecomposable direct summand of `X` is a direct summand of `M`. -/
theorem additiveClosure_iff_forall_indecomposable [IsKrullSchmidt C] {M X : C} :
    additiveClosure M X ↔
      ∀ Y : C, Indecomposable Y → Nonempty (Retract Y X) → Nonempty (Retract Y M) := by
  refine ⟨fun hX Y hY ⟨r⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end Y).1 hY
    exact additiveClosure_iff_nonempty_retract.1 ((additiveClosure M).prop_of_retract r hX)
  · obtain ⟨n, P, hP, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
    refine (additiveClosure M).prop_of_retract e.retract
      ((additiveClosure M).prop_of_isLimit (biproduct.isLimit P) fun ⟨i⟩ ↦ ?_)
    have := hP i
    obtain ⟨r⟩ := h (P i) indecomposable_of_isLocalRing_end
      ⟨{ i := biproduct.ι P i ≫ e.inv, r := e.hom ≫ biproduct.π P i }⟩
    exact (additiveClosure M).prop_of_retract r (additiveClosure_self M)

/-- Two objects generate the same additive closure exactly when they have the same
indecomposable direct summands, disregarding multiplicities. -/
theorem additiveClosure_eq_iff_forall_indecomposable [IsKrullSchmidt C] {X Y : C} :
    additiveClosure X = additiveClosure Y ↔
      ∀ Z : C, Indecomposable Z → (Nonempty (Retract Z X) ↔ Nonempty (Retract Z Y)) := by
  constructor
  · intro h Z hZ
    have := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end Z).1 hZ
    rw [← additiveClosure_iff_nonempty_retract, h, additiveClosure_iff_nonempty_retract]
  · intro h
    exact le_antisymm
      (additiveClosure_le_iff.2 (additiveClosure_iff_forall_indecomposable.2 fun Z hZ ↦
        (h Z hZ).1))
      (additiveClosure_le_iff.2 (additiveClosure_iff_forall_indecomposable.2 fun Z hZ ↦
        (h Z hZ).2))

end TauCeti
