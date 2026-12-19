/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveClosure
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Basic representatives of additive closures

An object is basic if it is a finite biproduct of pairwise nonisomorphic indecomposables.
In a Krull-Schmidt category, uniqueness of decomposition makes this condition independent
of the decomposition. Keeping one index of each isomorphism class gives a basic direct
summand with the same additive closure. Two basic objects with the same additive closure
are isomorphic, since their decompositions are both indexed by the same set of isomorphism
classes.

## Main results

* `TauCeti.isBasicObject_biproduct_iff` tests basicness on a given decomposition.
* `TauCeti.exists_isBasicObject_retract` constructs a basic representative as a direct summand.
* `TauCeti.IsBasicObject.nonempty_iso_of_additiveClosure_eq` gives uniqueness up to isomorphism.

## References

* Henning Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Theorem 4.2 (uniqueness of decompositions).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w w' v u

variable {C : Type u} [Category.{v} C] {X Y : C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section

variable [HasZeroMorphisms C] [HasFiniteBiproducts C]

/-- A **basic object** is a finite biproduct of indecomposables whose isomorphism classes
are pairwise distinct. The empty family is allowed. -/
def IsBasicObject (X : C) : Prop :=
  ∃ (n : ℕ) (P : Fin n → C), (∀ i, Indecomposable (P i)) ∧
    Function.Injective (toSkeleton ∘ P) ∧ Nonempty (X ≅ ⨁ P)

/-- Unfolding the basic object condition into a decomposition without repeated summands. -/
theorem isBasicObject_def :
    IsBasicObject X ↔ ∃ (n : ℕ) (P : Fin n → C), (∀ i, Indecomposable (P i)) ∧
      Function.Injective (toSkeleton ∘ P) ∧ Nonempty (X ≅ ⨁ P) :=
  Iff.rfl

/-- Being basic is invariant under isomorphism. -/
theorem IsBasicObject.of_iso (hX : IsBasicObject X) (e : X ≅ Y) : IsBasicObject Y := by
  obtain ⟨n, P, hP, h, ⟨φ⟩⟩ := hX
  exact ⟨n, P, hP, h, ⟨e.symm ≪≫ φ⟩⟩

end

variable [Preadditive C] [HasFiniteBiproducts C]

variable {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]

/-- For finite biproducts of objects with local endomorphism rings, inclusion of additive
closures is inclusion of the sets of isomorphism classes of the summands. -/
theorem additiveClosure_biproduct_le_iff_range_subset (P : ι → C) (Q : κ → C)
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

variable [IsKrullSchmidt C]

/-- A finite biproduct of indecomposables is basic exactly when no isomorphism class
occurs twice in this decomposition. -/
theorem isBasicObject_biproduct_iff (P : ι → C) (hP : ∀ i, Indecomposable (P i)) :
    IsBasicObject (⨁ P) ↔ Function.Injective (toSkeleton ∘ P) := by
  constructor
  · rintro ⟨n, Q, hQ, hinj, ⟨e⟩⟩
    obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing P Q
      (fun i ↦ (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).1 (hP i))
      (fun j ↦ (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).1 (hQ j)) e
    have he (i : ι) : toSkeleton (P i) = toSkeleton (Q (σ i)) :=
      toSkeleton_eq_toSkeleton_iff.2 (hσ i)
    intro i j hij
    exact σ.injective (hinj ((he i).symm.trans (hij.trans (he j))))
  · intro h
    obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
    exact ⟨n, P ∘ σ.symm, fun i ↦ hP _, h.comp σ.symm.injective,
      ⟨biproduct.whiskerEquiv σ fun i ↦ eqToIso (by simp)⟩⟩

/-- **Basic representative as a direct summand.** Keep one summand of each isomorphism
class in a Krull-Schmidt decomposition. -/
theorem exists_isBasicObject_retract (X : C) :
    ∃ Y : C, IsBasicObject Y ∧ Nonempty (Retract Y X) ∧ additiveClosure X = additiveClosure Y := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  let f := toSkeleton ∘ P
  obtain ⟨p, he, hp⟩ := Set.exists_image_eq_injOn_of_subset_range (Set.Subset.refl (Set.range f))
  let Q := p.domRestrict P
  let r : Retract (⨁ Q) X :=
    (Retract.mk (biproduct.fromSubtype P (· ∈ p)) (biproduct.toSubtype P (· ∈ p))
      (biproduct.fromSubtype_toSubtype P (· ∈ p))).trans e.symm.retract
  refine ⟨⨁ Q, ?_, ⟨r⟩, le_antisymm ?_ r.additiveClosure_le⟩
  · refine (isBasicObject_biproduct_iff Q (fun i ↦
      (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).2 (hP i.val))).2 ?_
    exact hp.injective
  · rw [e.additiveClosure_eq, additiveClosure_biproduct_le_iff_range_subset P Q hP
      (fun i ↦ hP i.val)]
    exact ((Set.range_domRestrict f p).trans he).ge

/-- Every object has a basic representative generating the same additive closure. -/
theorem exists_isBasicObject (X : C) :
    ∃ Y : C, IsBasicObject Y ∧ additiveClosure X = additiveClosure Y := by
  obtain ⟨Y, hY, -, h⟩ := exists_isBasicObject_retract X
  exact ⟨Y, hY, h⟩

/-- **Uniqueness of basic representatives.** Equal additive closures identify the sets of
isomorphism classes, and each set indexes its basic representative without repetitions. -/
theorem IsBasicObject.nonempty_iso_of_additiveClosure_eq (hX : IsBasicObject X)
    (hY : IsBasicObject Y) (h : additiveClosure X = additiveClosure Y) : Nonempty (X ≅ Y) := by
  obtain ⟨m, P, hP, hp, ⟨e⟩⟩ := hX
  obtain ⟨n, Q, hQ, hq, ⟨d⟩⟩ := hY
  rw [e.additiveClosure_eq, d.additiveClosure_eq] at h
  have lp i := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).1 (hP i)
  have lq j := (IsKrullSchmidt.indecomposable_iff_isLocalRing_end _).1 (hQ j)
  have hs := Set.Subset.antisymm
    ((additiveClosure_biproduct_le_iff_range_subset P Q lp lq).1 h.le)
    ((additiveClosure_biproduct_le_iff_range_subset Q P lq lp).1 h.ge)
  let σ := (Equiv.ofInjective _ hp).trans (Set.equivOfEq hs)
  let τ := σ.trans (Equiv.ofInjective _ hq).symm
  exact ⟨e ≪≫ biproduct.whiskerEquiv τ (fun i ↦
    Skeleton.isoOfEq (Equiv.apply_ofInjective_symm hq (σ i))) ≪≫ d.symm⟩

/-- Passing to the additive closure classifies basic objects satisfying a property
invariant under equality of additive closures. The target allows arbitrary multiplicities. -/
theorem _root_.CategoryTheory.ObjectProperty.bijOn_additiveClosure_of_isBasicObject
    (P : ObjectProperty C)
    (hP : ∀ ⦃X Y : C⦄, P X → additiveClosure X = additiveClosure Y → P Y) :
    Set.BijOn (fun X : Skeleton C ↦ additiveClosure ((fromSkeleton C).obj X))
      {X | IsBasicObject ((fromSkeleton C).obj X) ∧ P ((fromSkeleton C).obj X)}
      {Q | ∃ X : C, P X ∧ Q = additiveClosure X} := by
  refine ⟨fun X hX ↦ ⟨_, hX.2, rfl⟩, ?_, ?_⟩
  · intro X hX Y hY h
    obtain ⟨e⟩ := hX.1.nonempty_iso_of_additiveClosure_eq hY.1 h
    simpa only [toSkeleton_fromSkeleton_obj] using congr_toSkeleton_of_iso e
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨Y, hY, h⟩ := exists_isBasicObject X
    let e := fromSkeletonToSkeletonIso Y
    have he := h.trans e.symm.additiveClosure_eq
    exact ⟨toSkeleton Y, ⟨hY.of_iso e.symm, hP hX he⟩, he.symm⟩

end TauCeti
