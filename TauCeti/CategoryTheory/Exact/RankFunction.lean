/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExactStructure
import TauCeti.CategoryTheory.Exact.Split

/-!
# Rank functions on an exact category

A *rank function* on an exact category assigns to every object a natural number, additively on
conflations and such that only the zero objects have rank zero. Examples are the rank of finitely
generated projective modules over a commutative domain, and the length of objects of finite length.

An inflation `X ↣ Y` does not decrease the rank, and it is an isomorphism as soon as the two ranks
agree, since its cokernel then has rank zero. Dually, the rank of the target of a deflation is at
most that of its source, with equality only for isomorphisms.

## Main definitions

* `TauCeti.ExactStructure.RankFunction E`: the rank functions on the exact category `E`.

## Main results

* `TauCeti.ExactStructure.RankFunction.map_eq_zero_iff`: the objects of rank zero are the zero
  objects.
* `TauCeti.ExactStructure.RankFunction.map_eq_of_iso`: isomorphic objects have the same rank.
* `TauCeti.ExactStructure.RankFunction.le_of_isInflation`,
  `TauCeti.ExactStructure.RankFunction.isIso_of_isInflation_of_eq`, and their duals
  `TauCeti.ExactStructure.RankFunction.le_of_isDeflation`,
  `TauCeti.ExactStructure.RankFunction.isIso_of_isDeflation_of_eq`: the behaviour of the rank along
  inflations and deflations.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A **rank function** on an exact category: a natural number for every object, additive on
conflations and zero only on zero objects. -/
structure RankFunction (E : ExactStructure C) where
  /-- The rank of an object. -/
  toFun : C → ℕ
  /-- The rank is additive on conflations. -/
  map_conflation' {S : ShortComplex C} (hS : E.Conflation S) : toFun S.X₂ = toFun S.X₁ + toFun S.X₃
  /-- An object of rank zero is a zero object. -/
  isZero_of_map_eq_zero' {X : C} (hX : toFun X = 0) : IsZero X

namespace RankFunction

variable {E : ExactStructure C}

instance : FunLike E.RankFunction C ℕ where
  coe := toFun
  coe_injective ρ σ h := by cases ρ; cases σ; congr

@[ext]
theorem ext {ρ σ : E.RankFunction} (h : ∀ X, ρ X = σ X) : ρ = σ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : C → ℕ) (h₁ h₂) : ⇑(mk f h₁ h₂ : E.RankFunction) = f :=
  (rfl)

variable (ρ : E.RankFunction)

/-- A rank function is additive on conflations. -/
theorem map_conflation {S : ShortComplex C} (hS : E.Conflation S) : ρ S.X₂ = ρ S.X₁ + ρ S.X₃ :=
  ρ.map_conflation' hS

/-- The rank does not decrease along an inflation. -/
theorem le_of_isInflation {X Y : C} {i : X ⟶ Y} (hi : E.IsInflation i) : ρ X ≤ ρ Y := by
  obtain ⟨Z, p, w, hS⟩ := (E.isInflation_iff i).1 hi
  exact (Nat.le_add_right _ _).trans_eq (ρ.map_conflation hS).symm

/-- The rank does not increase along a deflation. -/
theorem le_of_isDeflation {X Y : C} {p : X ⟶ Y} (hp : E.IsDeflation p) : ρ Y ≤ ρ X := by
  obtain ⟨Z, i, w, hS⟩ := (E.isDeflation_iff p).1 hp
  exact (Nat.le_add_left _ _).trans_eq (ρ.map_conflation hS).symm

/-- Isomorphic objects have the same rank. -/
theorem map_eq_of_iso {X Y : C} (e : X ≅ Y) : ρ X = ρ Y :=
  (ρ.le_of_isInflation (E.isInflation_of_isIso e.hom)).antisymm
    (ρ.le_of_isInflation (E.isInflation_of_isIso e.inv))

/-- The objects of rank zero are the zero objects. -/
@[simp]
theorem map_eq_zero_iff {X : C} : ρ X = 0 ↔ IsZero X := by
  refine ⟨ρ.isZero_of_map_eq_zero', fun hX ↦ ?_⟩
  have h := ρ.map_conflation (E.conflation_zero_id X)
  have h' := ρ.map_eq_of_iso (hX.iso (isZero_zero C))
  dsimp only at h
  lia

/-- An inflation between objects of the same rank is an isomorphism. -/
theorem isIso_of_isInflation_of_eq {X Y : C} {i : X ⟶ Y} (hi : E.IsInflation i) (h : ρ X = ρ Y) :
    IsIso i := by
  obtain ⟨Z, p, w, hS⟩ := (E.isInflation_iff i).1 hi
  have hZ : IsZero Z := ρ.map_eq_zero_iff.1 (by simpa [h] using ρ.map_conflation hS)
  exact KernelFork.IsLimit.isIso_ι _ (E.isKernelCokernelPair _ hS).fIsKernel (hZ.eq_of_tgt _ _)

/-- A deflation between objects of the same rank is an isomorphism. -/
theorem isIso_of_isDeflation_of_eq {X Y : C} {p : X ⟶ Y} (hp : E.IsDeflation p) (h : ρ X = ρ Y) :
    IsIso p := by
  obtain ⟨Z, i, w, hS⟩ := (E.isDeflation_iff p).1 hp
  have hZ : IsZero Z := ρ.map_eq_zero_iff.1 (by simpa [h] using ρ.map_conflation hS)
  exact CokernelCofork.IsColimit.isIso_π _ (E.isKernelCokernelPair _ hS).gIsCokernel
    (hZ.eq_of_src _ _)

/-- The objects of a given rank. -/
def objectsOfRank (m : ℕ) : ObjectProperty C := fun X ↦ ρ X = m

@[simp]
theorem objectsOfRank_iff {m : ℕ} {X : C} : ρ.objectsOfRank m X ↔ ρ X = m :=
  Iff.rfl

instance (m : ℕ) : (ρ.objectsOfRank m).IsClosedUnderIsomorphisms where
  of_iso e hX := (ρ.map_eq_of_iso e).symm.trans hX

end RankFunction

end TauCeti.ExactStructure
