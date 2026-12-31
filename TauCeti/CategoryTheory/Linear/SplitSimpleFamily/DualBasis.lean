/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# The dual basis of a basis of morphisms to a member of a split simple family

Let `S` be a split simple family (`TauCeti.IsSplitSimpleFamily`) of an `R`-linear category, for a
commutative semiring `R`. Composition is a perfect pairing of `S i ⟶ X` with `X ⟶ S i`, with values
in the scalars, so every finite basis of `X ⟶ S i` has a dual basis of `S i ⟶ X`
(`TauCeti.IsSplitSimpleFamily.exists_homToDual`). This file names it. It is the only family that is
dual to the given basis.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.homToDual`: the basis of `S i ⟶ X` dual to a basis of `X ⟶ S i`.

## Main results

* `TauCeti.IsSplitSimpleFamily.homToDual_comp`: the duality.
* `TauCeti.IsSplitSimpleFamily.eq_homToDual`: a dual family is the dual basis.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
  {i : ι} {X : C} {κ : Type*} [Finite κ]

open scoped Classical in
/-- The **dual basis** of a basis `c` of `X ⟶ S i`: the basis of `S i ⟶ X` whose composites with
the members of `c` are `𝟙 (S i)` or `0`. -/
def homToDual (c : Module.Basis κ R (X ⟶ S i)) : Module.Basis κ R (S i ⟶ X) :=
  (hS.exists_homToDual i X c).choose

/-- The dual basis is dual to the given basis under composition. -/
@[reassoc (attr := simp)]
theorem homToDual_comp [DecidableEq κ] (c : Module.Basis κ R (X ⟶ S i)) (j k : κ) :
    hS.homToDual c j ≫ c k = if j = k then 𝟙 (S i) else 0 := by
  rw [homToDual]
  generalize_proofs h
  -- `h` states the duality with the classical decidable equality of `κ`.
  convert h.choose_spec j k

/-- A family dual to a basis of `X ⟶ S i` is its dual basis. -/
theorem eq_homToDual [DecidableEq κ] {c : Module.Basis κ R (X ⟶ S i)} {b : κ → (S i ⟶ X)}
    (h : ∀ j k, b j ≫ c k = if j = k then 𝟙 (S i) else 0) : b = hS.homToDual c :=
  funext fun j ↦ hS.hom_ext_of_basis c fun k ↦ by rw [h, homToDual_comp]

end TauCeti.IsSplitSimpleFamily
