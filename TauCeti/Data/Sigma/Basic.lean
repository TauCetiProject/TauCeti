/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sigma.Basic
import Mathlib.Basic.Unique
import Mathlib.Data.Quot

/-!
# Dependent sums

When every fibre is a subsingleton, the first projection is injective. Hence a
subsingleton index type makes the entire dependent sum a subsingleton.

When every fibre is a quotient by an equivalence relation, `TauCeti.sigmaMk_quotMk_eq_iff` says when
two elements of the dependent sum given by representatives are equal.
-/

public section

namespace TauCeti

/-- A dependent sum of subsingletons over a subsingleton is a subsingleton. -/
instance {α : Type*} {β : α → Type*} [Subsingleton α] [∀ a, Subsingleton (β a)] :
    Subsingleton (Σ a, β a) :=
  Sigma.fst_injective.subsingleton

/-- Two elements of a dependent sum of quotients by equivalence relations are equal exactly when
their indices agree and their representatives are related. -/
theorem sigmaMk_quotMk_eq_iff {ι : Type*} {X : ι → Type*} {r : ∀ i, X i → X i → Prop}
    (hr : ∀ i, Equivalence (r i)) {i j : ι} {x : X i} {y : X j} :
    (⟨i, Quot.mk (r i) x⟩ : Σ i, Quot (r i)) = ⟨j, Quot.mk (r j) y⟩ ↔
      ∃ h : i = j, r j (h ▸ x) y := by
  constructor
  · intro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨rfl, ((hr i).quot_mk_eq_iff _ _).1 (eq_of_heq h)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg (Sigma.mk i) (Quot.sound h)

end TauCeti
