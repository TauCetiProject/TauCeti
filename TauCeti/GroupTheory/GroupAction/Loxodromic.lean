/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Loxodromic elements of group actions

Following B. H. Bowditch, *Convergence groups and configuration spaces*, §2, a loxodromic
element has infinite order and exactly two fixed points.
-/

public section

namespace TauCeti

open MulAction

variable {G Y : Type*} [Group G] [MulAction G Y]

/-- An element is loxodromic if it has infinite order and exactly two fixed points. -/
def IsLoxodromic (Y : Type*) [MulAction G Y] (g : G) : Prop :=
  orderOf g = 0 ∧ ∃ a b : Y, a ≠ b ∧ fixedBy Y g = {a, b}

/-- The defining characterization of a loxodromic element. -/
theorem isLoxodromic_def (g : G) :
    IsLoxodromic Y g ↔ orderOf g = 0 ∧ ∃ a b : Y, a ≠ b ∧ fixedBy Y g = {a, b} :=
  Iff.rfl

/-- A loxodromic element has infinite order. -/
theorem IsLoxodromic.orderOf_eq_zero {g : G} (h : IsLoxodromic Y g) : orderOf g = 0 :=
  (isLoxodromic_def g).1 h |>.1

/-- A loxodromic element has exactly two distinct fixed points. -/
theorem IsLoxodromic.exists_fixedBy_eq_pair {g : G} (h : IsLoxodromic Y g) :
    ∃ a b : Y, a ≠ b ∧ fixedBy Y g = {a, b} :=
  (isLoxodromic_def g).1 h |>.2

end TauCeti
