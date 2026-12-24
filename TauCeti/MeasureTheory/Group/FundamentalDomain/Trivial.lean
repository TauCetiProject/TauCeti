/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# The fundamental domain of a trivial group

The whole space is a fundamental domain of the action of a trivial group, for every measure
(`MeasureTheory.IsFundamentalDomain.univ_of_subsingleton`).
-/

public section

open Set

namespace MeasureTheory

/-- The whole space is a fundamental domain of the action of a trivial group. -/
@[to_additive /-- The whole space is a fundamental domain of the additive action of a trivial
group. -/]
theorem IsFundamentalDomain.univ_of_subsingleton {G α : Type*} [Group G] [Subsingleton G]
    [MulAction G α] [MeasurableSpace α] (μ : Measure α) : IsFundamentalDomain G univ μ where
  nullMeasurableSet := .univ
  ae_covers := .of_forall fun _ ↦ ⟨1, mem_univ _⟩
  aedisjoint := Subsingleton.pairwise

end MeasureTheory
