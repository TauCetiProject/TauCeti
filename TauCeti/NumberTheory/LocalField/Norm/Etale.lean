/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.LocalField.Norm.Open
public import TauCeti.RingTheory.Norm.Subgroup
import Mathlib.RingTheory.Etale.Field
/-! # Openness of étale norm groups

Over a nonarchimedean local field a nonzero étale algebra has open norm group.
This gives continuity of the quadratic norm character. -/
public section
namespace TauCeti
/-- Over a nonarchimedean local field `K`, the norms of units of a nonzero étale `K`-algebra
form an open subgroup of `Kˣ`. -/
theorem isOpen_normGroup_of_etale (K A : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.Etale K A] :
    IsOpen (normGroup K A : Set Kˣ) := by
  obtain ⟨I, _, E, _, _, e, h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp inferInstance
  obtain ⟨i, -⟩ := Function.ne_iff.mp (e.injective.ne zero_ne_one)
  have : ∀ j, Module.Finite K (E j) := fun j ↦ (h j).1
  have := (h i).2
  exact Subgroup.isOpen_mono (e.normGroup_le_normGroup_of_pi i) isOpen_normGroup
end TauCeti
