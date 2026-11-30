/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# The discrete quotient `ℚ_p/ℤ_p`

The p-adic rationals modulo the p-adic integers, with the quotient topology, are discrete.
Every nonzero p-adic integer acts surjectively on this quotient, even though it may not be
invertible over `ℤ_p`. These facts are useful for discrete coefficients of p-adic twists.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- The quotient `ℚ_p/ℤ_p` is discrete in its quotient topology. -/
theorem discreteTopology_ratQuotInt : DiscreteTopology D := by
  apply Submodule.Quotient.discreteTopology_of_isOpen (1 : Submodule ℤ_[p] ℚ_[p])
  have heq : ((1 : Submodule ℤ_[p] ℚ_[p]) : Set ℚ_[p]) = Set.range ((↑) : ℤ_[p] → ℚ_[p]) := by
    ext x
    rw [SetLike.mem_coe, Submodule.mem_one, Set.mem_range]
    simp only [PadicInt.algebraMap_apply]
    rfl
  rw [heq]
  exact PadicInt.isOpenEmbedding_coe.isOpen_range

/-- A nonzero p-adic integer acts surjectively on `ℚ_p/ℤ_p`. -/
theorem surjective_smul_ratQuotInt {a : ℤ_[p]} (ha : a ≠ 0) :
    Function.Surjective (fun x : D ↦ a • x) := by
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap _ _
  have ha' : ι a ≠ 0 := fun h ↦ ha ((IsFractionRing.injective _ _) (h.trans ι.map_zero.symm))
  intro x
  obtain ⟨v, rfl⟩ := (1 : Submodule ℤ_[p] ℚ_[p]).mkQ_surjective x
  obtain ⟨w, hw⟩ := (isUnit_iff_ne_zero.mpr ha').smul_bijective.surjective v
  have hw' : a • w = v := (algebraMap_smul ℚ_[p] a w).symm.trans hw
  let π := (1 : Submodule ℤ_[p] ℚ_[p]).mkQ
  exact ⟨π w, (map_smul π a w).symm.trans (congrArg π hw')⟩

end PadicInt
