/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Hamel bases of `ℝ` over `ℚ`

A Hamel basis of `ℝ` over `ℚ` has cardinality `Module.rank ℚ ℝ`, which is the continuum by
Mathlib's `Real.rank_rat_real`. So it has at least two elements, and it is as large as `ℝ`
itself: there is a `ℚ`-linearly independent family of reals indexed by the reals
(`TauCeti.exists_linearIndependent_rat_real`).
-/

public section

namespace Real

/-- A Hamel basis of `ℝ` over `ℚ` has at least two elements. -/
instance nontrivial_ofVectorSpaceIndex_rat_real :
    Nontrivial (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
  rw [← Cardinal.one_lt_iff_nontrivial, (Module.Basis.ofVectorSpace ℚ ℝ).mk_eq_rank'',
    Real.rank_rat_real]
  exact_mod_cast Cardinal.nat_lt_continuum 1

end Real

namespace TauCeti

/-- **A Hamel basis of `ℝ` over `ℚ` is as large as `ℝ`**: there is a family of reals indexed by
the reals that is linearly independent over `ℚ`. -/
theorem exists_linearIndependent_rat_real : ∃ v : ℝ → ℝ, LinearIndependent ℚ v := by
  obtain ⟨s, hs, hli⟩ := (le_rank_iff_exists_linearIndependent (K := ℚ) (V := ℝ)
    (c := Cardinal.mk ℝ)).1 (by rw [Real.rank_rat_real, Cardinal.mk_real])
  obtain ⟨e⟩ := Cardinal.eq.1 hs
  exact ⟨fun x ↦ (e.symm x : ℝ), hli.linearIndependent.comp e.symm e.symm.injective⟩

end TauCeti
