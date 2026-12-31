/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.BohrSet.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Examples of Bohr sets

The Bohr set without frequencies is the whole group. On `ZMod 2`, the nontrivial character takes
the values `1` and `-1`, at chordal distance `2`. Its Bohr set of width `ρ` is therefore `{0}` for
`ρ < 2`, and the whole group for `ρ ≥ 2`.
-/

public section

open scoped NNReal

namespace TauCeti.BohrSet

example {G : Type*} [AddMonoid G] [TopologicalSpace G] (ρ : ℝ≥0) :
    (ofFinset (G := G) ∅ (by simp) ρ).rank = 0 ∧
      (ofFinset (G := G) ∅ (by simp) ρ).chordSet = Set.univ := by
  simp

example {ρ : ℝ≥0} (hρ : ρ < 2) :
    (ofFinset {ZMod.toCircle (N := 2)} (fun _ _ ↦ continuous_of_discreteTopology) ρ).chordSet =
      {0} := by
  ext x
  simp only [mem_chordSet_ofFinset, Finset.mem_singleton, forall_eq, Set.mem_singleton_iff]
  obtain rfl | rfl : x = 0 ∨ x = 1 := by decide +revert
  · simp
  · -- The value of the character at `1` is `-1`, at distance `2` from `1`.
    have h : ‖((ZMod.toCircle (1 : ZMod 2) : Circle) : ℂ) - 1‖ = 2 := by
      rw [ZMod.toCircle_one_zmod_two, Circle.coe_neg, Circle.coe_one]
      norm_num
    simp only [h, one_ne_zero, iff_false, not_le]
    exact_mod_cast hρ

example {ρ : ℝ≥0} (hρ : 2 ≤ ρ) :
    (ofFinset {ZMod.toCircle (N := 2)} (fun _ _ ↦ continuous_of_discreteTopology) ρ).chordSet =
      Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_chordSet_ofFinset.2 fun ψ _ ↦ ?_
  calc ‖(ψ x : ℂ) - 1‖ ≤ ‖(ψ x : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num
    _ ≤ ρ := mod_cast hρ

end TauCeti.BohrSet
