/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart.GluedDisc

/-!
# The output sweep of the pair of pants

The core chart `TauCeti.Floer.pairOfPantsCoreChart` sweeps out the core `S₀` of the pair of pants
`S = ℂ ∖ {0, 1}` from the collared concatenation of the two input circles at height `0`, at
`s ≤ 0`, to a loop around the output circle `‖w‖ = 2`, at `s ≥ 1`. The output cylinder
`TauCeti.Floer.pairOfPantsOutputCylinder` runs in that circle from this loop to the end loop of
the output end at height `0`, and the end chart `TauCeti.Floer.endChart` of the output end `∞`
runs from there towards the puncture as its height `s ≤ 0` decreases.

The **output sweep** `TauCeti.Floer.pairOfPantsOutputSweep` runs through these three pieces in
turn: the core chart at the heights `s ≤ 1`, the output cylinder at the height `s - 1` for
`1 < s ≤ 2`, and the output end at the height `2 - s` for `s > 2`. It is a continuous map of the
plane into `S` (`TauCeti.Floer.continuous_pairOfPantsOutputSweep`,
`TauCeti.Floer.pairOfPantsOutputSweep_mem_thricePuncturedSphereReal`), `1`-periodic in its second
variable (`TauCeti.Floer.pairOfPantsOutputSweep_apply_add_one`), but not smooth at the heights `1`
and `2` where the pieces meet. It stays at height at most `0` on the two input ends
(`TauCeti.Floer.fst_positiveEndCoord_pairOfPantsOutputSweep_nonpos`), and up to the height `2` it
runs in the closed disc of radius `2` (`TauCeti.Floer.norm_symm_pairOfPantsOutputSweep_le`).
Composed with a map of the pair of pants, it is the cylinder traced by the core and the output end
of that map, which does not see the map on the input ends beyond their circles at height `0`.
Unlike the smooth chart `TauCeti.Floer.pairOfPantsOutputChart R` of the truncation `S_R`, it runs
through the whole output end.
-/

public section

noncomputable section

open Set TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The **output sweep** of the pair of pants: the cylinder swept out by the core chart
(`TauCeti.Floer.pairOfPantsCoreChart`) at the heights `s ≤ 1`, then by the output cylinder
(`TauCeti.Floer.pairOfPantsOutputCylinder`) at the height `s - 1` for `1 < s ≤ 2`, and then by
the output end at the height `2 - s ≤ 0` for `s > 2`. It is continuous, but not smooth at the
heights `1` and `2`. -/
def pairOfPantsOutputSweep (z : ℝ × ℝ) : ℝ × ℝ :=
  if z.1 ≤ 1 then pairOfPantsCoreChart z
  else if z.1 ≤ 2 then pairOfPantsOutputCylinder (z.1 - 1, z.2)
  else endChart .inf (2 - z.1, z.2)

/-- Up to the height `1` the output sweep is the core chart. -/
theorem pairOfPantsOutputSweep_mk_of_le_one {s : ℝ} (hs : s ≤ 1) (t : ℝ) :
    pairOfPantsOutputSweep (s, t) = pairOfPantsCoreChart (s, t) := by
  simp [pairOfPantsOutputSweep, hs]

/-- Between the heights `1` and `2` the output sweep is the output cylinder. -/
theorem pairOfPantsOutputSweep_mk_of_mem_Ioc {s : ℝ} (hs : s ∈ Ioc 1 2) (t : ℝ) :
    pairOfPantsOutputSweep (s, t) = pairOfPantsOutputCylinder (s - 1, t) := by
  simp [pairOfPantsOutputSweep, not_le.2 hs.1, hs.2]

/-- Beyond the height `2` the output sweep is the output end. -/
theorem pairOfPantsOutputSweep_mk_of_two_lt {s : ℝ} (hs : 2 < s) (t : ℝ) :
    pairOfPantsOutputSweep (s, t) = endChart .inf (2 - s, t) := by
  simp [pairOfPantsOutputSweep, not_le.2 hs, not_le.2 (one_lt_two.trans hs)]

theorem continuous_pairOfPantsOutputSweep : Continuous pairOfPantsOutputSweep := by
  refine (contDiff_pairOfPantsCoreChart (n := 0)).continuous.if_le
    ((((contDiff_pairOfPantsOutputCylinder (n := 0)).continuous.comp (by fun_prop))).if_le
      ((contDiff_endChart .inf 0).continuous.comp (by fun_prop)) continuous_fst continuous_const
      fun z hz ↦ ?_) continuous_fst continuous_const fun z hz ↦ ?_ <;>
    obtain ⟨s, t⟩ := z <;> dsimp only at hz <;> subst hz
  · norm_num [pairOfPantsOutputCylinder_mk_one]
  · norm_num [pairOfPantsOutputCylinder_mk_zero]

theorem pairOfPantsOutputSweep_mem_thricePuncturedSphereReal (z : ℝ × ℝ) :
    pairOfPantsOutputSweep z ∈ thricePuncturedSphereReal := by
  unfold pairOfPantsOutputSweep
  split_ifs with h₁ h₂
  · exact pairOfPantsCoreChart_mem_thricePuncturedSphereReal z
  · exact pairOfPantsOutputCylinder_mem_thricePuncturedSphereReal _
  · exact endChart_mem_thricePuncturedSphereReal (by simp; linarith)

/-- Up to the height `2`, the output sweep runs in the closed disc of radius `2`: through the core
chart, which lies in the truncation `S₀`, and through the output circle. -/
theorem norm_symm_pairOfPantsOutputSweep_le {s : ℝ} (hs : s ≤ 2) (t : ℝ) :
    ‖Complex.equivRealProdCLM.symm (pairOfPantsOutputSweep (s, t))‖ ≤ 2 := by
  rcases le_or_gt s 1 with h₁ | h₁
  · rw [pairOfPantsOutputSweep_mk_of_le_one h₁]
    exact (mem_truncation_zero_iff.1 (pairOfPantsCoreChart_mem_preimage_truncation (s, t))).2.2
  · rw [pairOfPantsOutputSweep_mk_of_mem_Ioc ⟨h₁, hs⟩, norm_symm_pairOfPantsOutputCylinder]

/-- **The output sweep stays off the input ends**: it lies at height at most `0` on each input end
`q ≠ ∞`, since the core chart and the output cylinder lie at height at most `0` on every end and
the output end lies there on every other end. -/
theorem fst_positiveEndCoord_pairOfPantsOutputSweep_nonpos {q : Puncture} (hq : q ≠ .inf)
    (z : ℝ × ℝ) : (positiveEndCoord q (pairOfPantsOutputSweep z)).1 ≤ 0 := by
  unfold pairOfPantsOutputSweep
  split_ifs with h₁ h₂
  · exact fst_positiveEndCoord_pairOfPantsCoreChart_nonpos q z
  · exact fst_positiveEndCoord_pairOfPantsOutputCylinder_nonpos q _
  · exact fst_positiveEndCoord_endChart_nonpos_of_ne hq (by simp; linarith)

/-- The output sweep is `1`-periodic in its second variable. -/
@[simp]
theorem pairOfPantsOutputSweep_apply_add_one (s t : ℝ) :
    pairOfPantsOutputSweep (s, t + 1) = pairOfPantsOutputSweep (s, t) := by
  unfold pairOfPantsOutputSweep
  split_ifs
  · exact pairOfPantsCoreChart_apply_add_one s t
  · exact pairOfPantsOutputCylinder_apply_add_one (s - 1) t
  · exact endChart_add_one .inf (2 - s) t

end TauCeti.Floer
