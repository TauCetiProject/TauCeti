/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.Extinction

/-!
# Extinction with infinitely many children

The root has no child or infinitely many, with probability one half each. The offspring generating
function is `1/2` on `[0, 1)` and jumps to `1` at one: its limit from the left at one is the
probability `1/2` that the number of children is finite. The extinction probability is `1/2`,
the probability that the root has no child, despite the jump at one.
-/

public section

open MeasureTheory Filter TauCeti.BranchingRandomWalk
open scoped ENNReal Topology

namespace TauCeti.Examples.BranchingRandomWalk

/-- The family with no child. -/
def childless : Family := fun _ ↦ none

/-- The family with a child at displacement zero in every slot. -/
def zeroBrood : Family := fun _ ↦ some 0

theorem numChildren_childless : numChildren childless = 0 := by
  simp [numChildren_def, childless]

theorem numChildren_zeroBrood : numChildren zeroBrood = ⊤ := by
  simp [numChildren_def, zeroBrood]

/-- No child or infinitely many, with probability one half each. -/
noncomputable def noneOrInfinite : Measure Family :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac childless + Measure.dirac zeroBrood)

instance : IsProbabilityMeasure noneOrInfinite := by
  constructor
  simp [noneOrInfinite, ENNReal.inv_two_add_inv_two]

/-- Below one, the offspring generating function is constant, equal to one half. -/
theorem offspringPGF_noneOrInfinite {p : ℝ≥0∞} (hp : p < 1) :
    offspringPGF noneOrInfinite p = 1 / 2 := by
  rw [offspringPGF_def, noneOrInfinite, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac' _ (measurable_tprod_occupied p),
    lintegral_dirac' _ (measurable_tprod_occupied p),
    tprod_occupied_of_ne_top (by simp [numChildren_childless]),
    tprod_occupied_of_eq_top numChildren_zeroBrood hp, numChildren_childless]
  simp

/-- The offspring generating function tends to one half, the probability of finitely many
children, from the left at one, while its value at one is `1`. -/
theorem tendsto_offspringPGF_noneOrInfinite :
    Tendsto (offspringPGF noneOrInfinite) (𝓝[<] 1) (𝓝 (1 / 2)) :=
  tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun _ hp ↦
    (offspringPGF_noneOrInfinite hp).symm

/-- The extinction probability is one half. -/
theorem fieldLaw_noneOrInfinite_extinction : fieldLaw noneOrInfinite extinction = 1 / 2 := by
  refine le_antisymm (fieldLaw_extinction_le (offspringPGF_noneOrInfinite ?_).le) ?_
  · exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top |>.trans_eq' (by simp)
  · rw [fieldLaw_extinction_eq_iSup]
    exact le_iSup_of_le 1 (by simp [offspringPGF_noneOrInfinite])

end TauCeti.Examples.BranchingRandomWalk
