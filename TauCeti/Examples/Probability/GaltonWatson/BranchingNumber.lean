/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.GenerationSize
public import TauCeti.Probability.GaltonWatson.BranchingNumber
import TauCeti.Combinatorics.Tree.Growth

/-!
# The critical probability of some Bienaymé–Galton–Watson trees

Examples for `TauCeti.Probability.GaltonWatson.BranchingNumber`.

* For the offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`, of mean `5 / 4`, almost surely on survival
  `p_c = 4 / 5` and `br = 5 / 4`. The restriction to infinite trees is needed: this tree is finite
  with probability `1 / 2` (`TauCeti.Examples.Probability.GaltonWatson.GenerationSize`), and a
  finite tree has `p_c = 1` and `br = 0`.
* For an offspring law of infinite mean, almost surely on survival `p_c = 0` and `br = ∞`.
* For the offspring law `δ_b` with `b ≥ 1` the tree is the complete `b`-ary tree, and the theorem
  gives its branching number `b`. This includes the ray, for `b = 1`.
-/

public section

open MeasureTheory Measure TauCeti TauCeti.Examples.GaltonWatsonGenerationSize unitInterval
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatson

section Supercritical

/-- The mean of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `5 / 4`. -/
theorem offspringMean_offspringLaw : offspringLaw.offspringMean = 5 / 4 := by
  rw [offspringMean_def, offspringLaw_def]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, mul_one]
  rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.eq_div_iff (by simp)
    (by simp), mul_add, ENNReal.mul_inv_cancel (by simp) (by simp)]
  norm_num

/-- Almost surely on survival, `p_c = 4 / 5` and `br = 5 / 4`. -/
theorem ae_criticalProb_and_branchingNumber_offspringLaw :
    ∀ᵐ T ∂bgwLaw offspringLaw, ¬T.IsFinite →
      T.criticalProb = 4 / 5 ∧ T.branchingNumber = 5 / 4 := by
  filter_upwards [ae_criticalProb_eq_inv_offspringMean offspringLaw,
    ae_branchingNumber_eq_offspringMean offspringLaw] with T hpc hbr hinf
  refine ⟨?_, (hbr hinf).trans offspringMean_offspringLaw⟩
  have h := congrArg ENNReal.toReal (hpc hinf).2
  rw [ENNReal.toReal_ofReal T.criticalProb_nonneg, offspringMean_offspringLaw] at h
  simpa using h

/-- Almost surely on survival, the tree percolates at `p = 9 / 10`. -/
example {p : I} (hp : (p : ℝ) = 9 / 10) :
    ∀ᵐ T ∂bgwLaw offspringLaw, ¬T.IsFinite → 0 < T.percolationProb p := by
  filter_upwards [ae_criticalProb_eq_inv_offspringMean offspringLaw] with T hT hinf
  refine (hT hinf).1 p ?_
  have h : (5 / 4 : ℝ≥0∞) = ENNReal.ofReal (5 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [offspringMean_offspringLaw, hp, h, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_lt_ofReal]
  norm_num

end Supercritical

/-- For an offspring law of infinite mean, almost surely on survival `p_c = 0` and `br = ∞`. -/
example (ν : Measure ℕ) (hν : ν.offspringMean = ∞) :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → T.criticalProb = 0 ∧ T.branchingNumber = ∞ := by
  filter_upwards [ae_criticalProb_eq_inv_offspringMean ν,
    ae_branchingNumber_eq_offspringMean ν] with T hpc hbr hinf
  refine ⟨le_antisymm ?_ T.criticalProb_nonneg, (hbr hinf).trans hν⟩
  simpa [hν] using (hpc hinf).2

/-- For the offspring law `δ_b` with `b ≠ 0`, the theorem gives the branching number of the complete
`b`-ary tree, in agreement with `TauCeti.LocallyFiniteTree.branchingNumber_prune_const`. -/
example (b : ℕ) (hb : b ≠ 0) : (prune fun _ ↦ b).branchingNumber = b := by
  have h := ae_branchingNumber_eq_offspringMean (dirac b)
  rw [bgwLaw_dirac, ae_dirac_eq, Filter.eventually_pure, offspringMean_dirac] at h
  exact h (LocallyFiniteTree.isFinite_prune_const_iff.not.2 hb)

end TauCeti.Examples.GaltonWatson
