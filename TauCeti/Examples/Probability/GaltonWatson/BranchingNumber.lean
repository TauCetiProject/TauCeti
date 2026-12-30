/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.GenerationSize
public import TauCeti.Probability.GaltonWatson.BranchingNumber
import TauCeti.Probability.Percolation.Tree.KAryTree

/-!
# The critical probability and growth of some Bienaymé–Galton–Watson trees

Examples for `TauCeti.Probability.GaltonWatson.BranchingNumber`.

* For the offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`, of mean `5 / 4`, almost surely on survival
  `p_c = 4 / 5`, `br = 5 / 4` and `|T_n| ^ (1 / n) → 5 / 4`, and there is no percolation at
  `p = p_c = 4 / 5`. The restriction to infinite trees is needed: this tree is finite with
  probability `1 / 2` (`TauCeti.Examples.Probability.GaltonWatson.GenerationSize`), and a finite
  tree has `p_c = 1`, `br = 0`, and `|T_n| ^ (1 / n) = 0` for all large `n`.
* For an offspring law of infinite mean, almost surely on survival `p_c = 0` and `br = ∞`, and
  `|T_n| ^ (1 / n) → ∞`.
* For the offspring law `δ_b` with `b ≥ 1` the tree is the complete `b`-ary tree, and the theorem
  gives its branching number `b`. This includes the ray, for `b = 1`.
* The ray percolates at its critical probability `1`, so the hypothesis `ν ≠ δ₁` cannot be dropped
  from the theorem that there is no percolation at `p_c`.
-/

public section

open Filter MeasureTheory Measure TauCeti TauCeti.Examples.GaltonWatsonGenerationSize unitInterval
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatson

section Supercritical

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

/-- Almost surely on survival, there is no percolation at the critical probability `4 / 5`. -/
example {p : I} (hp : (p : ℝ) = 4 / 5) :
    ∀ᵐ T ∂bgwLaw offspringLaw, ¬T.IsFinite →
      (p : ℝ) = T.criticalProb ∧ T.percolationProb p = 0 := by
  filter_upwards [ae_criticalProb_and_branchingNumber_offspringLaw,
    ae_forall_percolationProb_eq_zero_iff_le_criticalProb offspringLaw (by simp [offspringLaw_def])]
    with T hpc hT hinf
  have h : (p : ℝ) = T.criticalProb := hp.trans (hpc hinf).1.symm
  exact ⟨h, (hT p).2 h.le⟩

/-- Almost surely, `|T_n| ^ (1 / n)` tends to `5 / 4` if the tree is infinite and to `0` if it is
finite. -/
example : ∀ᵐ T ∂bgwLaw offspringLaw,
    (¬T.IsFinite →
      Tendsto (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 (5 / 4))) ∧
    (T.IsFinite →
      Tendsto (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 0)) := by
  filter_upwards [ae_tendsto_generationSize offspringLaw] with T hT
  exact ⟨fun hinf ↦ by simpa [offspringMean_offspringLaw] using hT hinf,
    LocallyFiniteTree.tendsto_generationSize_rpow_inv_of_isFinite⟩

/-- The restriction to infinite trees is needed: on a finite tree `|T_n| ^ (1 / n) = 0` for all
large `n`, and with probability `1 / 2` the tree is finite. -/
example (T : LocallyFiniteTree) (hT : T.IsFinite) :
    ∀ᶠ n : ℕ in atTop, (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹ = 0 := by
  obtain ⟨k, hk⟩ := LocallyFiniteTree.isFinite_iff_exists_generationSize_eq_zero.1 hT
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  rw [LocallyFiniteTree.generationSize_eq_zero_of_le (le_of_max_le_left hn) hk, Nat.cast_zero,
    ENNReal.zero_rpow_of_pos (inv_pos.2 (Nat.cast_pos.2 (le_of_max_le_right hn)))]

end Supercritical

/-- For an offspring law of infinite mean, almost surely on survival `p_c = 0` and `br = ∞`. -/
example (ν : Measure ℕ) (hν : ν.offspringMean = ∞) :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite → T.criticalProb = 0 ∧ T.branchingNumber = ∞ := by
  filter_upwards [ae_criticalProb_eq_inv_offspringMean ν,
    ae_branchingNumber_eq_offspringMean ν] with T hpc hbr hinf
  refine ⟨le_antisymm ?_ T.criticalProb_nonneg, (hbr hinf).trans hν⟩
  simpa [hν] using (hpc hinf).2

/-- For an offspring law of infinite mean, almost surely on survival the generations grow faster
than any exponential. -/
example (ν : Measure ℕ) (hν : ν.offspringMean = ∞) :
    ∀ᵐ T ∂bgwLaw ν, ¬T.IsFinite →
      Tendsto (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 ∞) :=
  hν ▸ ae_tendsto_generationSize ν

/-- For the offspring law `δ₁` the tree is the ray, which percolates at its critical probability. -/
example : ∀ᵐ T ∂bgwLaw (dirac 1), T.criticalProb = 1 ∧ T.percolationProb 1 = 1 := by
  rw [bgwLaw_dirac, ae_dirac_eq, eventually_pure]
  exact ⟨by simp [LocallyFiniteTree.criticalProb_prune_const one_ne_zero],
    LocallyFiniteTree.percolationProb_one_of_not_isFinite
      (LocallyFiniteTree.isFinite_prune_const_iff.not.2 one_ne_zero)⟩

/-- For the offspring law `δ_b` with `b ≠ 0`, the theorem gives the branching number of the complete
`b`-ary tree, in agreement with `TauCeti.LocallyFiniteTree.branchingNumber_prune_const`. -/
example (b : ℕ) (hb : b ≠ 0) : (prune fun _ ↦ b).branchingNumber = b := by
  have h := ae_branchingNumber_eq_offspringMean (dirac b)
  rw [bgwLaw_dirac, ae_dirac_eq, eventually_pure, offspringMean_dirac] at h
  exact h (LocallyFiniteTree.isFinite_prune_const_iff.not.2 hb)

end TauCeti.Examples.GaltonWatson
