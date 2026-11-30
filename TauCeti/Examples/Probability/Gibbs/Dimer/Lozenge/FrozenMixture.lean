/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.FrozenMixture

/-!
# Checks for the extreme points of slope fibres

For `ν₃ = (δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3`:

* `ν₃` lies in `𝒢_inv` with slope `(1/3, 1/3)` (`nu3_mem_lozengeGibbsInvariant`,
  `lozengeSlope_nu3`), and the invariant event "`M = M₁`" has measure `1/3`
  (`nu3_singleton_frozen_zero`);
* `ν₃` is an extreme point of the slope fibre over `(1/3, 1/3)` (`nu3_mem_extremePoints_fibre`),
  but it is not ergodic (`not_ergodicVAdd_nu3`), hence not an extreme point of `𝒢_inv`
  (`nu3_notMem_extremePoints_lozengeGibbsInvariant`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.LozengeFrozenMixture

/-- The frozen tiling by lozenges of the single type `k + 1`: all edges of direction `k`. -/
abbrev frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

/-- `ν₃ = (δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3`. -/
def nu3 : Measure (TriEdge → Bool) :=
  ∑ j : Fin 3, (3⁻¹ : ℝ≥0) • Measure.dirac (frozen j)

/-- The weights of `ν₃` sum to one. -/
theorem sum_three_inv : ∑ _j : Fin 3, (3⁻¹ : ℝ≥0) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `ν₃` is a probability measure. -/
instance instIsProbabilityMeasureNu3 : IsProbabilityMeasure nu3 :=
  isProbabilityMeasure_sum_smul_dirac sum_three_inv frozen

/-- `ν₃` is carried by the frozen tilings. -/
theorem ae_frozen_nu3 : ∀ᵐ ω ∂nu3, ∃ k : Fin 3, ω = fun e => decide (e.k = k) :=
  ae_frozen_sum_smul_dirac_decide_k_eq fun _ => 3⁻¹

/-- `ν₃` lies in `𝒢_inv`. -/
theorem nu3_mem_lozengeGibbsInvariant : nu3 ∈ lozengeGibbsInvariant :=
  mem_lozengeGibbsInvariant_of_ae_frozen ae_frozen_nu3

/-- `ν₃` has slope `(1/3, 1/3)`. -/
theorem lozengeSlope_nu3 : lozengeSlope nu3 = (1 / 3, 1 / 3) := by
  ext
  · rw [lozengeSlope_fst, nu3, lozengeEdgeDensity_sum_smul_dirac_decide_k_eq]
    norm_num
  · rw [lozengeSlope_snd, nu3, lozengeEdgeDensity_sum_smul_dirac_decide_k_eq]
    norm_num

/-- The invariant event "`M = M₁`" has `ν₃`-measure `1/3`. -/
theorem nu3_singleton_frozen_zero : nu3 {frozen 0} = 3⁻¹ := by
  rw [measure_singleton_decide_k_eq_of_ae_frozen ae_frozen_nu3, ← ENNReal.ofReal_toReal
    (measure_ne_top _ _), ← measureReal_def, ← lozengeEdgeDensity_def, ← lozengeSlope_fst,
    lozengeSlope_nu3, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- `ν₃` is an extreme point of the slope fibre over `(1/3, 1/3)`. -/
theorem nu3_mem_extremePoints_fibre :
    nu3 ∈ extremePoints ℝ≥0∞
      {ν | ν ∈ lozengeGibbsInvariant ∧ lozengeSlope ν = (1 / 3, 1 / 3)} :=
  lozengeSlope_nu3 ▸ mem_extremePoints_setOf_lozengeSlope_eq_of_ae_frozen ae_frozen_nu3

/-- `ν₃` is not ergodic. -/
theorem not_ergodicVAdd_nu3 : ¬ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) nu3 :=
  not_ergodicVAdd_of_ae_frozen ae_frozen_nu3 (by rw [lozengeSlope_nu3]; norm_num)
    (by rw [lozengeSlope_nu3]; norm_num) (by rw [lozengeSlope_nu3]; norm_num)

/-- `ν₃` is not an extreme point of `𝒢_inv`. -/
theorem nu3_notMem_extremePoints_lozengeGibbsInvariant :
    nu3 ∉ extremePoints ℝ≥0∞ lozengeGibbsInvariant := fun h =>
  not_ergodicVAdd_nu3
    ((mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd nu3_mem_lozengeGibbsInvariant).1 h)

end TauCeti.Examples.LozengeFrozenMixture
