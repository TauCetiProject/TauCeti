/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Growth

/-!
# Examples: the growth rate of a Bienaymé–Galton–Watson tree

The almost sure bound `limsup |T_n| ^ (1 / n) ≤ m` of
`MeasureTheory.Measure.ae_limsup_generationSize_le` is attained by the deterministic offspring laws:
when every individual has exactly `b` children, the tree is the complete `b`-ary tree, with
`|T_n| = b ^ n`, and the limsup is `b = m`. For `b = 0` this uses `0 ^ (1 / n) = 0` for `n ≥ 1`.
-/

public section

open Filter MeasureTheory Measure TauCeti
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonGrowth

/-- With deterministic offspring number `b`, the growth rate of the BGW tree is almost surely equal
to the offspring mean `b`. -/
example (b : ℕ) : ∀ᵐ T ∂bgwLaw (dirac b),
    limsup (fun n : ℕ ↦ (T.generationSize n : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop =
      (dirac b).offspringMean := by
  rw [bgwLaw_dirac, ae_dirac_eq, eventually_pure, offspringMean_dirac]
  refine (limsup_congr ?_).trans (limsup_const _)
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [ENNReal.pow_rpow_inv_natCast hn]

end TauCeti.Examples.GaltonWatsonGrowth
