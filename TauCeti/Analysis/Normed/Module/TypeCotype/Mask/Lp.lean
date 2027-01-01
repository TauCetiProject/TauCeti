/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.InnerProductSpace
import TauCeti.Probability.Process.JohnNirenberg.UnitSum

/-!
# Mask constants of scalar L¹ spaces

At moment one, Fubini bounds both mask constants by the scalar constants. Moment
comparison for unit sums transfers finiteness from the scalar estimate at moment two
to every positive finite moment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5, pp. 130–140.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For a unit law both mask constants of scalar `L¹` are finite at every positive finite moment. -/
theorem maskConst_Lp_one_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Measure 𝕜} [IsProbabilityMeasure u] (hu : IsUnitLaw u) (M : Mask) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) : maskConst (Lp 𝕜 1 μ) M u p < ∞ := by
  obtain ⟨_, h₁⟩ := hu.exists_momentBound (E := Lp 𝕜 1 μ) ENNReal.one_ne_top hp₀
  obtain ⟨_, h₂⟩ := hu.exists_momentBound (E := Lp 𝕜 1 μ) hp one_ne_zero
  obtain ⟨_, h₃⟩ := hu.exists_momentBound (E := 𝕜) ENNReal.ofNat_ne_top one_ne_zero (p := 2)
  obtain ⟨_, h₄⟩ := hu.exists_momentBound (E := 𝕜) ENNReal.one_ne_top two_ne_zero
  rw [maskConst_lt_top_iff_of_momentBounds h₁ h₂]
  refine (maskConst_Lp_le ENNReal.one_ne_top).trans_lt ?_
  rw [maskConst_lt_top_iff_of_momentBounds h₃ h₄]
  exact (maskConst_two_le_one (hu.memLp_id 2) hu.integral_id).trans_lt ENNReal.one_lt_top

end TauCeti.TypeCotype
