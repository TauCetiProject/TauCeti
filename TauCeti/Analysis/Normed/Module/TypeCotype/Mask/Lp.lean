/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
import TauCeti.Analysis.Normed.Module.TypeCotype.Mask.InnerProductSpace
import TauCeti.Probability.Process.JohnNirenberg.UnitSum

/-!
# Mask constants of Bochner spaces at arbitrary moments

At the matching moment `r`, Fubini's theorem bounds the full and the triangular mask constant of
`Lʳ(μ; E)` by that of `E` (`TauCeti.TypeCotype.maskConst_Lp_le`). For a unit law, that is, random
signs or uniform phases, moment comparison of the random sums extends the finiteness to all moments:
if a mask constant of `E` is finite at some moment `0 < p < ∞`, then so is that of `Lʳ(μ; E)` at the
same `p`, for every `1 ≤ r < ∞` (`TauCeti.TypeCotype.maskConst_Lp_lt_top`).

At moment two the constants of an inner product space are at most one. Hence the constants of
`Lʳ(μ; H)` are finite for every inner product space `H`, in particular those of scalar `Lʳ(μ)`
(`TauCeti.TypeCotype.maskConst_Lp_lt_top_of_innerProductSpace`). This includes `r = 1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5, pp. 130–140.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω} {u : Measure 𝕜}
  [IsProbabilityMeasure u] {M : Mask} {p r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **Finite mask constants pass to Bochner spaces.** For a unit law and `1 ≤ r < ∞`, if the full or
triangular mask constant of `E` is finite at a moment `0 < p < ∞`, then so is that of `Lʳ(μ; E)` at
the same moment. The exponents `p` and `r` are unrelated, and `μ` is arbitrary. -/
theorem maskConst_Lp_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hu : IsUnitLaw u) (hr : r ≠ ∞) (hp₀ : p ≠ 0) (hp : p ≠ ∞) (h : maskConst E M u p < ∞) :
    maskConst (Lp E r μ) M u p < ∞ := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  obtain ⟨_, h₁⟩ := hu.exists_momentBound (E := Lp E r μ) hr hp₀
  obtain ⟨_, h₂⟩ := hu.exists_momentBound (E := Lp E r μ) hp hr₀
  obtain ⟨_, h₃⟩ := hu.exists_momentBound (E := E) hr hp₀
  obtain ⟨_, h₄⟩ := hu.exists_momentBound (E := E) hp hr₀
  rw [maskConst_lt_top_iff_of_momentBounds h₁ h₂]
  exact (maskConst_Lp_le hr).trans_lt ((maskConst_lt_top_iff_of_momentBounds h₃ h₄).1 h)

/-- For a unit law both mask constants of `Lʳ(μ; H)`, `H` an inner product space and `1 ≤ r < ∞`,
are finite at every moment `0 < p < ∞`. For `H = 𝕜` this is the scalar space `Lʳ(μ)`. -/
theorem maskConst_Lp_lt_top_of_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (hu : IsUnitLaw u) (hr : r ≠ ∞) (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    maskConst (Lp H r μ) M u p < ∞ := by
  obtain ⟨_, h₁⟩ := hu.exists_momentBound (E := H) (p := 2) ENNReal.ofNat_ne_top hp₀
  obtain ⟨_, h₂⟩ := hu.exists_momentBound (E := H) hp two_ne_zero
  refine maskConst_Lp_lt_top hu hr hp₀ hp ((maskConst_lt_top_iff_of_momentBounds h₁ h₂).2 ?_)
  exact (maskConst_two_le_one (hu.memLp_id 2) hu.integral_id).trans_lt ENNReal.one_lt_top

end TauCeti.TypeCotype
