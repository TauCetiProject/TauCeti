/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Sobolev.Sharp
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.BoundedVariation.W1p
import TauCeti.Analysis.Sobolev.W1p.LevelSet

/-!
# The sharp Sobolev inequality in `W^{1,1}`

In a real Euclidean space of dimension `n ≥ 2`, put `ωₙ = volume (ball 0 1)` and
`p = n / (n - 1)`. Every `u ∈ W^{1,1}(E)` satisfies

`‖u‖ₚ ≤ (n ωₙ^(1/n))⁻¹ ∫ ‖∇u‖`

(`TauCeti.W1p.eLpNorm_value_le_inv_mul_lintegral_enorm_gradient`), since the total variation of
`u` is at most `∫ ‖∇u‖`. The constant is optimal, as smooth compactly supported functions
approximating the indicator of a ball show
(`TauCeti.exists_contDiff_near_extremizers_sharp_sobolev`), but no nonzero function of `W^{1,1}`
attains it (`TauCeti.W1p.eLpNorm_value_eq_inv_mul_lintegral_enorm_gradient_iff`).

A function attaining equality in `W^{1,1}` attains it in the BV inequality as well, so it is a.e.
a constant multiple of an indicator
(`TauCeti.eLpNorm_eq_inv_mul_totalVariationOn_iff_exists_ae_eq_smul_indicator`) and takes only two
values a.e. The weak gradient of a Sobolev function vanishes a.e. on each of its level sets
(`TauCeti.W1p.gradient_ae_eq_zero_on_level_set`), so the gradient vanishes a.e., and then so does
the function.

## References

* N. Fusco, F. Maggi, A. Pratelli, *The sharp quantitative Sobolev inequality for functions of
  bounded variation*, J. Funct. Anal. **244** (2007), §1, inequality (1.4) and its equality case.
-/

public noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0}

/-- **The sharp Sobolev inequality in `W^{1,1}`.** In dimension `n ≥ 2`, every `u ∈ W^{1,1}(E)`
satisfies `‖u‖ₚ ≤ (n ωₙ^(1/n))⁻¹ ∫ ‖∇u‖` for `p = n / (n - 1)`. -/
theorem W1p.eLpNorm_value_le_inv_mul_lintegral_enorm_gradient
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (u : W1p (volume : Measure E) ⊤ 1) :
    eLpNorm (W1p.value u) p volume ≤
      (ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
        (finrank ℝ E : ℝ)⁻¹))⁻¹ * ∫⁻ x, ‖W1p.gradient u x‖ₑ :=
  (eLpNorm_le_inv_mul_totalVariationOn (W1p.integrable_value u) hp).trans
    (by gcongr; simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.totalVariationOn_value_le u)

/-- The weak gradient of `u ∈ W^{1,1}(E)` vanishes a.e. when the value of `u` is a.e. a
constant multiple of an indicator. -/
private theorem W1p.ae_gradient_eq_zero_of_ae_eq_smul_indicator
    (u : W1p (volume : Measure E) ⊤ 1) {c : ℝ} {s : Set E}
    (hus : W1p.value u =ᵐ[volume] c • s.indicator 1) :
    ∀ᵐ x ∂volume, W1p.gradient u x = 0 := by
  have h₀ := W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u 0
  have h₁ := W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u c
  have hΩ := (⊤ : Opens E).isOpen.measurableSet
  filter_upwards [(ae_restrict_iff' hΩ).1 h₀, (ae_restrict_iff' hΩ).1 h₁, hus] with x h₀ h₁ hx
  by_cases hxs : x ∈ s
  · exact h₁ trivial (by simp [hx, hxs])
  · exact h₀ trivial (by simp [hx, hxs])

/-- **No nonzero function of `W^{1,1}` attains the sharp Sobolev inequality.** In dimension
`n ≥ 2`, `u ∈ W^{1,1}(E)` satisfies `‖u‖ₚ = (n ωₙ^(1/n))⁻¹ ∫ ‖∇u‖` for `p = n / (n - 1)` only when
`u = 0` a.e. -/
theorem W1p.eLpNorm_value_eq_inv_mul_lintegral_enorm_gradient_iff
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) (u : W1p (volume : Measure E) ⊤ 1) :
    eLpNorm (W1p.value u) p volume =
        (ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) ^
          (finrank ℝ E : ℝ)⁻¹))⁻¹ * ∫⁻ x, ‖W1p.gradient u x‖ₑ ↔
      W1p.value u =ᵐ[volume] 0 := by
  have hzero {c : ℝ} {s : Set E} (hus : W1p.value u =ᵐ[volume] c • s.indicator 1) :
      ∫⁻ x, ‖W1p.gradient u x‖ₑ = 0 :=
    (lintegral_congr_ae ((W1p.ae_gradient_eq_zero_of_ae_eq_smul_indicator u hus).mono
      fun x hx ↦ by simp [hx])).trans lintegral_zero
  constructor
  · intro h
    have hfin : totalVariationOn volume ⊤ (W1p.value u) ≠ ∞ :=
      (memBV_iff.mp (W1p.memBV_value u)).2.ne
    have heq := le_antisymm (eLpNorm_le_inv_mul_totalVariationOn (W1p.integrable_value u) hp)
      (by rw [h]; gcongr; simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.totalVariationOn_value_le u)
    obtain ⟨c, s, -, -, -, hus⟩ :=
      (eLpNorm_eq_inv_mul_totalVariationOn_iff_exists_ae_eq_smul_indicator
        (W1p.integrable_value u) hp hfin).1 heq
    rwa [hzero hus, mul_zero, eLpNorm_eq_zero_iff (by exact_mod_cast hp.symm.pos.ne')] at h
  · intro h
    rw [hzero (c := 0) (s := ∅) (h.trans (.of_eq (by simp))), mul_zero, eLpNorm_congr_ae h,
      eLpNorm_zero]

end TauCeti
