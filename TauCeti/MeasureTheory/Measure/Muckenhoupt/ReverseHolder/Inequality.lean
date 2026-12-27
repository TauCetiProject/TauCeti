/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Measure.Muckenhoupt.Doubling
import TauCeti.MeasureTheory.Measure.Muckenhoupt.ReverseHolder.AInfty

/-!
# The reverse Hölder inequality for Muckenhoupt weights

Let `μ` be a doubling measure on a pseudometric space with its Borel σ-algebra and let `w` be an
`A_p` weight for `μ`. There are `ε > 0` and `C < ∞` with

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`

for every open ball `B`. The numbers `ε` and `C` depend only on `p`, the doubling constant of `μ`
and a bound for the `A_p` constant of `w`.

## Main results

* `TauCeti.exists_setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_isMuckenhouptAp`:
  the reverse Hölder inequality.

## References

* R. R. Coifman, C. Fefferman, *Weighted norm inequalities for maximal functions and singular
  integrals*, Studia Math. **51** (1974), 241–250.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.2.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal

universe u

namespace TauCeti

/-- **Reverse Hölder inequality for `A_p` weights.** Let `D` and `K` be finite. There are `ε > 0`
and a finite `C`, depending only on `p`, `D` and `K`, such that on every pseudometric space with its
Borel σ-algebra, for every measure `μ` that is doubling with constant `D`, every `w ∈ A_p` with
`[w]_{A_p} ≤ K` and every open ball `B`,

`(⨍_B w ^ (1 + ε) dμ) ^ (1 / (1 + ε)) ≤ C ⨍_B w dμ`. -/
theorem exists_setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_isMuckenhouptAp (p : ℝ)
    (D K : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
      [BorelSpace X] {μ : Measure X} {w : X → ℝ≥0∞}, IsDoubling μ D → μ.IsMuckenhouptAp p w →
      μ.muckenhouptApConst p w ≤ K → ∀ (x : X) (r : ℝ),
      (⨍⁻ z in ball x r, w z ^ (1 + ε) ∂μ) ^ (1 + ε)⁻¹ ≤ C * ⨍⁻ z in ball x r, w z ∂μ := by
  have hβ : 1 - (1 - 2⁻¹) ^ p / (K : ℝ≥0∞) < 1 := by
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.div_ne_zero.2 ⟨?_, ?_⟩)
    · rw [ENNReal.one_sub_inv_two]
      exact (ENNReal.rpow_pos (by simp) (by simp)).ne'
    · exact ENNReal.coe_ne_top
  obtain ⟨ε, hε, C, hC⟩ := exists_setLAverage_rpow_rpow_inv_le_mul_setLAverage_of_aInfty.{u} D
    (D ^ p * K) (α := 2⁻¹) (by simp) hβ
  refine ⟨ε, hε, C, fun {X _ _ _ μ w} hD hw hK x r ↦ hC hD ?_ hw.aemeasurable x r
    fun y ρ _ E _ hEB hμE ↦ hw.withDensity_le_of_measure_le hK hEB hμE⟩
  exact (hw.isDoubling_withDensity hD).mono (by
    gcongr
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hK)

end TauCeti
