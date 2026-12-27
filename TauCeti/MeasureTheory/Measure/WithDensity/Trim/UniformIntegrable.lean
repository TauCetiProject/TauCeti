/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable

import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Uniform integrability of densities on sub-σ-algebras

Let `μ` be a finite measure and `ν` any measure with `μ ≪ ν`, and let `X t` be a density of `μ` with
respect to `ν` on a sub-σ-algebra `m t` for every `t` in an index set, that is, `X t` is
`m t`-measurable and `μ s = ∫⁻ ω in s, X t ω ∂ν` for every `m t`-measurable set `s`. Then the family
`X` is uniformly integrable for `ν`. The σ-algebras `m t` need not be ordered.

The integral of `X t` over `{n ≤ X t}` is the `μ`-measure of this set, and its `ν`-measure is at
most `μ univ / n`. So the result follows from the `ε`–`δ` form of absolute continuity,
`MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_measure_lt_of_measure_lt`.

## Main results

* `MeasureTheory.uniformIntegrable_toReal_of_forall_setLIntegral_eq`: if `μ ≪ ν`, densities of `μ`
  with respect to `ν` on any family of sub-σ-algebras are uniformly integrable for `ν`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- If `μ ≪ ν`, densities of `μ` with respect to `ν` on any family of sub-σ-algebras are uniformly
integrable for `ν`. The measure `ν` may be infinite, and it need not be σ-finite on the
sub-σ-algebras. -/
theorem uniformIntegrable_toReal_of_forall_setLIntegral_eq [IsFiniteMeasure μ]
    {m : ι → MeasurableSpace Ω} (hm : ∀ t, m t ≤ mΩ) {X : ι → Ω → ℝ≥0∞}
    (hXm : ∀ t, Measurable[m t] (X t))
    (hX : ∀ t s, MeasurableSet[m t] s → μ s = ∫⁻ ω in s, X t ω ∂ν) (hμν : μ ≪ ν) :
    UniformIntegrable (fun t ω ↦ (X t ω).toReal) 1 ν := by
  have hXm' (t : ι) : Measurable (X t) := (hXm t).mono (hm t) le_rfl
  have hint (t : ι) : ∫⁻ ω, X t ω ∂ν = μ univ := by rw [hX t univ .univ, setLIntegral_univ]
  have hnorm (t : ι) {s : Set Ω} (hs : MeasurableSet[m t] s) :
      eLpNorm (s.indicator fun ω ↦ (X t ω).toReal) 1 ν = μ s := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm t s hs).nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm (hXm' t).ennreal_toReal.aestronglyMeasurable, hX t s hs]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_lt_top (hXm' t) (hint t ▸ measure_ne_top μ univ)] with ω hω
      using Real.eNorm_toReal hω.ne
  refine ⟨unifIntegrable_of le_rfl ENNReal.one_ne_top
    (fun t ↦ (hXm' t).ennreal_toReal.aestronglyMeasurable) fun ε hε ↦ ?_,
    (iSup_le fun t ↦ by simpa using (hnorm t .univ).le).trans_lt (measure_lt_top μ univ)⟩
  -- By absolute continuity `μ` is small on the sets `{n ≤ X t}`, whose `ν`-measure is small.
  obtain ⟨δ, hδ, h⟩ := hμν.exists_pos_measure_lt_of_measure_lt hε.ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hδ.ne' (measure_ne_top μ univ)
  refine ⟨n, fun t ↦ ?_⟩
  have hs : MeasurableSet[m t] {ω | (n : ℝ≥0) ≤ ‖(X t ω).toReal‖₊} :=
    (hXm t).ennreal_toReal.stronglyMeasurable.nnNorm.measurable measurableSet_Ici
  rw [hnorm t hs]
  refine (h _ (lt_of_not_ge fun hle ↦ hn.not_ge ?_)).le
  calc (n : ℝ≥0∞) * δ ≤ n * ν {ω | (n : ℝ≥0∞) ≤ X t ω} := by
        gcongr
        refine hle.trans (measure_mono fun ω hω ↦ (ENNReal.coe_le_coe.2 hω).trans ?_)
        rw [← eNorm_eq_nnNorm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ ≤ μ univ := (mul_meas_ge_le_lintegral (hXm' t) _).trans_eq (hint t)

end MeasureTheory
