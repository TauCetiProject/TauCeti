/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Probability.Ergodic.MixingCylinder

import TauCeti.Dynamics.Ergodic.IsomorphicModNull

/-!
# Worked examples: Rokhlin exactness and strong mixing sharpness

Checks and sharpness counterexamples for `TauCeti.IsExact` and `TauCeti.IsMixingOfOrder`:

* **Dirac point mass:** the identity on `Measure.dirac ()` is exact, mixing of every order
  (including order `1`, strong mixing), and ergodic.
* **The swap on a fair bit:** `Bool.not` on `TauCeti.MeasureEntropyExamples.fairBit` is ergodic
  (by scaling `TauCeti.ergodic_not_count`), yet neither mixing of order `1` nor exact; the identity
  on `fairBit` is likewise not exact.
* **Sharpness of `[IsZeroOrProbabilityMeasure μ]` in `TauCeti.IsExact.isMixingOfOrder`:**
  `id` on `2 • Measure.dirac ()` is exact, yet not mixing of order `1`.
* **Sharpness of `[IsFiniteMeasure μ]` in `TauCeti.IsMixingOfOrder.ergodic`:**
  on `∞ • δ_false + ∞ • δ_true`, `id` is vacuously mixing of order `1`, yet not ergodic.
-/

public section

open Filter MeasureTheory Set TauCeti TauCeti.MeasureEntropyExamples
open scoped ENNReal

namespace TauCeti.Examples.Mixing

/-- Check: the identity on a Dirac probability measure is exact, mixing of every order, and
ergodic. -/
theorem isExact_and_isMixingOfOrder_and_ergodic_id_dirac (k : ℕ) :
    IsExact (id : Unit → Unit) (Measure.dirac ()) ∧
      IsMixingOfOrder (id : Unit → Unit) (Measure.dirac ()) k ∧
      Ergodic (id : Unit → Unit) (Measure.dirac ()) :=
  have h := isExact_id_dirac ()
  ⟨h, h.isMixingOfOrder k, (h.isMixingOfOrder 1).ergodic⟩

/-- No measurable equivalence of `Bool` is exact for the fair bit measure. -/
theorem not_isExact_fairBit (e : Bool ≃ᵐ Bool) : ¬ IsExact e fairBit :=
  not_isExact_of_measurableEquiv e (measurableSet_singleton false) (by simp) (by simp)

/-- Check: the swap `Bool.not` on the fair bit is ergodic, yet neither mixing of order `1` nor
exact (and `id` on `fairBit` is likewise not exact). -/
theorem ergodic_and_not_mixing_and_not_exact_bool_not_fairBit :
    Ergodic Bool.not fairBit ∧ ¬ IsMixingOfOrder Bool.not fairBit 1 ∧
      ¬ IsExact Bool.not fairBit ∧ ¬ IsExact (id : Bool → Bool) fairBit := by
  refine ⟨ergodic_not_count.smul_measure _, fun hmix ↦ ?_,
    not_isExact_fairBit ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩,
      measurable_of_countable _, measurable_of_countable _⟩,
    not_isExact_fairBit (MeasurableEquiv.refl Bool)⟩
  have hiter (k : ℕ) : Bool.not^[2 * k] = id := by
    rw [Function.iterate_mul, show Bool.not^[2] = id from funext Bool.not_not, Function.iterate_id]
  have hsub := ((isMixingOfOrder_one_iff_tendsto.mp hmix).right (measurableSet_singleton false)
    (measurableSet_singleton false)).comp
    (tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun _ _ ↦ by omega⟩ : Tendsto (2 * ·) atTop atTop)
  simp only [Function.comp_def, hiter, preimage_id, inter_self, fairBit_real_singleton] at hsub
  have heq := tendsto_nhds_unique hsub tendsto_const_nhds
  norm_num at heq

/-- Sharpness of `[IsZeroOrProbabilityMeasure μ]` in `TauCeti.IsExact.isMixingOfOrder`: `id` on
`2 • Measure.dirac ()` is exact, yet not mixing of order `1`. -/
theorem isExact_and_not_isMixingOfOrder_one_two_smul_dirac :
    IsExact (id : Unit → Unit) ((2 : ℝ≥0∞) • Measure.dirac ()) ∧
      ¬ IsMixingOfOrder (id : Unit → Unit) ((2 : ℝ≥0∞) • Measure.dirac ()) 1 := by
  refine ⟨⟨MeasurePreserving.id _, fun A _ ↦ ?_⟩, fun hmix ↦ ?_⟩
  · by_cases h : () ∈ A
    · exact Or.inr (by rw [show A = univ by ext ⟨⟩; simpa using h]; simp)
    · exact Or.inl (by rw [show A = ∅ by ext ⟨⟩; simpa using h]; simp)
  · have hlim := (isMixingOfOrder_one_iff_tendsto.mp hmix).right
      MeasurableSet.univ MeasurableSet.univ
    simp only [Function.iterate_id, preimage_id, inter_self, measureReal_def, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ ()), smul_eq_mul, mul_one, ENNReal.toReal_ofNat] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at heq

/-- Sharpness of `[IsFiniteMeasure μ]` in `TauCeti.IsMixingOfOrder.ergodic`: on
`∞ • δ_false + ∞ • δ_true`, the identity is vacuously mixing of order `1`, yet not ergodic. -/
theorem isMixingOfOrder_one_and_not_ergodic_top_smul_dirac :
    let μ : Measure Bool := (⊤ : ℝ≥0∞) • Measure.dirac false + (⊤ : ℝ≥0∞) • Measure.dirac true
    IsMixingOfOrder (id : Bool → Bool) μ 1 ∧ ¬ Ergodic (id : Bool → Bool) μ := by
  intro μ
  have hreal (s : Set Bool) : μ.real s = 0 := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have htop : μ s = ⊤ := eq_top_iff.mpr <| by
        cases b
        · exact le_trans (by simp [hb]) (le_add_right le_rfl)
        · exact le_trans (by simp [hb]) (le_add_left le_rfl)
      simp [measureReal_def, htop]
  refine ⟨isMixingOfOrder_one_iff_tendsto.mpr ⟨MeasurePreserving.id μ, fun _ _ _ _ ↦ by
    simp [hreal]⟩, fun herg ↦ ?_⟩
  simpa [μ, Measure.dirac_apply'] using herg.measure_self_or_compl_eq_zero
    (measurableSet_singleton false).nullMeasurableSet .rfl

end TauCeti.Examples.Mixing
