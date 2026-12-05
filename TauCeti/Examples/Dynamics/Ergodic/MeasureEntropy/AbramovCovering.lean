/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.FixedPointMixture

/-!
# Abramov's formula for induced maps needs the covering hypothesis

Abramov's formula for induced maps says that for a probability-preserving `T` and a measurable
`A` with `μ A > 0` whose forward saturation `⋃ n, T^[n] ⁻¹' A` has full measure, the entropy of
`TauCeti.inducedMap T A` for the normalized restriction `(μ A)⁻¹ • μ.restrict A` is
`h_μ(T) / μ A`.

Take the disjoint union of a fixed point of mass `1 / 2` and the one-sided fair shift with mass
`1 / 2`, realized as `TauCeti.MeasureEntropyExamples.fixedPointMixture` inside the full shift on
`ℕ → Bool`, whose all-`false` path `allFalse` is the fixed point, and take `A = {allFalse}`.

* The fair Bernoulli law has no mass at `allFalse`
  (`TauCeti.Examples.AbramovCovering.fairBernoulli_singleton_allFalse`), nor on the paths that
  eventually reach it, so the forward saturation of `A` has measure `1 / 2`, not `1`
  (`TauCeti.Examples.AbramovCovering.fixedPointMixture_iUnion_preimage_iterate`).
* The induced map fixes `allFalse`
  (`TauCeti.Examples.AbramovCovering.inducedMap_shift_allFalse`), and the normalized restriction
  is the Dirac mass at `allFalse`, so the induced system has entropy `0`
  (`TauCeti.Examples.AbramovCovering.measureEntropy_inducedMap_eq_zero`).
* The mixture has entropy `(log 2) / 2`, so `h_μ(T) / μ A = log 2`
  (`TauCeti.Examples.AbramovCovering.measureEntropy_div_eq_log_two`).

So the two sides differ (`TauCeti.Examples.AbramovCovering.measureEntropy_inducedMap_ne_div`):
the formula needs the covering hypothesis.
-/

public section

open MeasureTheory Real Set TauCeti TauCeti.Probability TauCeti.MeasureEntropyExamples
open scoped ENNReal

namespace TauCeti.Examples.AbramovCovering

/-- The fair Bernoulli law has no mass at the all-`false` path: it lies in the cylinder of paths
starting with `n` copies of `false`, of mass `2⁻¹ ^ n`. -/
theorem fairBernoulli_singleton_allFalse : fairBernoulli {allFalse} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))) fun n ↦ ?_) bot_le
  have hsub : ({allFalse} : Set (ℕ → Bool)) ⊆
      Set.pi (Finset.range n : Set ℕ) fun _ ↦ {false} := by
    rintro x rfl i -
    exact mem_singleton_iff.2 (allFalse_apply i)
  calc fairBernoulli {allFalse}
      ≤ fairBernoulli (Set.pi (Finset.range n : Set ℕ) fun _ ↦ {false}) := measure_mono hsub
    _ = 2⁻¹ ^ n := by
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ fairBit) (s := Finset.range n)
        fun _ _ ↦ measurableSet_singleton _]
      simp

/-- The fair Bernoulli law gives no mass to the paths that eventually reach `allFalse`. -/
theorem fairBernoulli_iUnion_preimage_iterate :
    fairBernoulli (⋃ n, (shift Bool)^[n] ⁻¹' {allFalse}) = 0 :=
  measure_iUnion_null fun n ↦ by
    rw [(measurePreserving_shift_fairBernoulli.iterate n).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet, fairBernoulli_singleton_allFalse]

/-- The fixed point has mass `1 / 2` under the mixture. -/
theorem fixedPointMixture_singleton : fixedPointMixture {allFalse} = 2⁻¹ := by
  rw [fixedPointMixture_def, add_apply, smul_apply, smul_apply,
    fairBernoulli_singleton_allFalse, Measure.dirac_apply_of_mem (mem_singleton _)]
  simp

/-- **The covering hypothesis fails.** The forward saturation `⋃ n, T^[n] ⁻¹' {allFalse}` has
mass `1 / 2` under the mixture. -/
theorem fixedPointMixture_iUnion_preimage_iterate :
    fixedPointMixture (⋃ n, (shift Bool)^[n] ⁻¹' {allFalse}) = 2⁻¹ := by
  have hmem : allFalse ∈ ⋃ n, (shift Bool)^[n] ⁻¹' {allFalse} :=
    mem_iUnion.2 ⟨0, rfl⟩
  rw [fixedPointMixture_def, add_apply, smul_apply, smul_apply,
    fairBernoulli_iUnion_preimage_iterate, Measure.dirac_apply_of_mem hmem]
  simp

/-- The forward saturation of `{allFalse}` does not have full measure. -/
theorem fixedPointMixture_iUnion_preimage_iterate_ne_one :
    fixedPointMixture (⋃ n, (shift Bool)^[n] ⁻¹' {allFalse}) ≠ 1 := by
  rw [fixedPointMixture_iUnion_preimage_iterate]
  exact (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)).ne

/-- The fixed point `allFalse` returns to `{allFalse}` at time `1`. -/
theorem positiveReturnTime_shift_allFalse :
    positiveReturnTime (shift Bool) {allFalse} allFalse = 1 := by
  have h : positiveReturnTime (shift Bool) {allFalse} allFalse = (1 : ℕ) :=
    (positiveReturnTime_eq_coe_iff one_pos).2 ⟨by simp, fun i hi hi1 ↦ by omega⟩
  exact_mod_cast h

/-- The induced map on `{allFalse}` fixes `allFalse`. -/
theorem inducedMap_shift_allFalse : inducedMap (shift Bool) {allFalse} allFalse = allFalse := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq (n := 1)
    (by exact_mod_cast positiveReturnTime_shift_allFalse)]
  simp

/-- The mixture restricted to `{allFalse}` and normalized is the Dirac mass at `allFalse`. -/
theorem inv_smul_restrict_singleton_eq_dirac :
    (fixedPointMixture {allFalse})⁻¹ • fixedPointMixture.restrict {allFalse} =
      Measure.dirac allFalse := by
  rw [Measure.restrict_singleton, smul_smul, ENNReal.inv_mul_cancel
    (by simp [fixedPointMixture_singleton]) (by simp [fixedPointMixture_singleton]), one_smul]

/-- **Abramov's formula, left side.** The induced map on `{allFalse}` has entropy `0` for the
normalized restriction. -/
theorem measureEntropy_inducedMap_eq_zero :
    measureEntropy ((fixedPointMixture {allFalse})⁻¹ • fixedPointMixture.restrict {allFalse})
      (inducedMap (shift Bool) {allFalse}) = 0 := by
  rw [inv_smul_restrict_singleton_eq_dirac, measureEntropy_dirac]

/-- **Abramov's formula, right side.** `h_μ(T) / μ A = ((log 2) / 2) / (1 / 2) = log 2`. -/
theorem measureEntropy_div_eq_log_two :
    measureEntropy fixedPointMixture (shift Bool) / fixedPointMixture {allFalse} =
      ENNReal.ofReal (log 2) := by
  rw [measureEntropy_fixedPointMixture, fixedPointMixture_singleton, div_eq_mul_inv, inv_inv,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity [log_nonneg one_le_two]),
    div_mul_cancel₀ _ two_ne_zero]

/-- **Abramov's formula fails without the covering hypothesis.** For the fixed point `allFalse`
of the mixture, the induced system has entropy `0` while `h_μ(T) / μ A = log 2 > 0`. -/
theorem measureEntropy_inducedMap_ne_div :
    measureEntropy ((fixedPointMixture {allFalse})⁻¹ • fixedPointMixture.restrict {allFalse})
        (inducedMap (shift Bool) {allFalse}) ≠
      measureEntropy fixedPointMixture (shift Bool) / fixedPointMixture {allFalse} := by
  rw [measureEntropy_inducedMap_eq_zero, measureEntropy_div_eq_log_two, ne_comm, ne_eq,
    ENNReal.ofReal_eq_zero, not_le]
  exact log_pos one_lt_two

end TauCeti.Examples.AbramovCovering
