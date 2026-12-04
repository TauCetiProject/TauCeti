/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Dynamics.Ergodic.InducedMap
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic

/-!
# Abramov's formula for induced maps: the periodic three-point system

Abramov's formula for induced maps says that for a probability-preserving `T` and a measurable
`A` with `μ A > 0` whose forward saturation has full measure, the entropy of
`TauCeti.inducedMap T A` for the normalized restriction `(μ A)⁻¹ • μ.restrict A` is
`h_μ(T) / μ A`.

For `T x = x + 1` on `Fin 3`, periodic on three equiprobable points, and `A = {0}`, both sides
are `0`: the point `0` returns to itself at time `3`, so the induced map fixes it, and the
normalized restriction is the Dirac mass at `0`, under which every map has entropy `0`
(`TauCeti.Examples.Abramov.measureEntropy_inducedMap_eq_zero`); and `T^[3] = id`, so
`h_μ(T) = 0` (`TauCeti.Examples.Abramov.measureEntropy_div_eq_zero`).

This is the first Check of ClassicalErgodicTheory §4.4 in the Tau Ceti roadmap.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.Examples.Abramov

/-- The uniform law on three points. -/
noncomputable abbrev unif : Measure (Fin 3) :=
  uniformOn univ

/-- The cyclic permutation `x ↦ x + 1` of three points. -/
def cyc (x : Fin 3) : Fin 3 :=
  x + 1

theorem unif_singleton (x : Fin 3) : unif {x} = 1 / 3 := by
  simp [unif, uniformOn_univ]

/-- The cyclic permutation preserves the uniform law. -/
theorem measurePreserving_cyc : MeasurePreserving cyc unif unif := by
  refine ⟨measurable_of_countable _, Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
    show cyc ⁻¹' {b} = {b - 1} by
      ext c
      simp only [mem_preimage, mem_singleton_iff, cyc]
      exact eq_sub_iff_add_eq.symm,
    unif_singleton, unif_singleton]

/-- The cyclic permutation has period `3`. -/
theorem iterate_three_cyc : cyc^[3] = id := by
  funext x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, cyc, id_eq]
  fin_cases x <;> rfl

/-- The point `0` returns to `{0}` at time `3`. -/
theorem positiveReturnTime_cyc_zero : positiveReturnTime cyc {0} 0 = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, positiveReturnTime_eq_coe_iff three_pos]
  refine ⟨by rw [iterate_three_cyc]; rfl, fun i hi hi3 ↦ ?_⟩
  interval_cases i <;> decide

/-- The induced map on `{0}` fixes `0`. -/
theorem inducedMap_cyc_zero : inducedMap cyc {0} 0 = 0 := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq positiveReturnTime_cyc_zero,
    iterate_three_cyc, id_eq]

/-- The normalized restriction of the uniform law to `{0}` is the Dirac mass at `0`. -/
theorem normalizedRestrict_eq_dirac :
    (unif {0})⁻¹ • unif.restrict {0} = Measure.dirac (0 : Fin 3) := by
  rw [Measure.restrict_singleton, unif_singleton, smul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

/-- **Check, left side.** The induced map on `{0}` has entropy `0` for the normalized
restriction. -/
theorem measureEntropy_inducedMap_eq_zero :
    measureEntropy ((unif {0})⁻¹ • unif.restrict {0}) (inducedMap cyc {0}) = 0 := by
  rw [normalizedRestrict_eq_dirac, measureEntropy_dirac]

/-- **Check, right side.** The periodic map has entropy `0`, so `h_μ(T) / μ A = 0`. -/
theorem measureEntropy_div_eq_zero : measureEntropy unif cyc / unif {0} = 0 := by
  rw [measureEntropy_eq_zero_of_iterate_eq_id measurePreserving_cyc three_pos iterate_three_cyc,
    ENNReal.zero_div]

end TauCeti.Examples.Abramov
