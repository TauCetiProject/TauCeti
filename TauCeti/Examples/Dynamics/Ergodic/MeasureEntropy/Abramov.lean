/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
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
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace TauCeti.Examples.Abramov

/-- The cyclic permutation `x ↦ x + 1` of three points. -/
def cyc : Fin 3 → Fin 3 :=
  Equiv.addRight 1

/-- The cyclic permutation preserves the uniform law. -/
theorem measurePreserving_cyc :
    MeasurePreserving cyc (uniformOn univ) (uniformOn univ) :=
  (Equiv.addRight (1 : Fin 3)).measurePreserving_uniformOn_univ .of_discrete

/-- The cyclic permutation has period `3`. -/
theorem iterate_three_cyc : cyc^[3] = id := by
  funext x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, cyc, id_eq]
  fin_cases x <;> rfl

/-- The point `0` returns to `{0}` at time `3`. -/
theorem positiveReturnTime_cyc_zero : positiveReturnTime cyc {0} 0 = 3 := by
  have h : positiveReturnTime cyc {0} 0 = (3 : ℕ) := by
    refine (positiveReturnTime_eq_coe_iff three_pos).mpr ⟨by rw [iterate_three_cyc]; rfl,
      fun i hi hi3 ↦ ?_⟩
    interval_cases i <;> decide
  exact_mod_cast h

/-- The induced map on `{0}` fixes `0`. -/
theorem inducedMap_cyc_zero : inducedMap cyc {0} 0 = 0 := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq (n := 3)
      (by exact_mod_cast positiveReturnTime_cyc_zero),
    iterate_three_cyc, id_eq]

/-- The uniform law restricted to `{0}` and normalized is the Dirac mass at `0`. -/
theorem inv_smul_restrict_singleton_eq_dirac :
    ((uniformOn univ : Measure (Fin 3)) {0})⁻¹ • (uniformOn univ : Measure (Fin 3)).restrict {0} =
      Measure.dirac 0 := by
  rw [Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel (by simp [uniformOn_univ]) (by simp [uniformOn_univ]), one_smul]

/-- **Abramov's formula, left side.** The induced map on `{0}` has entropy `0` for the
normalized restriction. -/
theorem measureEntropy_inducedMap_eq_zero :
    measureEntropy (((uniformOn univ : Measure (Fin 3)) {0})⁻¹ •
      (uniformOn univ : Measure (Fin 3)).restrict {0}) (inducedMap cyc {0}) = 0 := by
  rw [inv_smul_restrict_singleton_eq_dirac, measureEntropy_dirac]

/-- **Abramov's formula, right side.** The periodic map has entropy `0`, so
`h_μ(T) / μ A = 0`. -/
theorem measureEntropy_div_eq_zero :
    measureEntropy (uniformOn univ) cyc / (uniformOn univ : Measure (Fin 3)) {0} = 0 := by
  rw [measureEntropy_eq_zero_of_iterate_eq_id measurePreserving_cyc three_pos iterate_three_cyc,
    ENNReal.zero_div]

end TauCeti.Examples.Abramov
