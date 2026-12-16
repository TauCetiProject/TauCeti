/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Gibbs.Ising.HighTemperature
import TauCeti.Probability.Gibbs.Ising.OneDimension

/-!
# The critical inverse temperature of the Ising model

The critical inverse temperature `β_c(d)` of the Ising model on `ℤ^d` without external field is the
supremum in `[0, ∞]` of the inverse temperatures `β ≥ 0` at which the model has exactly one Gibbs
measure. Above `β_c(d)` the Gibbs measure is never unique. The definition alone does not say that it
is unique at every `β < β_c(d)`; that is a consequence of the monotonicity of the spontaneous
magnetization in `β`, which is not proved here.

Dobrushin's condition `2 d tanh β < 1` gives a lower bound for `β_c(d)`, which is therefore
positive in every dimension. In dimension one, and in the degenerate dimension zero, where the model
has a single spin, the Gibbs measure is unique at every `β`, so the critical inverse temperature
is infinite.

## Main definitions

* `TauCeti.isingCriticalBeta d`: the critical inverse temperature in dimension `d`, in `ℝ≥0∞`.

## Main results

* `TauCeti.ofReal_le_isingCriticalBeta`, `TauCeti.not_existsUnique_isIsingGibbs`,
  `TauCeti.isingCriticalBeta_le_iff`: the defining property of the supremum.
* `TauCeti.le_isingCriticalBeta`: `β ≤ β_c(d)` if `2 d tanh β < 1`.
* `TauCeti.isingCriticalBeta_pos`: `0 < β_c(d)`.
* `TauCeti.isingCriticalBeta_zero`, `TauCeti.isingCriticalBeta_one`: `β_c(0) = β_c(1) = ∞`.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Definition 3.32, p. 113, and Theorem 3.25, p. 110.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {d : ℕ} {β : ℝ}

variable (d) in
/-- The critical inverse temperature of the Ising model on `ℤ^d` at zero field: the supremum in
`[0, ∞]` of the `β ≥ 0` at which there is exactly one Gibbs probability measure. -/
noncomputable def isingCriticalBeta : ℝ≥0∞ :=
  ⨆ (β : ℝ) (_ : 0 ≤ β) (_ : ∃! ν, IsIsingGibbs d β 0 ν), ENNReal.ofReal β

variable (d) in
theorem isingCriticalBeta_def : isingCriticalBeta d =
    ⨆ (β : ℝ) (_ : 0 ≤ β) (_ : ∃! ν, IsIsingGibbs d β 0 ν), ENNReal.ofReal β :=
  (rfl)

/-- The critical inverse temperature is at most `b` if and only if every `β ≥ 0` at which the
zero-field Gibbs measure is unique is at most `b`. -/
theorem isingCriticalBeta_le_iff {b : ℝ≥0∞} : isingCriticalBeta d ≤ b ↔
    ∀ β : ℝ, 0 ≤ β → (∃! ν, IsIsingGibbs d β 0 ν) → ENNReal.ofReal β ≤ b := by
  simp only [isingCriticalBeta_def, iSup_le_iff]

/-- If the zero-field Ising model on `ℤ^d` has exactly one Gibbs measure at `β`, then
`β ≤ β_c(d)`. For `β < 0` the statement is trivial, since then `ENNReal.ofReal β = 0`. -/
theorem ofReal_le_isingCriticalBeta (h : ∃! ν, IsIsingGibbs d β 0 ν) :
    ENNReal.ofReal β ≤ isingCriticalBeta d := by
  obtain hβ | hβ := le_total 0 β
  · exact isingCriticalBeta_le_iff.1 le_rfl β hβ h
  · simp [ENNReal.ofReal_of_nonpos hβ]

/-- Above the critical inverse temperature the zero-field Gibbs measure is not unique. -/
theorem not_existsUnique_isIsingGibbs (h : isingCriticalBeta d < ENNReal.ofReal β) :
    ¬∃! ν, IsIsingGibbs d β 0 ν :=
  fun hν ↦ h.not_ge (ofReal_le_isingCriticalBeta hν)

/-- **The high-temperature lower bound.** If `2 d tanh β < 1`, then `β ≤ β_c(d)`. -/
theorem le_isingCriticalBeta (h : 2 * d * Real.tanh β < 1) :
    ENNReal.ofReal β ≤ isingCriticalBeta d := by
  obtain hβ | hβ := le_total 0 β
  · exact ofReal_le_isingCriticalBeta
      (existsUnique_isIsingGibbs_of_tanh 0 (by rwa [abs_of_nonneg hβ]))
  · simp [ENNReal.ofReal_of_nonpos hβ]

variable (d) in
/-- The critical inverse temperature is positive in every dimension. -/
theorem isingCriticalBeta_pos : 0 < isingCriticalBeta d := by
  -- The lower bound applies at `β = 1 / (2 d + 1)`, since `tanh β ≤ β`.
  have hβ : (0 : ℝ) < (2 * d + 1 : ℝ)⁻¹ := by positivity
  refine (ENNReal.ofReal_pos.2 hβ).trans_le (le_isingCriticalBeta ?_)
  have htanh : Real.tanh (2 * d + 1 : ℝ)⁻¹ ≤ (2 * d + 1 : ℝ)⁻¹ := by
    simpa [abs_of_pos hβ] using (le_abs_self _).trans (Real.abs_tanh_sub_tanh_le (2 * d + 1)⁻¹ 0)
  calc 2 * d * Real.tanh (2 * d + 1 : ℝ)⁻¹ ≤ 2 * d * (2 * d + 1 : ℝ)⁻¹ := by gcongr
    _ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact lt_add_one _

/-- If the zero-field Gibbs measure is unique at every `β ≥ 0`, then `β_c(d) = ∞`. -/
private theorem isingCriticalBeta_eq_top (h : ∀ β : ℝ, 0 ≤ β → ∃! ν, IsIsingGibbs d β 0 ν) :
    isingCriticalBeta d = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    simpa using ofReal_le_isingCriticalBeta (h r r.coe_nonneg)

/-- In dimension zero, where the model has a single spin, the critical inverse temperature is
infinite. -/
@[simp]
theorem isingCriticalBeta_zero : isingCriticalBeta 0 = ∞ :=
  isingCriticalBeta_eq_top fun β _ ↦ existsUnique_isIsingGibbs_of_tanh 0 (by simp)

/-- **No phase transition in one dimension**: the critical inverse temperature is infinite. -/
@[simp]
theorem isingCriticalBeta_one : isingCriticalBeta 1 = ∞ :=
  isingCriticalBeta_eq_top fun β _ ↦ existsUnique_isIsingGibbs_one β 0

end TauCeti
