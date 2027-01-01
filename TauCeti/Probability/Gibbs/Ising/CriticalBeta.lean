/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Probability.Gibbs.Ising.OneDimension
import TauCeti.Probability.Gibbs.Ising.ZeroField

/-!
# The critical inverse temperature of the Ising model

The critical inverse temperature `β_c(d)` of the Ising model on `ℤ^d` without external field is the
supremum in `[0, ∞]` of the inverse temperatures `β ≥ 0` at which the model has exactly one Gibbs
measure. Above `β_c(d)` the Gibbs measure is never unique. The definition alone does not say that it
is unique at every `β < β_c(d)`; that is a consequence of the monotonicity of the spontaneous
magnetization in `β`, which is not proved here.

Dobrushin's condition for the model without field, `d tanh (2 β) < 1`, holds for all sufficiently
small `β > 0`, so `β_c(d)` is positive in every dimension. For `d ≥ 2` it gives the explicit lower
bound `β_c(d) ≥ artanh (1 / d) / 2`, which is `log 3 / 4 = 0.2746…` for `d = 2`.
In dimension one, and in the degenerate dimension zero, where the model
has a single spin, the Gibbs measure is unique at every `β`, so the critical inverse temperature
is infinite.

## Main definitions

* `TauCeti.isingCriticalBeta d`: the critical inverse temperature in dimension `d`, in `ℝ≥0∞`.

## Main results

* `TauCeti.ofReal_le_isingCriticalBeta`, `TauCeti.not_existsUnique_isIsingGibbs`,
  `TauCeti.isingCriticalBeta_le_iff`: the defining property of the supremum.
* `LE.le.le_isingCriticalBeta_of_tanh_two_mul`: `β ≤ β_c(d)` if `d tanh (2 β) ≤ 1`; and
  `TauCeti.le_isingCriticalBeta`: the same under the stronger condition `2 d tanh β < 1`.
* `Nat.ofReal_artanh_inv_div_two_le_isingCriticalBeta`: `β_c(d) ≥ artanh (1 / d) / 2`, and
  `TauCeti.ofReal_log_three_div_four_le_isingCriticalBeta_two`: `β_c(2) ≥ log 3 / 4`.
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

/-- **The high-temperature lower bound.** If `d tanh (2 β) ≤ 1`, then `β ≤ β_c(d)`.
The bound includes the endpoint `d tanh (2 β) = 1`. -/
theorem _root_.LE.le.le_isingCriticalBeta_of_tanh_two_mul (h : d * Real.tanh (2 * β) ≤ 1) :
    ENNReal.ofReal β ≤ isingCriticalBeta d := by
  refine le_of_tendsto (x := nhdsWithin β (Set.Iio β))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain hb₀ | hb₀ := le_total 0 b
  · refine ofReal_le_isingCriticalBeta (LT.lt.existsUnique_isIsingGibbs_zero_of_tanh ?_)
    rw [abs_of_nonneg hb₀]
    obtain rfl | hd := Nat.eq_zero_or_pos d
    · simp
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (Real.tanh_lt_tanh_iff.2 (mul_lt_mul_of_pos_left (Set.mem_Iio.1 hb) two_pos))
      (Nat.cast_pos.2 hd)) h
  · simp [ENNReal.ofReal_of_nonpos hb₀]

/-- **The weaker lower bound.** If `2 d tanh β < 1`, then `β ≤ β_c(d)`.
For `β ≥ 0` this hypothesis is stronger than that of
`LE.le.le_isingCriticalBeta_of_tanh_two_mul`. -/
theorem le_isingCriticalBeta (h : 2 * d * Real.tanh β < 1) :
    ENNReal.ofReal β ≤ isingCriticalBeta d := by
  obtain hβ | hβ := le_total 0 β
  · refine LE.le.le_isingCriticalBeta_of_tanh_two_mul (le_trans ?_ h.le)
    calc d * Real.tanh (2 * β) ≤ d * (2 * Real.tanh β) := by
          gcongr
          exact Real.tanh_two_mul_le hβ
      _ = 2 * d * Real.tanh β := by ring
  · simp [ENNReal.ofReal_of_nonpos hβ]

variable (d) in
/-- The critical inverse temperature is positive in every dimension. -/
theorem isingCriticalBeta_pos : 0 < isingCriticalBeta d := by
  -- The lower bound applies at `β = 1 / (2 d + 1)`, since `tanh β ≤ β`.
  have hβ : (0 : ℝ) < (2 * d + 1 : ℝ)⁻¹ := by positivity
  refine (ENNReal.ofReal_pos.2 hβ).trans_le (le_isingCriticalBeta ?_)
  have htanh := Real.tanh_le_self hβ.le
  calc 2 * d * Real.tanh (2 * d + 1 : ℝ)⁻¹ ≤ 2 * d * (2 * d + 1 : ℝ)⁻¹ := by gcongr
    _ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact lt_add_one _

variable (d) in
/-- **A lower bound for the critical inverse temperature**: `β_c(d) ≥ artanh (1 / d) / 2`. For
`d ≤ 1` the right side is `0`, by the conventions `1 / 0 = 0` and `artanh 1 = 0`. -/
theorem _root_.Nat.ofReal_artanh_inv_div_two_le_isingCriticalBeta :
    ENNReal.ofReal (Real.artanh (d : ℝ)⁻¹ / 2) ≤ isingCriticalBeta d := by
  refine LE.le.le_isingCriticalBeta_of_tanh_two_mul ?_
  rw [mul_div_cancel₀ _ two_ne_zero]
  obtain rfl | rfl | hd : d = 0 ∨ d = 1 ∨ 1 < d := by omega
  · simp
  · simpa using (Real.tanh_lt_one (Real.artanh (1 : ℝ))).le
  · have hd' : (1 : ℝ) < d := Nat.one_lt_cast.2 hd
    have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd'
    have hmem : (d : ℝ)⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨(neg_one_lt_zero).trans (inv_pos.2 hd0), inv_lt_one_of_one_lt₀ hd'⟩
    rw [Real.tanh_artanh hmem, mul_inv_cancel₀ hd0.ne']

/-- **Two dimensions**: `β_c(2) ≥ log 3 / 4 = 0.2746…`. -/
theorem ofReal_log_three_div_four_le_isingCriticalBeta_two :
    ENNReal.ofReal (Real.log 3 / 4) ≤ isingCriticalBeta 2 := by
  convert Nat.ofReal_artanh_inv_div_two_le_isingCriticalBeta 2 using 2
  rw [Real.artanh_eq_half_log (by norm_num)]
  norm_num
  ring

/-- If the zero-field Gibbs measure is unique at every `β ≥ 0`, then `β_c(d) = ∞`. -/
private theorem isingCriticalBeta_eq_top (h : ∀ β : ℝ, 0 ≤ β → ∃! ν, IsIsingGibbs d β 0 ν) :
    isingCriticalBeta d = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    simpa using ofReal_le_isingCriticalBeta (h r r.coe_nonneg)

/-- In dimension zero, where the model has a single spin, the critical inverse temperature is
infinite. -/
@[simp]
theorem isingCriticalBeta_zero : isingCriticalBeta 0 = ∞ :=
  isingCriticalBeta_eq_top fun β _ ↦ LT.lt.existsUnique_isIsingGibbs_zero_of_tanh (by simp)

/-- **No phase transition in one dimension**: the critical inverse temperature is infinite. -/
@[simp]
theorem isingCriticalBeta_one : isingCriticalBeta 1 = ∞ :=
  isingCriticalBeta_eq_top fun β _ ↦ existsUnique_isIsingGibbs_one β 0

end TauCeti
