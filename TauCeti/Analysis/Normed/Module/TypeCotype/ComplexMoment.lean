/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Two
public import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Changing moments of complex type and cotype constants

For uniform phases and standard circular Gaussians, finiteness of the optimal type or
cotype constant at a fixed sequence exponent is independent of the positive finite random
moment. Quantitatively, changing from moment `r` to moment `s` costs at most
`4 * kahaneConst b s * kahaneConst r b`, for any intermediate moment `b ≥ 1`.
The type estimate moves in the direction of the random norm comparison; the cotype estimate
moves in the reverse direction. Both estimates hold at each length and uniformly.

Consequently, on a nonzero complex normed space, type above two is impossible at every positive
finite random moment, and cotype with sequence exponent `0 < q < 2` is impossible at every
finite random moment, including zero. These specialize the law-independent moment-multiplier
obstructions in `TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Two`.
No completeness of the space is needed.

The complex comparisons and finiteness equivalences adapt the real-sign formalization in
`TauCeti.Analysis.Normed.Module.TypeCotype.Moment`.

The moment multipliers come from
`TauCeti.momentBound_of_isUnitLaw_or_isStandardGaussianLaw`: the phase comparison transfers
to circular Gaussians by the block central limit theorem.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.2 and 7.1, pp. 21–26 and 54–56.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {p q : ℝ≥0∞} {r s b : ℝ} {n : ℕ}

/-- Changing the random moment of a fixed-length complex phase or circular Gaussian type
constant costs at most the complex Kahane multiplier, with any intermediate moment `b ≥ 1`.
The sequence exponent is unchanged. -/
theorem typeAt_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hr : 0 < r) (hb : 1 ≤ b) :
    typeAt E ν p (.ofReal s) n ≤
      (4 * kahaneConst b s * kahaneConst r b : ℝ≥0) * typeAt E ν p (.ofReal r) n := by
  exact typeAt_le_mul_of_momentBound
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hr hb)

/-- Changing the random moment of a fixed-length complex phase or circular Gaussian cotype
constant costs the reverse complex Kahane multiplier. -/
theorem cotypeAt_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hr : 0 < r) (hb : 1 ≤ b) :
    cotypeAt E ν q (.ofReal r) n ≤
      (4 * kahaneConst b s * kahaneConst r b : ℝ≥0) * cotypeAt E ν q (.ofReal s) n := by
  have hK : (4 * kahaneConst b s * kahaneConst r b : ℝ≥0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (kahaneConst_ne_zero b s))
      (kahaneConst_ne_zero r b)
  exact cotypeAt_le_mul_of_momentBound hK
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hr hb)

/-- Uniform complex phase and circular Gaussian type constants admit the same moment
multiplier as their fixed-length counterparts. -/
theorem tau_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hr : 0 < r) (hb : 1 ≤ b) :
    tau E ν p (.ofReal s) ≤
      (4 * kahaneConst b s * kahaneConst r b : ℝ≥0) * tau E ν p (.ofReal r) := by
  exact tau_le_mul_of_momentBound
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hr hb)

/-- Uniform complex phase and circular Gaussian cotype constants admit the reverse moment
multiplier, without changing the sequence exponent. -/
theorem cot_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hr : 0 < r) (hb : 1 ≤ b) :
    cot E ν q (.ofReal r) ≤
      (4 * kahaneConst b s * kahaneConst r b : ℝ≥0) * cot E ν q (.ofReal s) := by
  have hK : (4 * kahaneConst b s * kahaneConst r b : ℝ≥0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (kahaneConst_ne_zero b s))
      (kahaneConst_ne_zero r b)
  exact cot_le_mul_of_momentBound hK
    (momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hr hb)

/-- Finiteness of complex phase or circular Gaussian type at a fixed sequence exponent
is independent of the positive finite random moment, including moments below one. -/
theorem tau_lt_top_iff_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hr : 0 < r) (hs : 0 < s) :
    tau E ν p (.ofReal r) < ∞ ↔ tau E ν p (.ofReal s) < ∞ := by
  constructor <;> intro h
  · exact (tau_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
      hν hr (b := 1) le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · exact (tau_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
      hν hs (b := 1) le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)

/-- Finiteness of complex phase or circular Gaussian cotype at a fixed sequence exponent
is independent of the positive finite random moment, including moments below one. -/
theorem cot_lt_top_iff_of_isUnitLaw_or_isStandardGaussianLaw
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hr : 0 < r) (hs : 0 < s) :
    cot E ν q (.ofReal r) < ∞ ↔ cot E ν q (.ofReal s) < ∞ := by
  constructor <;> intro h
  · exact (cot_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
      hν hs (b := 1) le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)
  · exact (cot_le_four_mul_kahaneConst_mul_of_isUnitLaw_or_isStandardGaussianLaw
      hν hr (b := 1) le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h)

/-- On a nonzero complex normed space, phase and circular Gaussian type constants are
infinite above sequence exponent two at every positive finite random moment. -/
theorem tau_eq_top_of_two_lt_of_isUnitLaw_or_isStandardGaussianLaw [Nontrivial E]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hp : 2 < p) (hs : 0 < s) :
    tau E ν p (.ofReal s) = ∞ := by
  have hm : MemLp id 2 ν := hν.elim (fun h ↦ h.memLp_id 2)
    (fun h ↦ h.memLp_id ENNReal.ofNat_ne_top)
  have hmean : ∫ z, z ∂ν = 0 := hν.elim (fun h ↦ h.integral_id) (fun h ↦ h.integral_id)
  have hnorm : eLpNorm id 2 ν = 1 := by
    rcases hν with h | h
    · exact h.eLpNorm_id two_ne_zero
    · rw [hm.eLpNorm_two_eq_ofReal_sqrt_integral]
      simp only [id_eq, h.integral_norm_sq, Real.sqrt_one, ENNReal.ofReal_one]
  apply tau_eq_top_of_two_lt_of_momentBound hm hmean (by simp [hnorm]) hp
  simpa only [ENNReal.ofReal_ofNat] using
    momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := E) hν hs (q := 2) (s := 1) le_rfl

/-- On a nonzero complex normed space, phase and circular Gaussian cotype constants are
infinite for sequence exponents `0 < q < 2` at every finite random moment, including zero. -/
theorem cot_eq_top_of_lt_two_of_isUnitLaw_or_isStandardGaussianLaw [Nontrivial E]
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hq : q ≠ 0) (hq₂ : q < 2) :
    cot E ν q (.ofReal s) = ∞ := by
  have hm : MemLp id 2 ν := hν.elim (fun h ↦ h.memLp_id 2)
    (fun h ↦ h.memLp_id ENNReal.ofNat_ne_top)
  have hmean : ∫ z, z ∂ν = 0 := hν.elim (fun h ↦ h.integral_id) (fun h ↦ h.integral_id)
  apply cot_eq_top_of_lt_two_of_momentBound hm hmean hq hq₂
  simpa only [ENNReal.ofReal_ofNat] using
    momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := E) hν (p := 2) (q := s)
      two_pos (s := 1) le_rfl

end TauCeti.TypeCotype
