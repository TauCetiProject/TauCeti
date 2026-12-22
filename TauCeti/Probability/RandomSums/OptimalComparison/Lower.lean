/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.MeanProjection
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.Probability.RandomSums.SignCube

/-!
# Optimal lower comparison of circular coefficients with real signs

At each finite exponent `p ≥ 1`, a nonnegative multiplier `c` satisfies
`c Rₚ(x) ≤ ‖∑ Zᵢ xᵢ‖ₚ` for every finite tuple in every complex normed space if and only if
`c ≤ (2 / π) E ‖Z‖`. Here the `Zᵢ` are independent copies of a rotation-invariant complex
random variable with a finite `p`-th moment. Thus the best lower multiplier is independent
of the exponent, and the bound includes equality, zero laws and incomplete vector spaces.

The sufficient comparison combines the first-absolute-moment bound for symmetric laws
with the phase/sign comparison. The coordinate-sign families in complex supremum-norm
spaces force the converse through their limiting mean absolute real projection.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (phaseLaw rademacherMeasure)
open scoped ENNReal NNReal Real

universe u

namespace MeasureTheory.Measure

/-- **Optimal lower comparison with real signs.** At any finite moment exponent at least
one, a multiplier works for every finite tuple in every complex normed space exactly when
it is at most `(2 / π)` times the mean modulus of the circular coefficient law. -/
theorem forall_mul_lawNorm_rademacherMeasure_le_iff (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hs : TauCeti.SymmetricLaw ℂ id ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpf : p ≠ ∞)
    (hν : MemLp id p ν) (c : ℝ≥0) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (x : Fin n → E),
      c * rademacherMeasure.lawNorm p x ≤ ν.lawNorm p x) ↔
      (c : ℝ) ≤ (2 / π) * ∫ z, ‖z‖ ∂ν := by
  have hint : Integrable id ν := hν.integrable hp
  have hmean : ∫ z, |z.re| ∂ν = (2 / π) * ∫ z, ‖z‖ ∂ν := by
    simpa using hs.integral_abs_re_mul hint 1
  constructor
  · intro h
    have htest (n : ℕ) (x : Fin n → (Fin n → ℤˣ) → ℂ) :
        (c : ℝ≥0∞) * rademacherMeasure.lawNorm p x ≤ ν.lawNorm p x := by
      -- Lift the finite sign-cube spaces to the universe quantified in the statement.
      rw [← LinearIsometry.lawNorm_comp
          (LinearIsometryEquiv.ulift.{_, _, u} ℝ ((Fin n → ℤˣ) → ℂ)).symm.toLinearIsometry,
        ← LinearIsometry.lawNorm_comp
          (LinearIsometryEquiv.ulift.{_, _, u} ℂ ((Fin n → ℤˣ) → ℂ)).symm.toLinearIsometry]
      exact h _ n _
    have h := TauCeti.le_integral_abs_re_of_forall_rademacherMoment_le_lawNorm
      (q := p.toReal) (by exact_mod_cast ENNReal.toReal_mono hpf hp)
      (by simpa only [ENNReal.ofReal_toReal hpf] using hν) hs (C := c) fun n x ↦ by
        simpa [← lawNorm_rademacherMeasure (ENNReal.toReal_pos (by positivity) hpf),
          ENNReal.ofReal_toReal hpf] using htest n x
    rwa [hmean] at h
  · intro hc E _ _ n x
    have hcancel : ENNReal.ofReal ((2 / π) * ∫ z, ‖z‖ ∂ν) *
        ENNReal.ofReal (π / 2) = ENNReal.ofReal (∫ z, ‖z‖ ∂ν) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    calc
      (c : ℝ≥0∞) * rademacherMeasure.lawNorm p x ≤
          ENNReal.ofReal ((2 / π) * ∫ z, ‖z‖ ∂ν) * rademacherMeasure.lawNorm p x := by
        gcongr
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hc
      _ ≤ ENNReal.ofReal ((2 / π) * ∫ z, ‖z‖ ∂ν) *
          (ENNReal.ofReal (π / 2) * phaseLaw.lawNorm p x) := by
        gcongr
        exact lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hp x
      _ = ENNReal.ofReal (∫ z, ‖z‖ ∂ν) * phaseLaw.lawNorm p x := by
        rw [← mul_assoc, hcancel]
      _ ≤ ν.lawNorm p x := by
        simpa only [hint.eLpNorm_one_eq_ofReal_integral_norm, id_eq] using
          eLpNorm_one_mul_lawNorm_le isUnitLaw_phaseLaw hs hp x

end MeasureTheory.Measure
