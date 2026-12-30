/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.MeanProjection
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Symmetric
import TauCeti.Probability.RandomSums.Norm.Universe
import TauCeti.Probability.RandomSums.SignCube

/-!
# Optimal lower comparison of circular coefficients with real signs

At each finite exponent `p ≥ 1`, a nonnegative multiplier `c` satisfies
`c ‖∑ εᵢ xᵢ‖ₚ ≤ ‖∑ Zᵢ xᵢ‖ₚ` for every finite tuple in every complex normed space if and only if
`c ≤ (2 / π) E ‖Z‖`. Here the `εᵢ` are independent uniform real signs, and the `Zᵢ` are
independent copies of a rotation-invariant complex random variable with a finite `p`-th moment.
Thus the best lower multiplier is independent of the exponent, and the bound includes
equality, zero laws and incomplete vector spaces.

The sufficient comparison combines the first-absolute-moment bound for symmetric laws
with the phase/sign comparison. It also holds at the essential supremum.
The coordinate-sign families in complex supremum-norm spaces force the converse for
finite exponents through their limiting mean absolute real projection.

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

/-- For a rotation-invariant complex law, any multiplier up to `(2 / π) E ‖Z‖` gives
a lower comparison with real signs at every exponent `1 ≤ p ≤ ∞`. -/
theorem mul_lawNorm_rademacherMeasure_le (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hs : TauCeti.SymmetricLaw ℂ id ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ (2 / π) * ∫ z, ‖z‖ ∂ν)
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] (x : ι → E) :
    c * rademacherMeasure.lawNorm p x ≤ ν.lawNorm p x := by
  have hmean : (c : ℝ≥0∞) * ENNReal.ofReal (π / 2) ≤ eLpNorm id 1 ν := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
      eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_id]
    rw [← inv_div, le_inv_mul_iff₀' (by positivity)] at hc
    refine (ENNReal.ofReal_le_ofReal hc).trans ?_
    simpa only [id_eq, ofReal_norm] using
      (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal (μ := ν) (f := fun z ↦ ‖z‖))
  calc
    _ ≤ (c : ℝ≥0∞) * (ENNReal.ofReal (π / 2) * phaseLaw.lawNorm p x) :=
      mul_le_mul' le_rfl (lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hp x)
    _ ≤ eLpNorm id 1 ν * phaseLaw.lawNorm p x := by rw [← mul_assoc]; gcongr
    _ ≤ ν.lawNorm p x := eLpNorm_one_mul_lawNorm_le isUnitLaw_phaseLaw hs hp x

/-- **Optimal lower comparison with real signs.** At any finite moment exponent at least
one, `c` times the `Lᵖ` norm of the real-sign sum is at most the `Lᵖ` norm of the sum with
coefficient law `ν`, for every finite tuple in every complex normed space, exactly when
`c` is at most `(2 / π)` times the mean modulus of the circular coefficient law. -/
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
        (c : ℝ≥0∞) * rademacherMeasure.lawNorm p x ≤ ν.lawNorm p x :=
      rademacherMeasure.lawNorm_rel_of_forall ν (R := fun a b ↦ (c : ℝ≥0∞) * a ≤ b) h x
    have h := TauCeti.le_integral_abs_re_of_forall_rademacherMoment_le_lawNorm
      (q := p.toReal) (by exact_mod_cast ENNReal.toReal_mono hpf hp)
      (by simpa only [ENNReal.ofReal_toReal hpf] using hν) hs (C := c) fun n x ↦ by
        simpa [← lawNorm_rademacherMeasure (ENNReal.toReal_pos (by positivity) hpf),
          ENNReal.ofReal_toReal hpf] using htest n x
    rwa [hmean] at h
  · exact fun hc E _ _ n x ↦ ν.mul_lawNorm_rademacherMeasure_le hs hp hc x

end MeasureTheory.Measure
