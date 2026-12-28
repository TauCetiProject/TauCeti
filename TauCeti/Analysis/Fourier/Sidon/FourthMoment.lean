/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AdditiveEnergy
public import TauCeti.Analysis.Fourier.Sidon.Comparison
public import TauCeti.Probability.Distributions.Steinhaus.FourthMoment

/-!
# A fourth-moment obstruction to Sidon comparison

With all coefficients equal to one, the fourth power of the polynomial norm counts
equal pair sums of frequencies. Independent phases count only the trivial matchings.
Thus the three frequencies `0, 1, 2` already require a comparison factor strictly
larger than one. More generally, Pisier's inequality bounds the additive energy
of every finite subset of a set with a harmonic Sidon bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.5, Theorem 6.5.5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal Combinatorics.Additive

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  {r : ι → Ω → Circle}

/-- When all coefficients are one, the fourth-moment comparison is a bound on the
number of equal pair sums. The two families may have different cardinalities. -/
theorem IndependentPhases.eLpNorm_sum_fourier_le_mul_iff_addEnergy_le {T : ℝ} [Fact (0 < T)]
    (hr : IndependentPhases μ r) (s : Finset ℤ) (C : ℝ≥0∞) :
    eLpNorm (fun t : AddCircle T ↦ ∑ i ∈ s, AddCircle.fourier i t) 4
        AddCircle.haarAddCircle ≤ C * eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ)) 4 μ ↔
      (E[s] : ℝ≥0∞) ≤ C ^ 4 * ((2 * Fintype.card ι ^ 2 - Fintype.card ι : ℕ) : ℝ≥0∞) := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 4 by norm_num)]
  simp only [ENNReal.rpow_ofNat]
  rw [s.eLpNorm_sum_fourier_pow_four, mul_pow, hr.eLpNorm_sum_pow_four]

/-- Every finite subset of a set with harmonic Sidon bound `C` has additive energy at
most `C⁴` times the number of trivial matchings. -/
theorem SidonBound.addEnergy_le {Λ : Set ℤ} {C : ℝ≥0} (h : SidonBound Λ C)
    {s : Finset ℤ} (hs : (s : Set ℤ) ⊆ Λ) :
    (E[s] : ℝ≥0∞) ≤ (C : ℝ≥0∞) ^ 4 * ((2 * #s ^ 2 - #s : ℕ) : ℝ≥0∞) := by
  have hr := independentPhases_addCircle (ι := s)
  have hc := h.eLpNorm_sum_fourier_smul_le (k := fun i : s ↦ (i : ℤ))
    Subtype.val_injective (fun i ↦ hs i.property) hr (ν := AddCircle.haarAddCircle)
    (fun _ ↦ (1 : ℂ)) (p := 4) (by norm_num)
  have hsum (t : UnitAddCircle) := sum_coe_sort s (fun i ↦ AddCircle.fourier i t)
  simp only [smul_eq_mul, mul_one, hsum] at hc
  simpa only [Fintype.card_coe] using
    (hr.eLpNorm_sum_fourier_le_mul_iff_addEnergy_le (T := 1) s C).mp hc

/-- For frequencies `0, 1, 2` and three independent phases the fourth moments are
`19` and `15`. Thus even this single polynomial requires a factor of at least
`(19 / 15)^(1 / 4)` in the polynomial side of Pisier's comparison. -/
theorem IndependentPhases.eLpNorm_sum_fourier_zero_one_two_le_iff
    (hr : IndependentPhases μ r) (hn : Fintype.card ι = 3) (C : ℝ≥0∞) :
    eLpNorm (fun t : UnitAddCircle ↦ ∑ i ∈ ({0, 1, 2} : Finset ℤ), AddCircle.fourier i t)
        4 AddCircle.haarAddCircle ≤ C * eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ)) 4 μ ↔
      (19 / 15 : ℝ≥0∞) ^ (4 : ℝ)⁻¹ ≤ C := by
  have hE : E[({0, 1, 2} : Finset ℤ)] = 19 := by decide
  rw [hr.eLpNorm_sum_fourier_le_mul_iff_addEnergy_le, hE, hn,
    ENNReal.rpow_inv_le_iff (by norm_num),
    ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)]
  norm_num [ENNReal.rpow_ofNat]

end TauCeti
