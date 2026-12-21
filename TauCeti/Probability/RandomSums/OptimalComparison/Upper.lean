/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.SupremumComparison
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Analysis.Normed.Module.RademacherSum.ComplexSignHull
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Support

/-!
# Necessary upper multipliers for circular coefficients versus signs

If the `p`-moment of a sum with circular scalar coefficients is at most `K` times its real-sign
moment in every complex Banach space, then `K ≥ (π / 2) ‖Z‖∞`. It suffices to test finite complex
supremum-norm spaces, and every positive finite exponent is allowed. In particular, unbounded
circular laws admit no finite universal upper multiplier.

The tests put roots of unity on disjoint blocks of coordinates. Independent maxima recover the
essential supremum, while every signed root-of-unity sum is bounded by `2n / π + 2π`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (rademacherMeasure)
open scoped ENNReal NNReal Topology Real ComplexConjugate

namespace MeasureTheory.Measure

/-- A circular scalar law can satisfy a universal upper comparison with real signs only with
multiplier at least `(π / 2) ‖Z‖∞`. Finite complex supremum-norm spaces already force the bound,
including for unbounded laws and positive moment exponents below one. -/
theorem pi_div_two_mul_eLpNorm_top_le_of_forall_pi (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hν : TauCeti.SymmetricLaw ℂ id ν) {p : ℝ} (hp : 0 < p) {K : ℝ≥0}
    (h : ∀ (m n : ℕ) (x : Fin n → Fin m → ℂ),
      ν.lawNorm (.ofReal p) x ≤ K * rademacherMeasure.lawNorm (.ofReal p) x) :
    ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν ≤ K := by
  have hrot {a : ℂ} (ha : a ∈ ν.support) (u : ℂ) (hu : ‖u‖ = 1) : u * a ∈ ν.support := by
    have hmap : ν.map (fun z ↦ u * z) = ν := by
      simpa only [smul_eq_mul, id_eq, Measure.map_id] using
        ((TauCeti.symmetricLaw_iff.mp hν) u hu).map_eq
    simpa only [hmap] using mem_support_map_of_continuousAt
      (measurable_const_mul u).aemeasurable (continuous_const.mul continuous_id).continuousAt ha
  have hbound (a : ℂ) (ha : a ∈ ν.support) (n : ℕ) :
      (n : ℝ) * ‖a‖ ≤ K * (2 * n / π + 2 * π) := by
    let c : Fin n → ℂ := fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I)
    let B := NNReal.mk (2 * n / π + 2 * π) (by positivity)
    have hb := ν.lawNorm_top_le_mul_of_forall_pi hp h c (B := B)
      TauCeti.norm_sum_units_smul_exp_le
    have hz : (fun j ↦ conj (c j) * a) ∈ (Measure.pi fun _ : Fin n ↦ ν).support := by
      rw [support_pi]
      exact fun j _ ↦ hrot ha _ (by
        rw [Complex.norm_conj]
        exact Complex.norm_exp_ofReal_mul_I _)
    have hv : (∑ j, (conj (c j) * a) • c j) = (n : ℂ) * a := by
      simp only [smul_eq_mul, mul_right_comm (conj _) a, Complex.conj_mul', c,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlow : ENNReal.ofReal ((n : ℝ) * ‖a‖) ≤ ν.lawNorm ∞ c := by
      rw [lawNorm_def, eLpNorm_exponent_top
        (by fun_prop : Continuous (fun z : Fin n → ℂ ↦ ∑ j, z j • c j)).aestronglyMeasurable,
        eLpNormEssSup_eq_essSup_eNorm]
      have hf : Continuous (fun z : Fin n → ℂ ↦ ‖∑ j, z j • c j‖ₑ) := by fun_prop
      have ht := TauCeti.le_essSup_of_lowerSemicontinuousAt (hf.lowerSemicontinuous _) hz
      simpa only [hv, ← ofReal_norm, norm_mul, Complex.norm_natCast] using ht
    have hb' : ENNReal.ofReal ((n : ℝ) * ‖a‖) ≤ (K * B : ℝ≥0) := by
      simpa only [ENNReal.coe_mul] using hlow.trans hb
    have hre := ENNReal.ofReal_le_coe.mp hb'
    simpa only [NNReal.coe_mul, B, NNReal.coe_mk] using hre
  have hs (a : ℂ) (ha : a ∈ ν.support) : π / 2 * ‖a‖ ≤ K := by
    have hn (n : ℕ) (hn : 0 < n) : ‖a‖ ≤ K * (2 / π + 2 * π / n) := by
      have hfactor : 2 * (n : ℝ) / π + 2 * π = n * (2 / π + 2 * π / n) := by
        field_simp
      have hh := hbound a ha n
      rw [hfactor] at hh
      nlinarith [(Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
    have hlim := ge_of_tendsto
      ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * π))).const_mul
        (K : ℝ)) (eventually_gt_atTop 0 |>.mono hn)
    rw [add_zero, ← mul_div_assoc, le_div_iff₀ Real.pi_pos] at hlim
    nlinarith
  simp only [eLpNorm_exponent_top aestronglyMeasurable_id, eLpNormEssSup_eq_essSup_eNorm, id_eq]
  rw [TauCeti.essSup_eq_iSup_support _ continuous_eNorm.lowerSemicontinuous support_mem_ae]
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun a ha ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_coe.mpr (hs a ha)

end MeasureTheory.Measure
