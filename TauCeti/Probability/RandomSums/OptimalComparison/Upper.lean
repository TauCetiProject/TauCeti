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

/-- Rotating a support point of a circular scalar law by a unit complex number stays in the
support. -/
private theorem mul_mem_support_of_symmetricLaw {ν : Measure ℂ}
    (hν : TauCeti.SymmetricLaw ℂ id ν) {a : ℂ} (ha : a ∈ ν.support) {u : ℂ} (hu : ‖u‖ = 1) :
    u * a ∈ ν.support := by
  have hmap : ν.map (fun z ↦ u * z) = ν := by
    simpa only [smul_eq_mul, id_eq, Measure.map_id] using
      ((TauCeti.symmetricLaw_iff.mp hν) u hu).map_eq
  simpa only [hmap] using mem_support_map_of_continuousAt
    (measurable_const_mul u).aemeasurable (continuous_const.mul continuous_id).continuousAt ha

/-- If `n t ≤ K (2n / π + 2π)` for every positive integer `n`, then `(π / 2) t ≤ K`. Divide by
`n` and let `n` tend to infinity. -/
private theorem pi_div_two_mul_le_of_forall_nat {t K : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) * t ≤ K * (2 * n / π + 2 * π)) : π / 2 * t ≤ K := by
  have hn (n : ℕ) (hn : 0 < n) : t ≤ K * (2 / π + 2 * π / n) := by
    have hfactor : 2 * (n : ℝ) / π + 2 * π = n * (2 / π + 2 * π / n) := by
      field_simp
    have hh := h n hn
    rw [hfactor] at hh
    nlinarith [(Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have hlim : t ≤ K * (2 / π + 0) := ge_of_tendsto
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * π))).const_mul K)
    (eventually_gt_atTop 0 |>.mono hn)
  have hK : K * (2 / π + 0) = 2 * K / π := by ring
  rw [hK, le_div_iff₀ Real.pi_pos] at hlim
  linarith

/-- A circular scalar law can satisfy a universal upper comparison with real signs only with
multiplier at least `(π / 2) ‖Z‖∞`. Finite complex supremum-norm spaces already force the bound,
including for unbounded laws and positive moment exponents below one. -/
theorem pi_div_two_mul_eLpNorm_top_le_of_forall_lawNorm_le_mul_rademacherMeasure (ν : Measure ℂ)
    [IsProbabilityMeasure ν] (hν : TauCeti.SymmetricLaw ℂ id ν) {p : ℝ} (hp : 0 < p) {K : ℝ≥0}
    (h : ∀ (m n : ℕ) (x : Fin n → Fin m → ℂ),
      ν.lawNorm (.ofReal p) x ≤ K * rademacherMeasure.lawNorm (.ofReal p) x) :
    ENNReal.ofReal (π / 2) * eLpNorm id ∞ ν ≤ K := by
  -- test the comparison on `n`-th roots of unity, rotated to a support point `a`
  have hbound (a : ℂ) (ha : a ∈ ν.support) (n : ℕ) :
      (n : ℝ) * ‖a‖ ≤ K * (2 * n / π + 2 * π) := by
    let c : Fin n → ℂ := fun j ↦ Complex.exp ((2 * π * j / n : ℝ) * Complex.I)
    let B := NNReal.mk (2 * n / π + 2 * π) (by positivity)
    have hb := ν.lawNorm_top_le_mul_of_forall_lawNorm_le_mul_rademacherMeasure hp h c (B := B)
      TauCeti.norm_sum_units_smul_exp_le
    have hz : (fun j ↦ conj (c j) * a) ∈ (Measure.pi fun _ : Fin n ↦ ν).support := by
      rw [support_pi]
      exact fun j _ ↦ mul_mem_support_of_symmetricLaw hν ha (by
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
  -- the essential supremum of `‖Z‖` is its supremum over the support
  simp only [eLpNorm_exponent_top aestronglyMeasurable_id, eLpNormEssSup_eq_essSup_eNorm, id_eq]
  rw [TauCeti.essSup_eq_iSup_support _ continuous_eNorm.lowerSemicontinuous support_mem_ae]
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun a ha ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  -- let the number of roots of unity tend to infinity
  exact ENNReal.ofReal_le_coe.mpr (pi_div_two_mul_le_of_forall_nat fun n _ ↦ hbound a ha n)

end MeasureTheory.Measure
