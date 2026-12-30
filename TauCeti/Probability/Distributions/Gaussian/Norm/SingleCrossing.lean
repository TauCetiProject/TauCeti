/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.SInequality
import TauCeti.MeasureTheory.Integral.Lebesgue.TailCrossing
import TauCeti.Probability.Distributions.Gaussian.Norm.Basic
import TauCeti.Probability.Distributions.Gaussian.Scaling
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Single crossing of Gaussian seminorm tails

The tail of a seminorm of a standard Gaussian crosses the tail of each multiple of
a scalar Gaussian modulus at most once from above exactly when the Gaussian integral
of `dim E - ‖x‖²` over each seminorm ball dominates that of the strip of equal mass.
The criterion also works on an interval of positive radii.

This links the dilation criterion `Set.stdGaussian_smul_strip_comparison_iff_integral`
to `TauCeti.eLpNorm_mul_eLpNorm_le_of_single_crossing`. In particular, the integral
test on balls gives the scalar Gaussian moment ratio as an upper bound at every pair
of positive finite exponents. The seminorm may have a kernel, as happens for the norm
of a linear combination of linearly dependent vectors.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Theorem 1 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Pointwise

namespace Seminorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem tail_imp_iff (N : Seminorm ℝ E) {s t c : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) :
    (stdGaussian E {x | s < N x} < gaussianReal 0 1 {y | s < c * ‖y‖} →
      stdGaussian E {x | t < N x} ≤ gaussianReal 0 1 {y | t < c * ‖y‖}) ↔
    (2 * cdf (gaussianReal 0 1) (s * c⁻¹) - 1 < (stdGaussian E).real (N.closedBall 0 s) →
      2 * cdf (gaussianReal 0 1) (t * c⁻¹) - 1 ≤ (stdGaussian E).real (N.closedBall 0 t)) := by
  have hN (r : ℝ) :
      (stdGaussian E).real {x | r < N x} = 1 - (stdGaussian E).real (N.closedBall 0 r) := by
    have hm : MeasurableSet (N.closedBall 0 r) := by
      rw [closedBall_zero_eq]
      exact measurableSet_le N.continuous_of_finiteDimensional.measurable measurable_const
    rw [← probReal_compl_eq_one_sub hm]
    simp [closedBall_zero_eq, Set.compl_ofPred]
  have hg {r : ℝ} (hr : 0 < r) :
      (gaussianReal 0 1).real {x | r < c * ‖x‖} =
        1 - (2 * cdf (gaussianReal 0 1) (r * c⁻¹) - 1) := by
    rw [← div_eq_mul_inv, ← Measure.cdf_map_abs_of_isNegInvariant _ (div_pos hr hc).le,
      Measure.cdf_map _ _ (by fun_prop), ← probReal_compl_eq_one_sub
        (measurableSet_Iic.preimage continuous_abs.measurable)]
    congr 1
    ext x
    simp [Real.norm_eq_abs, div_lt_iff₀' hc]
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _),
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, hN, hg hs, hg ht,
    sub_lt_sub_iff_left, sub_le_sub_iff_left]

/-- On any interval of positive radii, single crossing of the seminorm tail against every
scaled standard Gaussian modulus is equivalent to the strip integral bound on the interior.
The bound only tests balls with mass strictly between zero and one. -/
theorem stdGaussian_single_crossing_iff_integral (N : Seminorm ℝ E) {D : Set ℝ}
    (hD : Convex ℝ D) (hpos : ∀ t ∈ D, 0 < t) :
    (∀ c : ℝ, 0 < c → ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      stdGaussian E {x | s < N x} < gaussianReal 0 1 {y | s < c * ‖y‖} →
      stdGaussian E {x | t < N x} ≤ gaussianReal 0 1 {y | t < c * ‖y‖}) ↔
    ∀ r ∈ interior D, ∀ a : ℝ, 0 < a →
      (stdGaussian E).real (N.closedBall 0 r) = 2 * cdf (gaussianReal 0 1) a - 1 →
      2 * a * gaussianPDFReal 0 1 a ≤
        ∫ x in N.closedBall 0 r, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂stdGaussian E := by
  have hd (r : ℝ) (hr : r ∈ D) : r • N.closedBall 0 1 = N.closedBall 0 r := by
    rw [smul_closedBall_zero (norm_pos_iff.mpr (hpos r hr).ne'),
      Real.norm_of_nonneg (hpos r hr).le, mul_one]
  have hi := Set.stdGaussian_smul_strip_comparison_iff_integral (N.closedBall 0 1) hD hpos
  have hd' (r : ℝ) (hr : r ∈ interior D) := hd r (interior_subset hr)
  simp +contextual only [hd, hd'] at hi
  have hn : ∀ r ∈ D, 0 ≤ (stdGaussian E).real (N.closedBall 0 r) :=
    fun _ _ ↦ measureReal_nonneg
  rw [← hi, ← gaussianReal_single_crossing_iff_strip_comparison hpos hn]
  constructor
  · intro h b hb s hs t ht hst
    simpa only [inv_inv] using (N.tail_imp_iff (hpos s hs) (hpos t ht) (inv_pos.mpr hb)).mp
      (h b⁻¹ (inv_pos.mpr hb) s hs t ht hst)
  · intro h c hc s hs t ht hst
    exact (N.tail_imp_iff (hpos s hs) (hpos t ht) hc).mpr
      (h c⁻¹ (inv_pos.mpr hc) s hs t ht hst)

/-- If every centered ball of a seminorm satisfies the strip integral bound, its
Gaussian moment ratios are bounded by those of one real Gaussian. This includes
exponents below one and the zero seminorm. -/
theorem eLpNorm_mul_eLpNorm_stdGaussian_le_of_integral (N : Seminorm ℝ E)
    (h : ∀ r : ℝ, 0 < r → ∀ a : ℝ, 0 < a →
      (stdGaussian E).real (N.closedBall 0 r) = 2 * cdf (gaussianReal 0 1) a - 1 →
      2 * a * gaussianPDFReal 0 1 a ≤
        ∫ x in N.closedBall 0 r, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂stdGaussian E)
    {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞) :
    eLpNorm id p (gaussianReal 0 1) * eLpNorm N q (stdGaussian E) ≤
      eLpNorm id q (gaussianReal 0 1) * eLpNorm N p (stdGaussian E) := by
  have hm := N.memLp_of_isGaussian (stdGaussian E) hq
  have hcross := (N.stdGaussian_single_crossing_iff_integral (convex_Ioi 0)
    (fun _ hr ↦ hr)).mpr (by rw [isOpen_Ioi.interior_eq]; exact h)
  refine TauCeti.eLpNorm_mul_eLpNorm_le_of_single_crossing hm.aestronglyMeasurable
    aestronglyMeasurable_id hp hpq hq hm.eLpNorm_ne_top fun c hc s t hs hst ↦ ?_
  simpa only [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg N _), id_eq] using
    hcross c hc s hs t (hs.trans_le hst) hst

end Seminorm
