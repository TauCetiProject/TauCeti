/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Adapted.Average
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.CarlesonEmbedding
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Packing
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Parseval

/-!
# The square function of the adapted dyadic differences

Let `b : (ι → ℝ) → 𝕜`, for `𝕜` such as `ℝ` or `ℂ`, be bounded by `M` almost everywhere, with dyadic
averages `E_k b` of norm at least `δ > 0`; for `𝕜 = ℂ` this holds if `b` is almost everywhere
strongly measurable with `δ ≤ (b x).re` almost everywhere. For almost everywhere strongly measurable
`f`, the adapted dyadic differences `D_k^b f` (`TauCeti.adaptedDyadicDifference`) then satisfy the
square function bound
`∑_k ‖D_k^b f‖₂² ≤ (2 (M / δ) ^ 2 + 8 (M / δ) ^ 4) ‖f‖₂²`.

The pointwise bound for `‖D_k^b f‖²` has two terms. The first is summed over `k` by the
orthogonality of the differences `D_k(b f)`. The second, the cross term `‖E_{k+1}(b f)‖² ‖D_k b‖²`,
is summed by the dyadic Carleson embedding, as the integrals of `‖D_k b‖²` over the dyadic cubes
satisfy the Carleson packing condition.

## Main results

* `TauCeti.tsum_lintegral_eNorm_dyadicExpectation_sq_mul_eNorm_dyadicDifference_sq_le`:
  the cross terms of `g` and `b` sum to at most `4 M ^ 2 ‖g‖₂²`.
* `TauCeti.tsum_lintegral_eNorm_adaptedDyadicDifference_sq_le`: the square function bound for `b`
  with dyadic averages of norm at least `δ`.
* `TauCeti.tsum_lintegral_eNorm_adaptedDyadicDifference_sq_le_of_accretive`: the square function
  bound for `b` with `δ ≤ (b x).re` almost everywhere.

## References

* A. McIntosh and Y. Meyer, *Algèbres d'opérateurs définis par des intégrales singulières*,
  C. R. Acad. Sci. Paris 301 (1985), 395–397.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **The cross term in the adapted dyadic square function.** If `b` is almost everywhere strongly
measurable with `‖b x‖ ≤ M` almost everywhere, then for every `g`
`∑' k, ∫⁻ x, ‖E_{k+1} g x‖ₑ ^ 2 * ‖D_k b x‖ₑ ^ 2 ≤ 4 M ^ 2 ∫⁻ x, ‖g x‖ₑ ^ 2`. The values of `b` and
`g` may lie in different spaces. -/
theorem tsum_lintegral_eNorm_dyadicExpectation_sq_mul_eNorm_dyadicDifference_sq_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : (ι → ℝ) → E} (hb : AEStronglyMeasurable b volume) {M : ℝ} (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    (g : (ι → ℝ) → F) :
    ∑' k : ℤ, ∫⁻ x, ‖dyadicExpectation (k + 1) g x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2 ≤
      4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  let G : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦ a q * ‖⨍ x in dyadicCube q.1 q.2, g x‖ₑ ^ 2
  -- On each cube of level `k + 1` the function `E_{k+1} g` is the average of `g` over the cube.
  have hlevel (k : ℤ) : ∫⁻ x, ‖dyadicExpectation (k + 1) g x‖ₑ ^ 2 *
      ‖dyadicDifference k b x‖ₑ ^ 2 = ∑' m, G (k + 1, m) := by
    rw [lintegral_eq_tsum_dyadicCube (k + 1)]
    refine tsum_congr fun m ↦ ?_
    calc ∫⁻ x in dyadicCube (k + 1) m, ‖dyadicExpectation (k + 1) g x‖ₑ ^ 2 *
          ‖dyadicDifference k b x‖ₑ ^ 2
        = ∫⁻ x in dyadicCube (k + 1) m, ‖⨍ y in dyadicCube (k + 1) m, g y‖ₑ ^ 2 *
            ‖dyadicDifference k b x‖ₑ ^ 2 :=
          setLIntegral_congr_fun (measurableSet_dyadicCube (k + 1) m) fun x hx ↦ by
            rw [dyadicExpectation_eq_setAverage hx]
      _ = ‖⨍ y in dyadicCube (k + 1) m, g y‖ₑ ^ 2 *
            ∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k b x‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)
      _ = G (k + 1, m) := by simp only [G, a, add_sub_cancel_right, mul_comm]
  calc ∑' k : ℤ, ∫⁻ x, ‖dyadicExpectation (k + 1) g x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2
      = ∑' k : ℤ, ∑' m, G (k + 1, m) := tsum_congr hlevel
    _ = ∑' j : ℤ, ∑' m, G (j, m) := (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦ ∑' m, G (j, m)
    _ = ∑' q, G q := tsum_prod'.symm
    _ ≤ 4 * ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 :=
        tsum_mul_enorm_setAverage_sq_le (a := a)
          (fun K m₀ ↦ tsum_dyadicCube_subset_setLIntegral_eNorm_dyadicDifference_sq_le_mul_volume
            K m₀ hb.restrict (ae_restrict_of_ae hb_norm)) g

/-- **The adapted dyadic square function bound.** Let `b` be a function with `‖b x‖ ≤ M` almost
everywhere all of whose dyadic averages have norm at least `δ > 0`. Then for every almost everywhere
strongly measurable `f`, `∑' k, ∫⁻ x, ‖D_k^b f x‖ₑ ^ 2` is at most
`(2 (M / δ) ^ 2 + 8 (M / δ) ^ 4) ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_eNorm_adaptedDyadicDifference_sq_le {𝕜 : Type*} [RCLike 𝕜]
    {b : (ι → ℝ) → 𝕜} {δ M : ℝ}
    (hδ : 0 < δ) (hb_avg : ∀ k x, δ ≤ ‖dyadicExpectation k b x‖) (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    {f : (ι → ℝ) → 𝕜} (hf : AEStronglyMeasurable f volume) :
    ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hb : AEStronglyMeasurable b volume :=
    aestronglyMeasurable_of_dyadicExpectation_ne_zero 0 fun x ↦
      norm_pos_iff.1 (hδ.trans_le (hb_avg 0 x))
  have hM : 0 ≤ M := hb_norm.exists.elim fun x hx ↦ (norm_nonneg _).trans hx
  set g : (ι → ℝ) → 𝕜 := fun y ↦ b y * f y
  have hg : ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae (hb_norm.mono fun x hx ↦ ?_)
    rw [eNorm_mul, mul_pow]
    gcongr
    exact ofReal_norm (b x) ▸ ENNReal.ofReal_le_ofReal hx
  have hg_meas : AEStronglyMeasurable g volume := hb.mul hf
  have hbessel : ∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k g x‖ₑ ^ 2 ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    have h := tsum_eLpNorm_dyadicDifference_sq_le g
    simpa only [eLpNorm_two_sq_eq_lintegral hg_meas, eLpNorm_two_sq_eq_lintegral
      (stronglyMeasurable_dyadicDifference _ g).aestronglyMeasurable] using h
  have hcross :=
    tsum_lintegral_eNorm_dyadicExpectation_sq_mul_eNorm_dyadicDifference_sq_le hb hb_norm g
  have hstep (k : ℤ) : ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal δ⁻¹ ^ 2 * (∫⁻ x, ‖dyadicDifference k g x‖ₑ ^ 2) +
        2 * ENNReal.ofReal δ⁻¹ ^ 4 *
          (∫⁻ x, ‖dyadicExpectation (k + 1) g x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2) := by
    rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
      ← lintegral_add_left (by fun_prop)]
    exact lintegral_mono fun x ↦
      eNorm_adaptedDyadicDifference_sq_le hδ (hb_avg k x) (hb_avg (k + 1) x) f
  have hdiv : ENNReal.ofReal (M / δ) = ENNReal.ofReal M * ENNReal.ofReal δ⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hM]
  calc ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2
      ≤ 2 * ENNReal.ofReal δ⁻¹ ^ 2 * (∑' k : ℤ, ∫⁻ x, ‖dyadicDifference k g x‖ₑ ^ 2) +
          2 * ENNReal.ofReal δ⁻¹ ^ 4 * (∑' k : ℤ,
            ∫⁻ x, ‖dyadicExpectation (k + 1) g x‖ₑ ^ 2 * ‖dyadicDifference k b x‖ₑ ^ 2) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        exact tsum_le_tsum hstep
    _ ≤ 2 * ENNReal.ofReal δ⁻¹ ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2) +
          2 * ENNReal.ofReal δ⁻¹ ^ 4 *
            (4 * ENNReal.ofReal M ^ 2 * (ENNReal.ofReal M ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2)) := by
        gcongr
        · exact hbessel.trans hg
        · exact hcross.trans (by gcongr)
    _ = ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_pow, ENNReal.ofReal_ofNat, hdiv]
        ring

/-- **The adapted dyadic square function bound for accretive functions** (McIntosh–Meyer). Let `b`
be almost everywhere strongly measurable with `δ ≤ (b x).re` and `‖b x‖ ≤ M` almost everywhere, for
`0 < δ`. Then for every almost everywhere strongly measurable `f`,
`∑' k, ∫⁻ x, ‖D_k^b f x‖ₑ ^ 2` is at most
`(2 (M / δ) ^ 2 + 8 (M / δ) ^ 4) ∫⁻ x, ‖f x‖ₑ ^ 2`. -/
theorem tsum_lintegral_eNorm_adaptedDyadicDifference_sq_le_of_accretive {b : (ι → ℝ) → ℂ}
    (hb : AEStronglyMeasurable b volume) {δ M : ℝ} (hδ : 0 < δ)
    (hb_re : ∀ᵐ x, δ ≤ (b x).re) (hb_norm : ∀ᵐ x, ‖b x‖ ≤ M)
    {f : (ι → ℝ) → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∑' k : ℤ, ∫⁻ x, ‖adaptedDyadicDifference b k f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (M / δ) ^ 2 + 8 * (M / δ) ^ 4) * ∫⁻ x, ‖f x‖ₑ ^ 2 :=
  tsum_lintegral_eNorm_adaptedDyadicDifference_sq_le hδ
    (fun _ _ ↦ le_norm_dyadicExpectation_of_accretive
      (.of_bound (volume_dyadicCube_ne_top _ _).lt_top hb.restrict M (ae_restrict_of_ae hb_norm))
      (ae_restrict_of_ae hb_re)) hb_norm hf

end TauCeti
