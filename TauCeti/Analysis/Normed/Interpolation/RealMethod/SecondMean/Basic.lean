/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
import Mathlib.Analysis.Normed.Group.Completeness
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The Lions–Peetre second mean norm

For a compatible couple `(X₀, X₁)` of Banach spaces, `θ ∈ (0, 1)` and exponents `p₀, p₁`, the
*second mean* of an element `x` of the sum space `X₀ + X₁` is the infimum, over all
representations

`x = ∫₀^∞ u(t) dt / t`

by a strongly measurable function `u` with values in the intersection `X₀ ∩ X₁` (the integral
being a Bochner integral in the sum space), of

`max ‖t ↦ t ^ (-θ) u(t)‖_{L^{p₀}(dt / t; X₀)} ‖t ↦ t ^ (1 - θ) u(t)‖_{L^{p₁}(dt / t; X₁)}`.

It is Lions and Peetre's norm on the *espace de moyennes* `S(p₀, -θ, X₀; p₁, 1 - θ, X₁)`, one of
the equivalent descriptions of the real interpolation space `(X₀, X₁)_{θ,p}` with
`1 / p = (1 - θ) / p₀ + θ / p₁`. Unlike the `K`-method norm it is built from two exponents, which
makes it convenient for vector-valued interpolation: the two endpoint norms can be computed
separately on a single representing function.

This file sets up the second mean and its basic properties.

* Dilating a representation, `u ↦ u(c ·)` for `c > 0`, multiplies the two weighted norms by
  `c ^ θ` and `c ^ (θ - 1)`. Balancing them shows that the second mean is also the infimum of the
  geometric means `‖t ^ (-θ) u‖_{p₀} ^ (1 - θ) ‖t ^ (1 - θ) u‖_{p₁} ^ θ`
  (`TauCeti.CompatibleCouple.secondMean_eq_iInf_mul`), and that the weighted norms of a nearly
  optimal representation can be brought below `N (c / N) ^ r₀` and `N (c / N) ^ r₁` whenever
  `(1 - θ) r₀ + θ r₁ = 1`
  (`TauCeti.CompatibleCouple.exists_isMeanRepresentation_meanENorm_le_mul_div_rpow`).
* For `1 ≤ p₀, p₁` it is a seminorm in `[0, ∞]`: it vanishes at zero, is absolutely homogeneous
  and subadditive.
* For `1 ≤ p₀, p₁`, any strongly measurable `u` with finite weighted norms is Bochner integrable
  in the sum space, by Hölder's inequality on `(0, 1)` and on `(1, ∞)`
  (`TauCeti.CompatibleCouple.integrable_fstToSum_of_meanENorm_lt_top`), and the sum norm is
  dominated by the second mean (`TauCeti.CompatibleCouple.eNorm_le_secondMean`). In particular
  the second mean is definite (`TauCeti.CompatibleCouple.secondMean_eq_zero_iff`).
* A mean representation `u` of `x` splits along a measurable set `s` into a decomposition
  `x = x₀ + x₁` with `‖x₀‖ ≤ ∫_s ‖u‖_{X₀} dt / t` and `‖x₁‖ ≤ ∫_{sᶜ} ‖u‖_{X₁} dt / t`
  (`TauCeti.CompatibleCouple.IsMeanRepresentation.exists_decomposition_le`).
* Every element of the intersection has finite second mean, at most `e` times its norm
  (`TauCeti.CompatibleCouple.secondMean_fstToSum_interFst_le`), and at most
  `e ^ θ ‖v‖_{X₀} ^ (1 - θ) ‖v‖_{X₁} ^ θ` for `0 < θ < 1`
  (`TauCeti.CompatibleCouple.secondMean_fstToSum_interFst_le_rpow_mul_rpow`).
* For `0 < θ < 1`, `1 ≤ p₀, p₁` and at least one finite exponent, the intersection is dense for
  the second mean (`TauCeti.CompatibleCouple.exists_secondMean_sub_fstToSum_interFst_lt`).
  Truncating a mean representation `u` of `x` to `[1 / (n + 1), n + 1]` gives elements of
  `X₀ ∩ X₁`, since there `u` is Bochner integrable in both endpoint spaces, and they converge to
  `x` in the second mean
  (`TauCeti.CompatibleCouple.IsMeanRepresentation.tendsto_secondMean_sub_setIntegral_Icc`): the
  weighted norm with finite exponent of the discarded part tends to zero, the other one stays
  bounded, and the second mean is at most their geometric mean.
* For `1 ≤ p₀, p₁` the weighted norms satisfy Minkowski's inequality for series
  (`TauCeti.CompatibleCouple.meanENormFst_tsum_le`). For Banach endpoints, mean representations
  whose weighted norms have finite sums add up almost everywhere to a mean representation of the
  sum (`TauCeti.CompatibleCouple.IsMeanRepresentation.tsum`), so the second mean is countably
  subadditive (`TauCeti.CompatibleCouple.secondMean_tsum_le`).
* The elements of finite second mean form the space `TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`,
  normed by the second mean for `0 < θ < 1` and `1 ≤ p₀, p₁`. It embeds continuously in the sum
  space, contains the intersection, densely when one exponent is finite
  (`TauCeti.CompatibleCouple.MeanSpace.denseRange_ofInter`), and it is a Banach space when `X₀`
  and `X₁` are: by countable subadditivity, absolutely convergent series converge.

## Main definitions

* `TauCeti.CompatibleCouple.IsMeanRepresentation u x`: `u` is a strongly measurable
  intersection-valued function with `x = ∫ u(t) dt / t` in the sum space.
* `TauCeti.CompatibleCouple.meanENormFst θ p₀ u`, `TauCeti.CompatibleCouple.meanENormSnd θ p₁ u`:
  the weighted norms `‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and `‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}`.
* `TauCeti.CompatibleCouple.secondMean θ p₀ p₁ x`: the second mean, in `[0, ∞]`.
* `TauCeti.CompatibleCouple.secondMeanDomain θ p₀ p₁`: the elements of finite second mean, as a
  submodule of the sum space.
* `TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`: the same space as a type normed by the second
  mean, Lions and Peetre's *espace de moyennes*, with the continuous inclusions
  `TauCeti.CompatibleCouple.MeanSpace.toSum` into the sum space and
  `TauCeti.CompatibleCouple.MeanSpace.ofInter` of the intersection.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-! ### The weighted norms of a function with values in the intersection -/

section MeanENorm

/-- The first weighted norm `‖t ↦ t ^ (-θ) u(t)‖_{L^{p₀}(dt / t; X₀)}` of a function with values in
the intersection. -/
def meanENormFst (θ : ℝ) (p₀ : ℝ≥0∞) (u : ℝ → C.inter) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖) p₀ multHaar

/-- The second weighted norm `‖t ↦ t ^ (1 - θ) u(t)‖_{L^{p₁}(dt / t; X₁)}` of a function with
values in the intersection. -/
def meanENormSnd (θ : ℝ) (p₁ : ℝ≥0∞) (u : ℝ → C.inter) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖) p₁ multHaar

variable {C} {θ : ℝ} {p₀ p₁ : ℝ≥0∞} {u v : ℝ → C.inter}

theorem meanENormFst_def (θ : ℝ) (p₀ : ℝ≥0∞) (u : ℝ → C.inter) :
    C.meanENormFst θ p₀ u = eLpNorm (fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖) p₀ multHaar :=
  (rfl)

theorem meanENormSnd_def (θ : ℝ) (p₁ : ℝ≥0∞) (u : ℝ → C.inter) :
    C.meanENormSnd θ p₁ u = eLpNorm (fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖) p₁ multHaar :=
  (rfl)

/-- Express the first weighted norm using the extended norm in the first endpoint. -/
theorem meanENormFst_eq_eLpNorm_eNorm (θ : ℝ) (p₀ : ℝ≥0∞) (u : ℝ → C.inter) :
    C.meanENormFst θ p₀ u =
      eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-θ)) * ‖C.interFst (u t)‖ₑ) p₀ multHaar := by
  symm
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  rw [meanENormFst_def]
  exact eLpNorm_ofReal (fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖)
    (ae_pos_multHaar.mono fun t ht ↦ by positivity)

/-- Express the second weighted norm using the extended norm in the second endpoint. -/
theorem meanENormSnd_eq_eLpNorm_eNorm (θ : ℝ) (p₁ : ℝ≥0∞) (u : ℝ → C.inter) :
    C.meanENormSnd θ p₁ u =
      eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (1 - θ)) * ‖C.interSnd (u t)‖ₑ) p₁ multHaar := by
  symm
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  rw [meanENormSnd_def]
  exact eLpNorm_ofReal (fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖)
    (ae_pos_multHaar.mono fun t ht ↦ by positivity)

/-- For `θ < 1` and `s > 0`, with the second exponent `∞`, the tail integrals of the second
endpoint norm of `u` decay like `s ^ (θ - 1)`:
`∫_s^∞ ‖u(r)‖_{X₁} dr / r ≤ s ^ (θ - 1) / (1 - θ) ‖t ^ (1 - θ) u‖_{L^∞(X₁)}`. -/
theorem setLIntegral_Ici_eNorm_interSnd_le {θ : ℝ} (hθ : θ < 1) (u : ℝ → C.inter) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar ≤
      ENNReal.ofReal (s ^ (θ - 1) / (1 - θ)) * C.meanENormSnd θ ⊤ u := by
  set B := C.meanENormSnd θ ⊤ u
  have hae : ∀ᵐ r ∂multHaar, ‖C.interSnd (u r)‖ₑ ≤ ENNReal.ofReal (r ^ (θ - 1)) * B := by
    filter_upwards [ae_pos_multHaar, ae_le_eLpNormEssSup (μ := multHaar)
      (f := fun r ↦ r ^ (1 - θ) * ‖C.interSnd (u r)‖)] with r hr hle
    have hB : eLpNormEssSup (fun r ↦ r ^ (1 - θ) * ‖C.interSnd (u r)‖) multHaar ≤ B := by
      simp only [B, meanENormSnd_def]
      exact eLpNormEssSup_le_eLpNorm_top
    calc ‖C.interSnd (u r)‖ₑ
        = ENNReal.ofReal (r ^ (θ - 1)) * ‖r ^ (1 - θ) * ‖C.interSnd (u r)‖‖ₑ := by
          have hw : r ^ (θ - 1) * r ^ (1 - θ) = 1 := by
            simpa only [mul_one, neg_sub] using Real.rpow_mul_mul_rpow_neg_mul hr (θ - 1) 1
          rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _), eNorm_norm, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hw, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (r ^ (θ - 1)) * B := mul_le_mul_right (hle.trans hB) _
  have hint : ∫⁻ r in Ici s, ENNReal.ofReal (r ^ (θ - 1)) ∂multHaar =
      ENNReal.ofReal (s ^ (θ - 1) / (1 - θ)) := by
    have := lintegral_Ici_multHaar_rpow_neg (θ := 1 - θ) (by linarith) hs
    rwa [neg_sub, ← div_eq_mul_inv] at this
  calc ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar
      ≤ ∫⁻ r in Ici s, ENNReal.ofReal (r ^ (θ - 1)) * B ∂multHaar :=
        setLIntegral_mono_ae' measurableSet_Ici (hae.mono fun r hr _ ↦ hr)
    _ = _ := by
        rw [lintegral_mul_const B
          (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (θ - 1))), hint]

private theorem aestronglyMeasurable_rpow_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (L : C.inter →L[𝕜] E) (hu : AEStronglyMeasurable u multHaar) (a : ℝ) :
    AEStronglyMeasurable (fun t ↦ t ^ a * ‖L (u t)‖) multHaar :=
  (measurable_id.pow_const a).aestronglyMeasurable.mul
    (L.continuous.comp_aestronglyMeasurable hu).norm

theorem aestronglyMeasurable_rpow_mul_norm_interFst (hu : AEStronglyMeasurable u multHaar)
    (a : ℝ) : AEStronglyMeasurable (fun t ↦ t ^ a * ‖C.interFst (u t)‖) multHaar :=
  aestronglyMeasurable_rpow_mul_norm C.interFst hu a

theorem aestronglyMeasurable_rpow_mul_norm_interSnd (hu : AEStronglyMeasurable u multHaar)
    (a : ℝ) : AEStronglyMeasurable (fun t ↦ t ^ a * ‖C.interSnd (u t)‖) multHaar :=
  aestronglyMeasurable_rpow_mul_norm C.interSnd hu a

@[simp]
theorem meanENormFst_zero : C.meanENormFst θ p₀ 0 = 0 := by
  simp [meanENormFst_def]

@[simp]
theorem meanENormSnd_zero : C.meanENormSnd θ p₁ 0 = 0 := by
  simp [meanENormSnd_def]

theorem meanENormFst_smul (c : 𝕜) (u : ℝ → C.inter) :
    C.meanENormFst θ p₀ (c • u) = ‖c‖ₑ * C.meanENormFst θ p₀ u := by
  simpa only [meanENormFst_def, Pi.smul_apply, map_smul] using
    eLpNorm_rpow_mul_norm_smul_multHaar c fun t ↦ C.interFst (u t)

theorem meanENormSnd_smul (c : 𝕜) (u : ℝ → C.inter) :
    C.meanENormSnd θ p₁ (c • u) = ‖c‖ₑ * C.meanENormSnd θ p₁ u := by
  simpa only [meanENormSnd_def, Pi.smul_apply, map_smul] using
    eLpNorm_rpow_mul_norm_smul_multHaar c fun t ↦ C.interSnd (u t)

/-- The first weighted norm satisfies the triangle inequality for `1 ≤ p₀`. -/
theorem meanENormFst_add_le (hp₀ : 1 ≤ p₀) (hu : AEStronglyMeasurable u multHaar)
    (hv : AEStronglyMeasurable v multHaar) :
    C.meanENormFst θ p₀ (u + v) ≤ C.meanENormFst θ p₀ u + C.meanENormFst θ p₀ v := by
  simpa only [meanENormFst_def, Pi.add_apply, map_add] using
    eLpNorm_rpow_mul_norm_add_le_multHaar hp₀
      (C.interFst.continuous.comp_aestronglyMeasurable hu)
      (C.interFst.continuous.comp_aestronglyMeasurable hv)

/-- The second weighted norm satisfies the triangle inequality for `1 ≤ p₁`. -/
theorem meanENormSnd_add_le (hp₁ : 1 ≤ p₁) (hu : AEStronglyMeasurable u multHaar)
    (hv : AEStronglyMeasurable v multHaar) :
    C.meanENormSnd θ p₁ (u + v) ≤ C.meanENormSnd θ p₁ u + C.meanENormSnd θ p₁ v := by
  simpa only [meanENormSnd_def, Pi.add_apply, map_add] using
    eLpNorm_rpow_mul_norm_add_le_multHaar hp₁
      (C.interSnd.continuous.comp_aestronglyMeasurable hu)
      (C.interSnd.continuous.comp_aestronglyMeasurable hv)

/-- Dilating `u` by `c > 0` multiplies the first weighted norm by `c ^ θ`. -/
theorem meanENormFst_comp_mul_left (u : ℝ → C.inter) {c : ℝ} (hc : 0 < c) :
    C.meanENormFst θ p₀ (fun t ↦ u (c * t)) = ENNReal.ofReal (c ^ θ) * C.meanENormFst θ p₀ u := by
  rw [meanENormFst_def, meanENormFst_def,
    eLpNorm_rpow_mul_comp_mul_left_multHaar (fun s ↦ ‖C.interFst (u s)‖) hc, neg_neg]

/-- Dilating `u` by `c > 0` multiplies the second weighted norm by `c ^ (θ - 1)`. -/
theorem meanENormSnd_comp_mul_left (u : ℝ → C.inter) {c : ℝ} (hc : 0 < c) :
    C.meanENormSnd θ p₁ (fun t ↦ u (c * t)) =
      ENNReal.ofReal (c ^ (θ - 1)) * C.meanENormSnd θ p₁ u := by
  rw [meanENormSnd_def, meanENormSnd_def,
    eLpNorm_rpow_mul_comp_mul_left_multHaar (fun s ↦ ‖C.interSnd (u s)‖) hc, neg_sub]

/-- For `p₀ ≠ 0`, the first weighted norm of a function vanishes exactly when
the function vanishes almost everywhere. -/
theorem meanENormFst_eq_zero_iff (hp₀ : p₀ ≠ 0) :
    C.meanENormFst θ p₀ u = 0 ↔ u =ᵐ[multHaar] 0 := by
  rw [meanENormFst_def, eLpNorm_rpow_mul_norm_eq_zero_iff_multHaar hp₀]
  exact eventually_congr (.of_forall fun t ↦ map_eq_zero_iff _ C.interFst_injective)

/-- For `p₁ ≠ 0`, the second weighted norm of a function vanishes exactly when
the function vanishes almost everywhere. -/
theorem meanENormSnd_eq_zero_iff (hp₁ : p₁ ≠ 0) :
    C.meanENormSnd θ p₁ u = 0 ↔ u =ᵐ[multHaar] 0 := by
  rw [meanENormSnd_def, eLpNorm_rpow_mul_norm_eq_zero_iff_multHaar hp₁]
  exact eventually_congr (.of_forall fun t ↦ map_eq_zero_iff _ C.interSnd_injective)

/-- For `t > 0`, the weight `t ^ a` and a continuous linear map `L` pass through a pointwise series:
`‖t ^ a ‖L (∑' n, f n)‖‖ₑ ≤ ∑' n, ‖t ^ a ‖L (f n)‖‖ₑ`, also where the series diverges and its
sum is zero. -/
private theorem eNorm_rpow_mul_norm_tsum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {t : ℝ} (ht : 0 < t) (a : ℝ) (L : C.inter →L[𝕜] E) (f : ℕ → C.inter) :
    ‖t ^ a * ‖L (∑' n, f n)‖‖ₑ ≤ ∑' n, ‖t ^ a * ‖L (f n)‖‖ₑ := by
  have h (v : E) : ‖t ^ a * ‖v‖‖ₑ = ENNReal.ofReal (t ^ a) * ‖v‖ₑ := by
    rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le a), eNorm_norm]
  simp only [h, ENNReal.tsum_mul_left]
  gcongr
  by_cases hf : Summable f
  · rw [L.map_tsum hf]
    exact eNorm_tsum_le_tsum_eNorm
  · simp [tsum_eq_zero_of_not_summable hf]

/-- **Minkowski's inequality for series** for `1 ≤ p`: the `Lᵖ(dt / t)` norm of
`t ↦ t ^ a ‖L (∑' n, u n t)‖` is at most the sum of those of the `t ↦ t ^ a ‖L (u n t)‖`. -/
private theorem eLpNorm_rpow_mul_norm_tsum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℝ) (L : C.inter →L[𝕜] E)
    {u : ℕ → ℝ → C.inter} (hu : ∀ n, AEStronglyMeasurable (u n) multHaar)
    (hs : AEStronglyMeasurable (fun t ↦ ∑' n, u n t) multHaar) :
    eLpNorm (fun t ↦ t ^ a * ‖L (∑' n, u n t)‖) p multHaar ≤
      ∑' n, eLpNorm (fun t ↦ t ^ a * ‖L (u n t)‖) p multHaar := by
  calc eLpNorm (fun t ↦ t ^ a * ‖L (∑' n, u n t)‖) p multHaar
      ≤ eLpNorm (fun t ↦ ∑' n, ‖t ^ a * ‖L (u n t)‖‖ₑ) p multHaar := by
        refine eLpNorm_mono_eNorm_ae (aestronglyMeasurable_rpow_mul_norm L hs _) ?_
        filter_upwards [ae_pos_multHaar] with t ht
        simpa only [eNorm_eq_self] using eNorm_rpow_mul_norm_tsum_le ht a L fun n ↦ u n t
    _ ≤ ∑' n, eLpNorm (fun t ↦ ‖t ^ a * ‖L (u n t)‖‖ₑ) p multHaar :=
        eLpNorm_tsum_le (fun n ↦ (aestronglyMeasurable_rpow_mul_norm L (hu n) _).eNorm) hp
    _ = ∑' n, eLpNorm (fun t ↦ t ^ a * ‖L (u n t)‖) p multHaar := by
        simp only [eLpNorm_eNorm _ (aestronglyMeasurable_rpow_mul_norm L (hu _) _)]

/-- **Minkowski's inequality for series** in the first weighted norm: for `1 ≤ p₀`, the first
weighted norm of the pointwise sum `t ↦ ∑' n, u n t` is at most the sum of the first weighted norms
of the `u n`. -/
theorem meanENormFst_tsum_le (hp₀ : 1 ≤ p₀) {u : ℕ → ℝ → C.inter}
    (hu : ∀ n, AEStronglyMeasurable (u n) multHaar)
    (hs : AEStronglyMeasurable (fun t ↦ ∑' n, u n t) multHaar) :
    C.meanENormFst θ p₀ (fun t ↦ ∑' n, u n t) ≤ ∑' n, C.meanENormFst θ p₀ (u n) := by
  simpa only [meanENormFst_def] using eLpNorm_rpow_mul_norm_tsum_le hp₀ (-θ) C.interFst hu hs

/-- **Minkowski's inequality for series** in the second weighted norm: for `1 ≤ p₁`, the second
weighted norm of the pointwise sum `t ↦ ∑' n, u n t` is at most the sum of the second weighted
norms of the `u n`. -/
theorem meanENormSnd_tsum_le (hp₁ : 1 ≤ p₁) {u : ℕ → ℝ → C.inter}
    (hu : ∀ n, AEStronglyMeasurable (u n) multHaar)
    (hs : AEStronglyMeasurable (fun t ↦ ∑' n, u n t) multHaar) :
    C.meanENormSnd θ p₁ (fun t ↦ ∑' n, u n t) ≤ ∑' n, C.meanENormSnd θ p₁ (u n) := by
  simpa only [meanENormSnd_def] using eLpNorm_rpow_mul_norm_tsum_le hp₁ (1 - θ) C.interSnd hu hs

/-- For `t ↦ t ^ a ‖L (u t)‖` and `t ↦ t ^ a ‖L (v t)‖` of finite `Lᵖ(dt / t)` norm, so is
`t ↦ t ^ a ‖L (u t + v t)‖`, for every exponent `p`. -/
private theorem eLpNorm_rpow_mul_norm_add_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ≥0∞} (a : ℝ) (L : C.inter →L[𝕜] E) {u v : ℝ → C.inter}
    (hu : AEStronglyMeasurable u multHaar) (hv : AEStronglyMeasurable v multHaar)
    (hu' : eLpNorm (fun t ↦ t ^ a * ‖L (u t)‖) p multHaar < ⊤)
    (hv' : eLpNorm (fun t ↦ t ^ a * ‖L (v t)‖) p multHaar < ⊤) :
    eLpNorm (fun t ↦ t ^ a * ‖L ((u + v) t)‖) p multHaar < ⊤ := by
  refine (eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_mul_norm L (hu.add hv) a)
    (ae_pos_multHaar.mono fun t ht ↦ ?_)).trans_lt
    (eLpNorm_add_lt_top hu' hv')
  have h0 : 0 ≤ t ^ a := Real.rpow_nonneg ht.le a
  rw [Real.norm_of_nonneg (mul_nonneg h0 (norm_nonneg _)), Pi.add_apply, Pi.add_apply, map_add,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0

end MeanENorm

/-! ### Integrability of functions with finite weighted norms -/

section Integrability

variable [ContinuousAdd V] {C} {θ : ℝ} {p₀ p₁ : ℝ≥0∞} {u : ℝ → C.inter}

/-- For `t > 0`, the sum norm of `x ∈ X₀ ∩ X₁` is at most `w(t) t ^ (-θ) ‖x‖_{X₀}` plus
`w(t) t ^ (1 - θ) ‖x‖_{X₁}`, where `w(t) = t ^ (θ - 1) min 1 t`: for `t ≤ 1` the first term is
`‖x‖_{X₀}`, and for `t ≥ 1` the second is `‖x‖_{X₁}`. -/
private theorem norm_fstToSum_interFst_le_add {t : ℝ} (ht : 0 < t) (θ : ℝ) (x : C.inter) :
    ‖C.fstToSum (C.interFst x)‖ ≤ t ^ (-(1 - θ)) * min 1 t * (t ^ (-θ) * ‖C.interFst x‖) +
      t ^ (-(1 - θ)) * min 1 t * (t ^ (1 - θ) * ‖C.interSnd x‖) := by
  have hw0 : 0 ≤ t ^ (-(1 - θ)) * min 1 t :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (le_min zero_le_one ht.le)
  rcases le_total t 1 with ht1 | ht1
  · have hexp : -(1 - θ) + 1 + -θ = 0 := by ring
    have hpow : t ^ (-(1 - θ)) * t ^ (1 : ℝ) * t ^ (-θ) = 1 := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, hexp, Real.rpow_zero]
    rw [Real.rpow_one] at hpow
    have he : t ^ (-(1 - θ)) * min 1 t * (t ^ (-θ) * ‖C.interFst x‖) = ‖C.interFst x‖ := by
      rw [min_eq_right ht1]
      linear_combination ‖C.interFst x‖ * hpow
    rw [he]
    exact (C.norm_fstToSum_le _).trans (le_add_of_nonneg_right
      (mul_nonneg hw0 (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))))
  · have hpow : t ^ (-(1 - θ)) * t ^ (1 - θ) = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    have he : t ^ (-(1 - θ)) * min 1 t * (t ^ (1 - θ) * ‖C.interSnd x‖) = ‖C.interSnd x‖ := by
      rw [min_eq_left ht1]
      linear_combination ‖C.interSnd x‖ * hpow
    rw [he, C.fstToSum_interFst]
    exact (C.norm_sndToSum_le _).trans (le_add_of_nonneg_left
      (mul_nonneg hw0 (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))))

/-- **Absolute integrability.** For conjugate pairs `(p₀, q₀)`, `(p₁, q₁)`, the integral of the
sum norm of a strongly measurable intersection-valued function `u` against `dt / t` is at most
`c_{1-θ,q₀} ‖t ^ (-θ) u‖_{L^{p₀}(X₀)} + c_{1-θ,q₁} ‖t ^ (1 - θ) u‖_{L^{p₁}(X₁)}`, where
`c_{1-θ,q} = ‖t ^ (θ - 1) min 1 t‖_{L^q(dt / t)}` is `TauCeti.CompatibleCouple.kMethodConst`. The
sum norm of `u(t)` is bounded by its `X₀`-norm for `t ≤ 1` and by its `X₁`-norm for `t ≥ 1`, and
Hölder's inequality is applied to each part. -/
theorem lintegral_eNorm_fstToSum_interFst_le {q₀ q₁ : ℝ≥0∞}
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] (hu : AEStronglyMeasurable u multHaar) :
    ∫⁻ t, ‖C.fstToSum (C.interFst (u t))‖ₑ ∂multHaar ≤
      kMethodConst (1 - θ) q₀ * C.meanENormFst θ p₀ u +
        kMethodConst (1 - θ) q₁ * C.meanENormSnd θ p₁ u := by
  set w : ℝ → ℝ := fun t ↦ t ^ (-(1 - θ)) * min 1 t
  set g₀ : ℝ → ℝ := fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖
  set g₁ : ℝ → ℝ := fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖
  have hw : AEStronglyMeasurable w multHaar :=
    ((measurable_id.pow_const _).mul (measurable_const.min measurable_id)).aestronglyMeasurable
  have hg₀ : AEStronglyMeasurable g₀ multHaar := aestronglyMeasurable_rpow_mul_norm_interFst hu _
  have hg₁ : AEStronglyMeasurable g₁ multHaar := aestronglyMeasurable_rpow_mul_norm_interSnd hu _
  have hpt : ∀ᵐ t ∂multHaar,
      ‖C.fstToSum (C.interFst (u t))‖ₑ ≤ ‖(w • g₀) t‖ₑ + ‖(w • g₁) t‖ₑ := by
    filter_upwards [ae_pos_multHaar] with t ht
    have hw0 : 0 ≤ w t := mul_nonneg (Real.rpow_nonneg ht.le _) (le_min zero_le_one ht.le)
    have hg₀0 : 0 ≤ g₀ t := mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
    have hg₁0 : 0 ≤ g₁ t := mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [smul_eq_mul, Pi.mul_apply, norm_mul, Real.norm_of_nonneg hw0,
      Real.norm_of_nonneg hg₀0, Real.norm_of_nonneg hg₁0]
    exact norm_fstToSum_interFst_le_add ht θ (u t)
  calc ∫⁻ t, ‖C.fstToSum (C.interFst (u t))‖ₑ ∂multHaar
      ≤ ∫⁻ t, ‖(w • g₀) t‖ₑ + ‖(w • g₁) t‖ₑ ∂multHaar := lintegral_mono_ae hpt
    _ = eLpNorm (w • g₀) 1 multHaar + eLpNorm (w • g₁) 1 multHaar := by
        rw [lintegral_add_left' (hw.smul hg₀).eNorm, eLpNorm_one_eq_lintegral_eNorm (hw.smul hg₀),
          eLpNorm_one_eq_lintegral_eNorm (hw.smul hg₁)]
    _ ≤ eLpNorm w q₀ multHaar * eLpNorm g₀ p₀ multHaar +
          eLpNorm w q₁ multHaar * eLpNorm g₁ p₁ multHaar :=
        add_le_add (eLpNorm_smul_le_mul_eLpNorm hw hg₀) (eLpNorm_smul_le_mul_eLpNorm hw hg₁)
    _ = _ := by
        simp only [w, g₀, g₁, kMethodConst_def, meanENormFst_def, meanENormSnd_def]

/-- For `0 < θ < 1`, the constants `c_{1-θ,q₀}` and `c_{1-θ,q₁}` of
`TauCeti.CompatibleCouple.lintegral_eNorm_fstToSum_interFst_le` have a finite sum. -/
private theorem kMethodConst_one_sub_add_ne_top (hθ : θ ∈ Ioo 0 1) (q₀ q₁ : ℝ≥0∞) :
    kMethodConst (1 - θ) q₀ + kMethodConst (1 - θ) q₁ ≠ ⊤ := by
  have hθ' : 1 - θ ∈ Ioo 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  exact ENNReal.add_ne_top.2 ⟨(kMethodConst_lt_top hθ' _).ne, (kMethodConst_lt_top hθ' _).ne⟩

/-- For `0 < θ < 1` and `1 ≤ p₀, p₁`, a strongly measurable intersection-valued function with
finite weighted norms is Bochner integrable in the sum space for `dt / t`. -/
theorem integrable_fstToSum_of_meanENorm_lt_top (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hu : AEStronglyMeasurable u multHaar) (h₀ : C.meanENormFst θ p₀ u < ⊤)
    (h₁ : C.meanENormSnd θ p₁ u < ⊤) :
    Integrable (fun t ↦ C.fstToSum (C.interFst (u t))) multHaar := by
  have := ENNReal.HolderConjugate.conjExponent hp₀
  have := ENNReal.HolderConjugate.conjExponent hp₁
  have hθ' : 1 - θ ∈ Ioo 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  refine ⟨(C.fstToSum.comp C.interFst).continuous.comp_aestronglyMeasurable hu, ?_⟩
  exact (lintegral_eNorm_fstToSum_interFst_le (q₀ := p₀.conjExponent) (q₁ := p₁.conjExponent)
    hu).trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (kMethodConst_lt_top hθ' _) h₀,
      ENNReal.mul_lt_top (kMethodConst_lt_top hθ' _) h₁⟩)

end Integrability

/-! ### Truncating a function with values in the intersection -/

section Truncation

variable {C} {θ : ℝ} {p₀ p₁ : ℝ≥0∞} {u : ℝ → C.inter}

/-- The first weighted norm of the restriction of `u` to a measurable set `s` is the weighted
`L^{p₀}` norm of `u` for `dt / t` restricted to `s`. -/
theorem meanENormFst_indicator {s : Set ℝ} (hs : MeasurableSet s) (u : ℝ → C.inter) :
    C.meanENormFst θ p₀ (s.indicator u) =
      eLpNorm (fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖) p₀ (multHaar.restrict s) := by
  rw [meanENormFst_def, ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  congr 1 with t
  by_cases ht : t ∈ s <;> simp [ht]

/-- The second weighted norm of the restriction of `u` to a measurable set `s` is the weighted
`L^{p₁}` norm of `u` for `dt / t` restricted to `s`. -/
theorem meanENormSnd_indicator {s : Set ℝ} (hs : MeasurableSet s) (u : ℝ → C.inter) :
    C.meanENormSnd θ p₁ (s.indicator u) =
      eLpNorm (fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖) p₁ (multHaar.restrict s) := by
  rw [meanENormSnd_def, ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  congr 1 with t
  by_cases ht : t ∈ s <;> simp [ht]

/-- Restricting `u` to a measurable set does not increase its first weighted norm. -/
theorem meanENormFst_indicator_le {s : Set ℝ} (hs : MeasurableSet s) (u : ℝ → C.inter) :
    C.meanENormFst θ p₀ (s.indicator u) ≤ C.meanENormFst θ p₀ u :=
  (meanENormFst_indicator hs u).trans_le (eLpNorm_restrict_le _ _ _ _)

/-- Restricting `u` to a measurable set does not increase its second weighted norm. -/
theorem meanENormSnd_indicator_le {s : Set ℝ} (hs : MeasurableSet s) (u : ℝ → C.inter) :
    C.meanENormSnd θ p₁ (s.indicator u) ≤ C.meanENormSnd θ p₁ u :=
  (meanENormSnd_indicator hs u).trans_le (eLpNorm_restrict_le _ _ _ _)

/-- The first weighted norm of the restriction of `u` to a measurable set is monotone in the
set. -/
theorem meanENormFst_indicator_mono {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (u : ℝ → C.inter) :
    C.meanENormFst θ p₀ (s.indicator u) ≤ C.meanENormFst θ p₀ (t.indicator u) := by
  rw [meanENormFst_indicator hs, meanENormFst_indicator ht]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl)

/-- The second weighted norm of the restriction of `u` to a measurable set is monotone in the
set. -/
theorem meanENormSnd_indicator_mono {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (u : ℝ → C.inter) :
    C.meanENormSnd θ p₁ (s.indicator u) ≤ C.meanENormSnd θ p₁ (t.indicator u) := by
  rw [meanENormSnd_indicator hs, meanENormSnd_indicator ht]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl)

/-- For a finite exponent `p₀`, the first weighted norm of the part of `u` outside
`[1 / (n + 1), n + 1]` tends to zero as `n → ∞`. -/
theorem tendsto_meanENormFst_indicator_compl_Icc (hp₀ : p₀ ≠ ⊤)
    (h₀ : C.meanENormFst θ p₀ u < ⊤) :
    Tendsto (fun n : ℕ ↦ C.meanENormFst θ p₀
      ((Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1))ᶜ.indicator u)) atTop (𝓝 0) := by
  simp only [meanENormFst_indicator measurableSet_Icc.compl]
  rw [meanENormFst_def] at h₀
  rcases eq_or_ne p₀ 0 with rfl | hp0
  · exact tendsto_const_nhds.congr fun _ ↦
      (eLpNorm_exponent_zero (aestronglyMeasurable_of_eLpNorm_lt_top h₀).restrict).symm
  exact tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp₀
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 h₀)
    (.of_forall fun _ ↦ measurableSet_Icc.compl.nullMeasurableSet)
    (ae_eventually_mem_Icc_inv_natCast_add_one_multHaar.mono fun _ ht ↦
      ht.mono fun _ h ↦ notMem_compl_iff.2 h)

/-- For a finite exponent `p₁`, the second weighted norm of the part of `u` outside
`[1 / (n + 1), n + 1]` tends to zero as `n → ∞`. -/
theorem tendsto_meanENormSnd_indicator_compl_Icc (hp₁ : p₁ ≠ ⊤)
    (h₁ : C.meanENormSnd θ p₁ u < ⊤) :
    Tendsto (fun n : ℕ ↦ C.meanENormSnd θ p₁
      ((Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1))ᶜ.indicator u)) atTop (𝓝 0) := by
  simp only [meanENormSnd_indicator measurableSet_Icc.compl]
  rw [meanENormSnd_def] at h₁
  rcases eq_or_ne p₁ 0 with rfl | hp0
  · exact tendsto_const_nhds.congr fun _ ↦
      (eLpNorm_exponent_zero (aestronglyMeasurable_of_eLpNorm_lt_top h₁).restrict).symm
  exact tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp₁
    ((memLp_iff_eLpNorm_of_ne_zero hp0).2 h₁)
    (.of_forall fun _ ↦ measurableSet_Icc.compl.nullMeasurableSet)
    (ae_eventually_mem_Icc_inv_natCast_add_one_multHaar.mono fun _ ht ↦
      ht.mono fun _ h ↦ notMem_compl_iff.2 h)

end Truncation

/-! ### Pointwise convergence of series of representations -/

section Summable

variable {C} [CompleteSpace C.inter] {θ : ℝ} {p₀ p₁ : ℝ≥0∞}

/-- For `1 ≤ p₀, p₁` and a complete intersection, if the two weighted norms of strongly measurable
intersection-valued functions `u n` have finite sums, then the series `∑ n, u n t` converges in
`X₀ ∩ X₁` for almost every `t`. -/
theorem ae_summable_of_tsum_meanENorm_ne_top (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {u : ℕ → ℝ → C.inter} (hu : ∀ n, AEStronglyMeasurable (u n) multHaar)
    (h₀ : ∑' n, C.meanENormFst θ p₀ (u n) ≠ ⊤) (h₁ : ∑' n, C.meanENormSnd θ p₁ (u n) ≠ ⊤) :
    ∀ᵐ t ∂multHaar, Summable fun n ↦ u n t := by
  filter_upwards [ae_pos_multHaar,
    ae_tsum_lt_top_of_eLpNorm_le hp₀ (d := fun n t ↦ ‖t ^ (-θ) * ‖C.interFst (u n t)‖‖ₑ) h₀
      fun n ↦ (eLpNorm_eNorm _ (aestronglyMeasurable_rpow_mul_norm_interFst (hu n) _)).le,
    ae_tsum_lt_top_of_eLpNorm_le hp₁ (d := fun n t ↦ ‖t ^ (1 - θ) * ‖C.interSnd (u n t)‖‖ₑ) h₁
      fun n ↦ (eLpNorm_eNorm _ (aestronglyMeasurable_rpow_mul_norm_interSnd (hu n) _)).le]
    with t ht hf₀ hf₁
  -- Removing the weights: `t ^ a ‖t ^ b r‖ = r` for `r ≥ 0` and `a + b = 0`.
  have hw {a b : ℝ} (hab : a + b = 0) {r : ℝ} (hr : 0 ≤ r) :
      ENNReal.ofReal (t ^ a) * ‖t ^ b * r‖ₑ = ENNReal.ofReal r := by
    rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le b) hr),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le a), ← mul_assoc, ← Real.rpow_add ht, hab,
      Real.rpow_zero, one_mul]
  have hle (v : C.inter) : ‖v‖ₑ ≤ ENNReal.ofReal (t ^ θ) * ‖t ^ (-θ) * ‖C.interFst v‖‖ₑ +
      ENNReal.ofReal (t ^ (θ - 1)) * ‖t ^ (1 - θ) * ‖C.interSnd v‖‖ₑ := by
    rw [hw (add_neg_cancel θ) (norm_nonneg _), hw (by ring) (norm_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [C.norm_inter, interFst_apply, interSnd_apply]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  refine Summable.of_eNorm (ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ hle (u n t)))
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₀.ne,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₁.ne⟩

end Summable

/-! ### Mean representations and the second mean -/

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T1Space V]

/-- A function `u : ℝ → X₀ ∩ X₁` is a **mean representation** of `x ∈ X₀ + X₁` if it is strongly
measurable for `dt / t` and `x = ∫ u(t) dt / t` as a Bochner integral in the sum space. -/
def IsMeanRepresentation (u : ℝ → C.inter) (x : C.SumSpace) : Prop :=
  AEStronglyMeasurable u multHaar ∧ Integrable (fun t ↦ C.fstToSum (C.interFst (u t))) multHaar ∧
    ∫ t, C.fstToSum (C.interFst (u t)) ∂multHaar = x

/-- The **Lions–Peetre second mean** of `x ∈ X₀ + X₁`: the infimum, over all mean representations
`x = ∫ u(t) dt / t`, of the larger of the two weighted norms `‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and
`‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}`. -/
def secondMean (θ : ℝ) (p₀ p₁ : ℝ≥0∞) (x : C.SumSpace) : ℝ≥0∞ :=
  ⨅ (u : ℝ → C.inter) (_ : C.IsMeanRepresentation u x),
    max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u)

variable {C} {θ : ℝ} {p₀ p₁ : ℝ≥0∞} {u v : ℝ → C.inter} {x y : C.SumSpace}

theorem isMeanRepresentation_iff : C.IsMeanRepresentation u x ↔
    AEStronglyMeasurable u multHaar ∧
      Integrable (fun t ↦ C.fstToSum (C.interFst (u t))) multHaar ∧
      ∫ t, C.fstToSum (C.interFst (u t)) ∂multHaar = x :=
  Iff.rfl

theorem secondMean_def (θ : ℝ) (p₀ p₁ : ℝ≥0∞) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x = ⨅ (u : ℝ → C.inter) (_ : C.IsMeanRepresentation u x),
      max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u) :=
  (rfl)

namespace IsMeanRepresentation

theorem aestronglyMeasurable (hu : C.IsMeanRepresentation u x) :
    AEStronglyMeasurable u multHaar :=
  hu.1

theorem integrable (hu : C.IsMeanRepresentation u x) :
    Integrable (fun t ↦ C.fstToSum (C.interFst (u t))) multHaar :=
  hu.2.1

theorem integral_eq (hu : C.IsMeanRepresentation u x) :
    ∫ t, C.fstToSum (C.interFst (u t)) ∂multHaar = x :=
  hu.2.2

/-- A mean representation that vanishes almost everywhere represents zero. -/
theorem eq_zero_of_ae_eq_zero (hu : C.IsMeanRepresentation u x) (h0 : u =ᵐ[multHaar] 0) :
    x = 0 := by
  rw [← hu.integral_eq, integral_congr_ae (h0.mono fun t ht ↦ by simp [ht] :
    (fun t ↦ C.fstToSum (C.interFst (u t))) =ᵐ[multHaar] 0), integral_zero']

theorem zero : C.IsMeanRepresentation 0 0 :=
  ⟨aestronglyMeasurable_const, by
    simp only [Pi.zero_apply, map_zero]
    exact integrable_zero ℝ C.SumSpace multHaar, by simp⟩

theorem add (hu : C.IsMeanRepresentation u x) (hv : C.IsMeanRepresentation v y) :
    C.IsMeanRepresentation (u + v) (x + y) := by
  have h : (fun t ↦ C.fstToSum (C.interFst ((u + v) t))) =
      (fun t ↦ C.fstToSum (C.interFst (u t))) + fun t ↦ C.fstToSum (C.interFst (v t)) := by
    ext t
    simp
  refine ⟨hu.1.add hv.1, h ▸ hu.integrable.add hv.integrable, ?_⟩
  rw [h, integral_add' hu.integrable hv.integrable, hu.integral_eq, hv.integral_eq]

theorem smul (hu : C.IsMeanRepresentation u x) (c : 𝕜) :
    C.IsMeanRepresentation (c • u) (c • x) := by
  have h : (fun t ↦ C.fstToSum (C.interFst ((c • u) t))) =
      fun t ↦ c • C.fstToSum (C.interFst (u t)) := by
    ext t
    simp
  refine ⟨hu.1.const_smul c, h ▸ hu.integrable.smul c, ?_⟩
  rw [h, integral_smul, hu.integral_eq]

theorem neg (hu : C.IsMeanRepresentation u x) : C.IsMeanRepresentation (-u) (-x) := by
  convert hu.smul (-1 : 𝕜) using 1 <;> exact (neg_one_smul 𝕜 _).symm

/-- Dilation: if `u` represents `x`, so does `t ↦ u (c * t)` for every `c > 0`, since `dt / t` is
invariant under `t ↦ c * t`. -/
theorem comp_mul_left (hu : C.IsMeanRepresentation u x) {c : ℝ} (hc : 0 < c) :
    C.IsMeanRepresentation (fun t ↦ u (c * t)) x := by
  have hmp : MeasurePreserving (c * ·) multHaar multHaar :=
    ⟨measurable_const_mul c, map_multHaar_mul_left hc⟩
  have hemb := measurableEmbedding_mulLeft₀ hc.ne'
  refine ⟨hu.aestronglyMeasurable.comp_measurePreserving hmp,
    (hmp.integrable_comp_emb hemb).2 hu.integrable, ?_⟩
  rw [hmp.integral_comp hemb (fun s ↦ C.fstToSum (C.interFst (u s))), hu.integral_eq]

/-- The restriction of a mean representation to a measurable set `s` represents the integral of
the representation over `s`. -/
theorem indicator (hu : C.IsMeanRepresentation u x) {s : Set ℝ}
    (hs : MeasurableSet s) :
    C.IsMeanRepresentation (s.indicator u)
      (∫ t in s, C.fstToSum (C.interFst (u t)) ∂multHaar) := by
  have h : (fun t ↦ C.fstToSum (C.interFst (s.indicator u t))) =
      s.indicator fun t ↦ C.fstToSum (C.interFst (u t)) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  refine ⟨hu.aestronglyMeasurable.indicator hs, h ▸ hu.integrable.indicator hs, ?_⟩
  rw [h, integral_indicator hs]

/-- **Splitting a mean representation.** If `u` represents `x` and `s` is measurable, then
`x = x₀ + x₁` with `‖x₀‖_{X₀} ≤ ∫_s ‖u‖_{X₀} dt / t` and `‖x₁‖_{X₁} ≤ ∫_{sᶜ} ‖u‖_{X₁} dt / t`,
provided both integrals are finite. -/
theorem exists_decomposition_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hu : C.IsMeanRepresentation u x) {s : Set ℝ} (hs : MeasurableSet s)
    (h₀ : ∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar ≠ ∞)
    (h₁ : ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar ≠ ∞) :
    ∃ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = x ∧
      ‖x₀‖ₑ ≤ ∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar ∧
      ‖x₁‖ₑ ≤ ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar := by
  have hi₀ : IntegrableOn (fun r ↦ C.interFst (u r)) s multHaar :=
    ⟨C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h₀)⟩
  have hi₁ : IntegrableOn (fun r ↦ C.interSnd (u r)) sᶜ multHaar :=
    ⟨C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h₁)⟩
  refine ⟨∫ r in s, C.interFst (u r) ∂multHaar, ∫ r in sᶜ, C.interSnd (u r) ∂multHaar,
    ?_, eNorm_integral_le_lintegral_eNorm _, eNorm_integral_le_lintegral_eNorm _⟩
  have hfst := (C.fstToSum.restrictScalars ℝ).integral_comp_comm hi₀
  have hsnd := (C.sndToSum.restrictScalars ℝ).integral_comp_comm hi₁
  simp only [ContinuousLinearMap.coe_restrictScalars', ← C.fstToSum_interFst] at hfst hsnd
  rw [← hfst, ← hsnd]
  exact (integral_add_compl hs hu.integrable).trans hu.integral_eq

/-- A finite sum of mean representations represents the sum of the represented elements. -/
theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℝ → C.inter} {z : ι → C.SumSpace}
    (hw : ∀ i ∈ s, C.IsMeanRepresentation (w i) (z i)) :
    C.IsMeanRepresentation (∑ i ∈ s, w i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hw i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))

end IsMeanRepresentation

/-! ### Basic properties of the second mean -/

theorem secondMean_le (hu : C.IsMeanRepresentation u x) :
    C.secondMean θ p₀ p₁ x ≤ max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u) :=
  iInf₂_le u hu

theorem le_secondMean {c : ℝ≥0∞}
    (h : ∀ u, C.IsMeanRepresentation u x →
      c ≤ max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u)) :
    c ≤ C.secondMean θ p₀ p₁ x :=
  le_iInf₂ h

/-- If the second mean of `x` is less than `c`, then `x` has a mean representation whose two
weighted norms are less than `c`. -/
theorem exists_isMeanRepresentation_max_lt {c : ℝ≥0∞} (h : C.secondMean θ p₀ p₁ x < c) :
    ∃ u, C.IsMeanRepresentation u x ∧ max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u) < c := by
  rw [secondMean_def] at h
  obtain ⟨u, hu⟩ := iInf_lt_iff.1 h
  obtain ⟨hu, hlt⟩ := iInf_lt_iff.1 hu
  exact ⟨u, hu, hlt⟩

/-- **Balanced representations.** If the second mean of `x` is less than `c > 0`, then for every
`N > 0` and all `r₀, r₁` with `(1 - θ) r₀ + θ r₁ = 1`, a dilation of a nearly optimal
representation of `x` has weighted norms at most `N (c / N) ^ r₀` and `N (c / N) ^ r₁`. -/
theorem exists_isMeanRepresentation_meanENorm_le_mul_div_rpow {c N r₀ r₁ : ℝ}
    (hc : 0 < c) (hN : 0 < N) (hr : (1 - θ) * r₀ + θ * r₁ = 1)
    (hx : C.secondMean θ p₀ p₁ x < ENNReal.ofReal c) :
    ∃ u, C.IsMeanRepresentation u x ∧
      C.meanENormFst θ p₀ u ≤ ENNReal.ofReal (N * (c / N) ^ r₀) ∧
      C.meanENormSnd θ p₁ u ≤ ENNReal.ofReal (N * (c / N) ^ r₁) := by
  obtain ⟨u, hu, hmax⟩ := exists_isMeanRepresentation_max_lt hx
  let d := (c / N) ^ (r₀ - r₁)
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos hc hN) _
  have hpow (a r : ℝ) (har : (r₀ - r₁) * a + 1 = r) :
      d ^ a * c = N * (c / N) ^ r := by
    rw [← Real.rpow_mul (div_pos hc hN).le, ← har,
      Real.rpow_add_one (div_pos hc hN).ne']
    field_simp
  have h₀ : d ^ θ * c = N * (c / N) ^ r₀ := hpow θ r₀ (by nlinarith [hr])
  have h₁ : d ^ (θ - 1) * c = N * (c / N) ^ r₁ := hpow (θ - 1) r₁ (by nlinarith [hr])
  refine ⟨_, hu.comp_mul_left hd, ?_, ?_⟩
  · rw [meanENormFst_comp_mul_left _ hd, ← h₀, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (le_max_left _ _).trans hmax.le
  · rw [meanENormSnd_comp_mul_left _ hd, ← h₁, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (le_max_right _ _).trans hmax.le

@[simp]
theorem secondMean_zero : C.secondMean θ p₀ p₁ 0 = 0 :=
  nonpos_iff_eq_zero.1 ((secondMean_le IsMeanRepresentation.zero).trans_eq (by simp))

theorem secondMean_smul_le (c : 𝕜) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ (c • x) ≤ ‖c‖ₑ * C.secondMean θ p₀ p₁ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc0 : ‖c‖ₑ ≠ 0 := by simpa using hc
  rw [mul_comm, ← ENNReal.div_le_iff hc0 eNorm_ne_top]
  refine le_secondMean fun u hu ↦ ?_
  rw [ENNReal.div_le_iff hc0 eNorm_ne_top, mul_comm, mul_max_of_nonneg _ _ zero_le]
  simpa only [meanENormFst_smul, meanENormSnd_smul] using secondMean_le (hu.smul c)

/-- The second mean is absolutely homogeneous. -/
theorem secondMean_smul (c : 𝕜) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ (c • x) = ‖c‖ₑ * C.secondMean θ p₀ p₁ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm (secondMean_smul_le c x) ?_
  calc ‖c‖ₑ * C.secondMean θ p₀ p₁ x = ‖c‖ₑ * C.secondMean θ p₀ p₁ (c⁻¹ • c • x) := by
        rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * C.secondMean θ p₀ p₁ (c • x)) := by
        gcongr
        exact secondMean_smul_le _ _
    _ = C.secondMean θ p₀ p₁ (c • x) := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

@[simp]
theorem secondMean_neg (x : C.SumSpace) : C.secondMean θ p₀ p₁ (-x) = C.secondMean θ p₀ p₁ x := by
  simpa using secondMean_smul (θ := θ) (p₀ := p₀) (p₁ := p₁) (-1 : 𝕜) x

/-- The second mean is subadditive for `1 ≤ p₀, p₁`. -/
theorem secondMean_add_le (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (x y : C.SumSpace) :
    C.secondMean θ p₀ p₁ (x + y) ≤ C.secondMean θ p₀ p₁ x + C.secondMean θ p₀ p₁ y := by
  refine ENNReal.le_iInf_add_iInf fun u v ↦ ?_
  by_cases hu : C.IsMeanRepresentation u x
  · by_cases hv : C.IsMeanRepresentation v y
    · rw [iInf_pos hu, iInf_pos hv]
      refine (secondMean_le (hu.add hv)).trans ?_
      refine (max_le_max (meanENormFst_add_le hp₀ hu.1 hv.1)
        (meanENormSnd_add_le hp₁ hu.1 hv.1)).trans max_add_add_le_max_add_max
    · simp [iInf_neg hv]
  · simp [iInf_neg hu]

/-! ### Balancing the two weighted norms -/

/-- **Balancing by dilation.** For `0 < θ < 1` and nonzero exponents, the second mean of `x` is
at most the geometric mean `‖t ^ (-θ) u‖_{p₀} ^ (1 - θ) ‖t ^ (1 - θ) u‖_{p₁} ^ θ` of the weighted
norms of any mean representation `u` of `x`: dilating `u` by `c > 0` multiplies the two weighted
norms by `c ^ θ` and `c ^ (θ - 1)`, and a suitable `c` makes them equal. -/
theorem secondMean_le_rpow_mul_rpow (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hu : C.IsMeanRepresentation u x) :
    C.secondMean θ p₀ p₁ x ≤ C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  -- If one weighted norm vanishes, the representation vanishes, and so does `x`.
  rcases eq_or_ne (C.meanENormFst θ p₀ u) 0 with hA0 | hA0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff hp₀).1 hA0), secondMean_zero]
    exact zero_le
  rcases eq_or_ne (C.meanENormSnd θ p₁ u) 0 with hB0 | hB0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormSnd_eq_zero_iff hp₁).1 hB0), secondMean_zero]
    exact zero_le
  -- If one weighted norm is infinite, so is the geometric mean.
  rcases eq_or_ne (C.meanENormFst θ p₀ u) ⊤ with hAt | hAt
  · rw [hAt, ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul fun h ↦ ?_]
    · exact le_top
    rcases ENNReal.rpow_eq_zero_iff.1 h with h | h
    exacts [hB0 h.1, by linarith [h.2]]
  rcases eq_or_ne (C.meanENormSnd θ p₁ u) ⊤ with hBt | hBt
  · rw [hBt, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top fun h ↦ ?_]
    · exact le_top
    rcases ENNReal.rpow_eq_zero_iff.1 h with h | h
    exacts [hA0 h.1, by linarith [h.2]]
  -- Otherwise dilate by `c = b / a` to make both weighted norms equal to the geometric mean.
  obtain ⟨a, ha, hAa⟩ : ∃ a : ℝ, 0 < a ∧ C.meanENormFst θ p₀ u = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_pos hA0 hAt, (ENNReal.ofReal_toReal hAt).symm⟩
  obtain ⟨b, hb, hBb⟩ : ∃ b : ℝ, 0 < b ∧ C.meanENormSnd θ p₁ u = ENNReal.ofReal b :=
    ⟨_, ENNReal.toReal_pos hB0 hBt, (ENNReal.ofReal_toReal hBt).symm⟩
  have hc : 0 < b / a := div_pos hb ha
  have h₀ : (b / a) ^ θ * a = a ^ (1 - θ) * b ^ θ := by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha, Real.rpow_one]
    field_simp
  have h₁ : (b / a) ^ (θ - 1) * b = a ^ (1 - θ) * b ^ θ := by
    rw [Real.div_rpow hb.le ha.le, Real.rpow_sub_one hb.ne', Real.rpow_sub_one ha.ne',
      Real.rpow_sub ha, Real.rpow_one]
    field_simp
  calc C.secondMean θ p₀ p₁ x
      ≤ max (C.meanENormFst θ p₀ fun t ↦ u (b / a * t))
          (C.meanENormSnd θ p₁ fun t ↦ u (b / a * t)) :=
        secondMean_le (hu.comp_mul_left hc)
    _ = ENNReal.ofReal (a ^ (1 - θ) * b ^ θ) := by
        rw [meanENormFst_comp_mul_left _ hc, meanENormSnd_comp_mul_left _ hc, hAa, hBb,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h₀, h₁,
          max_self]
    _ = C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ := by
        rw [hAa, hBb, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg ha.le (by linarith),
          ENNReal.ofReal_rpow_of_nonneg hb.le hθ0.le]

/-- For `0 < θ < 1` and nonzero exponents, the second mean is also the infimum over mean
representations of the geometric means `‖t ^ (-θ) u‖_{p₀} ^ (1 - θ) ‖t ^ (1 - θ) u‖_{p₁} ^ θ`
of the two weighted norms. -/
theorem secondMean_eq_iInf_mul (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x = ⨅ (u : ℝ → C.inter) (_ : C.IsMeanRepresentation u x),
      C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ secondMean_le_rpow_mul_rpow hθ hp₀ hp₁ hu)
    (iInf₂_mono fun u _ ↦ ?_)
  -- A weighted geometric mean is at most the maximum.
  set M := max (C.meanENormFst θ p₀ u) (C.meanENormSnd θ p₁ u)
  calc C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ ≤ M ^ (1 - θ) * M ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) (by linarith [hθ.2]))
          (ENNReal.rpow_le_rpow (le_max_right _ _) hθ.1.le)
    _ = M := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith [hθ.2]) hθ.1.le, sub_add_cancel,
          ENNReal.rpow_one]

/-- **Representations with prescribed weighted norms.** Let `0 < θ < 1`, let the exponents be
nonzero, and let `r₀, r₁ > 0` with `(1 - θ) r₀ + θ r₁ = 1`. If the second mean of `x` is less than
`s`, then `x` has a mean representation whose weighted norms are at most `s ^ r₀` and `s ^ r₁`.
Dilating a representation leaves the geometric mean of its weighted norms unchanged and moves the
ratio between them freely; for `r₀ = r₁ = 1` this is the defining property of the infimum. -/
theorem exists_isMeanRepresentation_meanENorm_le_rpow (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0)
    (hp₁ : p₁ ≠ 0) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr : (1 - θ) * r₀ + θ * r₁ = 1) {s : ℝ≥0∞} (hs : C.secondMean θ p₀ p₁ x < s) :
    ∃ u, C.IsMeanRepresentation u x ∧ C.meanENormFst θ p₀ u ≤ s ^ r₀ ∧
      C.meanENormSnd θ p₁ u ≤ s ^ r₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨u, hu, hus⟩ : ∃ u, C.IsMeanRepresentation u x ∧
      C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ < s := by
    simpa only [secondMean_eq_iInf_mul ⟨hθ0, hθ1⟩ hp₀ hp₁, iInf_lt_iff, exists_prop] using hs
  -- If one weighted norm vanishes, then `x = 0`, represented by `0`.
  have hzero (hx : x = 0) : ∃ u, C.IsMeanRepresentation u x ∧ C.meanENormFst θ p₀ u ≤ s ^ r₀ ∧
      C.meanENormSnd θ p₁ u ≤ s ^ r₁ :=
    ⟨0, hx ▸ IsMeanRepresentation.zero, by simp, by simp⟩
  rcases eq_or_ne (C.meanENormFst θ p₀ u) 0 with hA0 | hA0
  · exact hzero (hu.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff hp₀).1 hA0))
  rcases eq_or_ne (C.meanENormSnd θ p₁ u) 0 with hB0 | hB0
  · exact hzero (hu.eq_zero_of_ae_eq_zero ((meanENormSnd_eq_zero_iff hp₁).1 hB0))
  -- Both weighted norms are finite, since their geometric mean is.
  have hAt : C.meanENormFst θ p₀ u ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.top_rpow_of_pos (by linarith),
      ENNReal.top_mul (by simp [ENNReal.rpow_eq_zero_iff, hB0, hθ0.not_gt])] at hus
    exact not_top_lt hus
  have hBt : C.meanENormSnd θ p₁ u ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top
      (by simp [ENNReal.rpow_eq_zero_iff, hA0, (sub_pos.2 hθ1).not_gt])] at hus
    exact not_top_lt hus
  obtain ⟨a, ha, hAa⟩ : ∃ a : ℝ, 0 < a ∧ C.meanENormFst θ p₀ u = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_pos hA0 hAt, (ENNReal.ofReal_toReal hAt).symm⟩
  obtain ⟨b, hb, hBb⟩ : ∃ b : ℝ, 0 < b ∧ C.meanENormSnd θ p₁ u = ENNReal.ofReal b :=
    ⟨_, ENNReal.toReal_pos hB0 hBt, (ENNReal.ofReal_toReal hBt).symm⟩
  have hms : ENNReal.ofReal (a ^ (1 - θ) * b ^ θ) < s := by
    rwa [hAa, hBb, ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hb,
      ← ENNReal.ofReal_mul (by positivity)] at hus
  -- Dilate `u` so that its weighted norms become `m ^ r₀` and `m ^ r₁`, where `m < s`.
  obtain ⟨c, hc, h₀, h₁⟩ := Real.exists_rpow_mul_eq_geomMean_rpow ha hb hθ0 hr
  refine ⟨fun t ↦ u (c * t), hu.comp_mul_left hc, ?_, ?_⟩
  · rw [meanENormFst_comp_mul_left _ hc, hAa, ← ENNReal.ofReal_mul (by positivity), h₀,
      ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.rpow_le_rpow hms.le hr₀.le
  · rw [meanENormSnd_comp_mul_left _ hc, hBb, ← ENNReal.ofReal_mul (by positivity), h₁,
      ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.rpow_le_rpow hms.le hr₁.le

/-! ### Comparison with the sum norm -/

/-- The sum norm of an element is at most `c_{1-θ,q₀}` times the first plus `c_{1-θ,q₁}` times the
second weighted norm of any of its mean representations. -/
theorem eNorm_le_of_isMeanRepresentation {q₀ q₁ : ℝ≥0∞}
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] (hu : C.IsMeanRepresentation u x) :
    ‖x‖ₑ ≤ kMethodConst (1 - θ) q₀ * C.meanENormFst θ p₀ u +
      kMethodConst (1 - θ) q₁ * C.meanENormSnd θ p₁ u := by
  rw [← hu.integral_eq]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_fstToSum_interFst_le hu.1)

/-- **The sum norm is dominated by the second mean**: for `0 < θ < 1` and conjugate pairs
`(p₀, q₀)`, `(p₁, q₁)`, `‖x‖ ≤ (c_{1-θ,q₀} + c_{1-θ,q₁}) S(x)`. -/
theorem eNorm_le_secondMean (hθ : θ ∈ Ioo 0 1) {q₀ q₁ : ℝ≥0∞} [p₀.HolderConjugate q₀]
    [p₁.HolderConjugate q₁] (x : C.SumSpace) :
    ‖x‖ₑ ≤ (kMethodConst (1 - θ) q₀ + kMethodConst (1 - θ) q₁) * C.secondMean θ p₀ p₁ x := by
  have hc0 : kMethodConst (1 - θ) q₀ + kMethodConst (1 - θ) q₁ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.2 (kMethodConst_ne_zero _
      (ENNReal.HolderConjugate.ne_zero q₀ p₀))) zero_le).ne'
  have hct := kMethodConst_one_sub_add_ne_top hθ q₀ q₁
  rw [mul_comm, ← ENNReal.div_le_iff hc0 hct]
  refine le_secondMean fun u hu ↦ ?_
  rw [ENNReal.div_le_iff hc0 hct, mul_comm, add_mul]
  refine (eNorm_le_of_isMeanRepresentation (θ := θ) (p₀ := p₀) (p₁ := p₁) (q₀ := q₀) (q₁ := q₁)
    hu).trans (add_le_add ?_ ?_) <;> gcongr
  exacts [le_max_left _ _, le_max_right _ _]

/-- For `0 < θ < 1` and `1 ≤ p₀, p₁`, the second mean is definite. -/
@[simp]
theorem secondMean_eq_zero_iff (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {x : C.SumSpace} : C.secondMean θ p₀ p₁ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ secondMean_zero⟩
  have := ENNReal.HolderConjugate.conjExponent hp₀
  have := ENNReal.HolderConjugate.conjExponent hp₁
  have hx := eNorm_le_secondMean (C := C) (p₀ := p₀) (p₁ := p₁) (q₀ := p₀.conjExponent)
    (q₁ := p₁.conjExponent) hθ x
  rw [h, mul_zero, nonpos_iff_eq_zero, ← ofReal_norm, ENNReal.ofReal_eq_zero] at hx
  exact norm_le_zero_iff.1 hx

/-! ### Elements of the intersection -/

/-- An element `v` of the intersection, viewed in the sum space, is represented by `v` times the
indicator of any measurable set of measure one for `dt / t`. -/
theorem isMeanRepresentation_indicator [CompleteSpace X₀] [CompleteSpace X₁] {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : multHaar s = 1) (v : C.inter) :
    C.IsMeanRepresentation (s.indicator fun _ ↦ v) (C.fstToSum (C.interFst v)) := by
  have h : (fun t ↦ C.fstToSum (C.interFst (s.indicator (fun _ ↦ v) t))) =
      s.indicator fun _ ↦ C.fstToSum (C.interFst v) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  refine ⟨aestronglyMeasurable_const.indicator hs, ?_, ?_⟩
  · rw [h]
    exact (integrableOn_const (C := C.fstToSum (C.interFst v)) (hμs ▸ ENNReal.one_ne_top)
      eNorm_ne_top).integrable_indicator hs
  · rw [h, integral_indicator_const _ hs, measureReal_def, hμs, ENNReal.toReal_one, one_smul]

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T1Space V] in
/-- The first weighted norm of `v` times the indicator of `[1, e]` is at most `‖v‖_{X₀}` for
`θ ≥ 0`, since `t ^ (-θ) ≤ 1` on that interval. -/
private theorem meanENormFst_indicator_Icc_exp_le (hθ : 0 ≤ θ) (v : C.inter) :
    C.meanENormFst θ p₀ ((Icc (1 : ℝ) (Real.exp 1)).indicator fun _ ↦ v) ≤ ‖C.interFst v‖ₑ := by
  refine (eLpNorm_mono_ae_real (g := (Icc (1 : ℝ) (Real.exp 1)).indicator fun _ ↦ ‖C.interFst v‖)
    (aestronglyMeasurable_rpow_mul_norm_interFst
      (aestronglyMeasurable_const.indicator measurableSet_Icc) _)
    (Eventually.of_forall fun t ↦ ?_)).trans
    ((eLpNorm_indicator_const_le _ _ measurableSet_Icc.nullMeasurableSet).trans_eq (by
      rw [multHaar_Icc_one_exp_one, ENNReal.one_rpow, mul_one, eNorm_norm]))
  by_cases ht : t ∈ Icc (1 : ℝ) (Real.exp 1)
  · have h1 : t ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.1 (by linarith)
    have h0 : 0 ≤ t ^ (-θ) := Real.rpow_nonneg (zero_le_one.trans ht.1) _
    simp only [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg h0, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · simp [ht]

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T1Space V] in
/-- The second weighted norm of `v` times the indicator of `[1, e]` is at most `e ‖v‖_{X₁}` for
`θ ≥ 0`, since `t ^ (1 - θ) ≤ e` on that interval. -/
private theorem meanENormSnd_indicator_Icc_exp_le (hθ : 0 ≤ θ) (v : C.inter) :
    C.meanENormSnd θ p₁ ((Icc (1 : ℝ) (Real.exp 1)).indicator fun _ ↦ v) ≤
      ENNReal.ofReal (Real.exp 1) * ‖C.interSnd v‖ₑ := by
  refine (eLpNorm_mono_ae_real
    (g := (Icc (1 : ℝ) (Real.exp 1)).indicator fun _ ↦ Real.exp 1 * ‖C.interSnd v‖)
    (aestronglyMeasurable_rpow_mul_norm_interSnd
      (aestronglyMeasurable_const.indicator measurableSet_Icc) _)
    (Eventually.of_forall fun t ↦ ?_)).trans
    ((eLpNorm_indicator_const_le _ _ measurableSet_Icc.nullMeasurableSet).trans_eq (by
      simp [multHaar_Icc_one_exp_one, eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos 1).le]))
  by_cases ht : t ∈ Icc (1 : ℝ) (Real.exp 1)
  · have h1 : t ^ (1 - θ) ≤ Real.exp 1 :=
      (Real.rpow_le_rpow_of_exponent_le ht.1 (by linarith : 1 - θ ≤ 1)).trans
        ((Real.rpow_one t).trans_le ht.2)
    have h0 : 0 ≤ t ^ (1 - θ) := Real.rpow_nonneg (zero_le_one.trans ht.1) _
    simp only [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg h0, norm_norm]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · simp [ht]

/-- Every element `v` of the intersection, viewed in the sum space, has second mean at most
`e ‖v‖` for `0 ≤ θ ≤ 1`: it is represented by `v` times the indicator of `[1, e]`, an interval
of measure one for `dt / t`, on which the weights `t ^ (-θ)` and `t ^ (1 - θ)` are at most `1`
and `e`. -/
theorem secondMean_fstToSum_interFst_le [CompleteSpace X₀] [CompleteSpace X₁] (hθ : θ ∈ Icc 0 1)
    (v : C.inter) :
    C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst v)) ≤ ENNReal.ofReal (Real.exp 1) * ‖v‖ₑ := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine (secondMean_le (isMeanRepresentation_indicator measurableSet_Icc
    multHaar_Icc_one_exp_one v)).trans (max_le
      ((meanENormFst_indicator_Icc_exp_le hθ.1 v).trans ?_)
      ((meanENormSnd_indicator_Icc_exp_le hθ.1 v).trans ?_))
  · calc ‖C.interFst v‖ₑ ≤ ‖v‖ₑ := by
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (C.norm_interFst_le v)
      _ ≤ ENNReal.ofReal (Real.exp 1) * ‖v‖ₑ :=
          le_mul_of_one_le_left zero_le (by simp [he])
  · gcongr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (C.norm_interSnd_le v)

/-- **The interpolation inequality for the second mean.** For `0 < θ < 1` and nonzero exponents,
every element `v` of the intersection, viewed in the sum space, has second mean at most
`e ^ θ ‖v‖_{X₀} ^ (1 - θ) ‖v‖_{X₁} ^ θ`. -/
theorem secondMean_fstToSum_interFst_le_rpow_mul_rpow [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (v : C.inter) :
    C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst v)) ≤
      ENNReal.ofReal (Real.exp θ) * (‖C.interFst v‖ₑ ^ (1 - θ) * ‖C.interSnd v‖ₑ ^ θ) := by
  refine (secondMean_le_rpow_mul_rpow hθ hp₀ hp₁ (isMeanRepresentation_indicator
    measurableSet_Icc multHaar_Icc_one_exp_one v)).trans ?_
  calc _ ≤ ‖C.interFst v‖ₑ ^ (1 - θ) *
        (ENNReal.ofReal (Real.exp 1) * ‖C.interSnd v‖ₑ) ^ θ := by
        gcongr
        · exact sub_nonneg.2 hθ.2.le
        · exact meanENormFst_indicator_Icc_exp_le hθ.1.le v
        · exact hθ.1.le
        · exact meanENormSnd_indicator_Icc_exp_le hθ.1.le v
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos 1).le hθ.1.le, Real.exp_one_rpow]
        ring

/-- For `0 ≤ θ ≤ 1` and `1 ≤ p₀, p₁`, the second mean is continuous on the intersection: it is
subadditive and at most `e` times the norm of `X₀ ∩ X₁`, so it is `e`-Lipschitz there. -/
theorem continuous_secondMean_fstToSum_interFst [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Icc 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) :
    Continuous fun v : C.inter ↦ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst v)) := by
  refine continuous_of_le_add_edist (ENNReal.ofReal (Real.exp 1)) ENNReal.ofReal_ne_top
    fun v w ↦ ?_
  calc C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst v))
      ≤ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst w)) +
          C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst (v - w))) := by
        simpa only [map_sub, add_sub_cancel] using
          secondMean_add_le hp₀ hp₁ (C.fstToSum (C.interFst w))
            (C.fstToSum (C.interFst (v - w)))
    _ ≤ C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst w)) +
          ENNReal.ofReal (Real.exp 1) * edist v w := by
        rw [eDist_eq_eNorm_sub]
        gcongr
        exact secondMean_fstToSum_interFst_le hθ (v - w)

/-! ### Density of the intersection -/

section Density

/-- **Truncation of a mean representation.** For `0 < θ < 1` and nonzero `p₀, p₁`, at least one
of them finite, and a mean representation `u` of `x` with finite weighted norms, the integrals
`∫_{1 / (n + 1)}^{n + 1} u(t) dt / t` converge to `x` in the second mean. -/
theorem IsMeanRepresentation.tendsto_secondMean_sub_setIntegral_Icc (hθ : θ ∈ Ioo 0 1)
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p₀ ≠ ⊤ ∨ p₁ ≠ ⊤) (hu : C.IsMeanRepresentation u x)
    (h₀ : C.meanENormFst θ p₀ u < ⊤) (h₁ : C.meanENormSnd θ p₁ u < ⊤) :
    Tendsto (fun n : ℕ ↦ C.secondMean θ p₀ p₁
      (x - ∫ t in Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1), C.fstToSum (C.interFst (u t)) ∂multHaar))
      atTop (𝓝 0) := by
  set S : ℕ → Set ℝ := fun n ↦ Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
  have hS : ∀ n, MeasurableSet (S n)ᶜ := fun _ ↦ measurableSet_Icc.compl
  -- The part of `u` outside `S n` represents the difference.
  have hbound : ∀ n, C.secondMean θ p₀ p₁
      (x - ∫ t in S n, C.fstToSum (C.interFst (u t)) ∂multHaar) ≤
        C.meanENormFst θ p₀ ((S n)ᶜ.indicator u) ^ (1 - θ) *
          C.meanENormSnd θ p₁ ((S n)ᶜ.indicator u) ^ θ := by
    intro n
    refine secondMean_le_rpow_mul_rpow hθ hp₀ hp₁ ?_
    rw [indicator_compl, sub_eq_add_neg, sub_eq_add_neg]
    exact hu.add (hu.indicator measurableSet_Icc).neg
  -- The truncated parts are dominated by `u`, and at least one of their norms tends to zero.
  have hA : ∀ n, C.meanENormFst θ p₀ ((S n)ᶜ.indicator u) ≤ C.meanENormFst θ p₀ u := fun n ↦
    meanENormFst_indicator_le (hS n) u
  have hB : ∀ n, C.meanENormSnd θ p₁ ((S n)ᶜ.indicator u) ≤ C.meanENormSnd θ p₁ u := fun n ↦
    meanENormSnd_indicator_le (hS n) u
  have hθ₀ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hlim : Tendsto (fun n ↦ C.meanENormFst θ p₀ ((S n)ᶜ.indicator u) ^ (1 - θ) *
      C.meanENormSnd θ p₁ ((S n)ᶜ.indicator u) ^ θ) atTop (𝓝 0) := by
    rcases hp with hp | hp
    · exact ENNReal.tendsto_rpow_mul_rpow_of_tendsto_zero
        (tendsto_meanENormFst_indicator_compl_Icc hp h₀) (.of_forall hB) h₁.ne hθ₀ hθ.1.le
    · refine (ENNReal.tendsto_rpow_mul_rpow_of_tendsto_zero
        (tendsto_meanENormSnd_indicator_compl_Icc hp h₁) (.of_forall hA) h₀.ne hθ.1 hθ₀.le).congr
        fun n ↦ mul_comm _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound

/-- **Density of the intersection for the second mean** (Hytönen, van Neerven, Veraar and Weis,
Volume I, C.3.12). For `0 < θ < 1` and `1 ≤ p₀, p₁` with at least one exponent finite, every `x`
of finite second mean is approximated arbitrarily well in the second mean by elements of
`X₀ ∩ X₁`. -/
theorem exists_secondMean_sub_fstToSum_interFst_lt [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : p₀ ≠ ⊤ ∨ p₁ ≠ ⊤)
    (hx : C.secondMean θ p₀ p₁ x < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : C.inter, C.secondMean θ p₀ p₁ (x - C.fstToSum (C.interFst v)) < ε := by
  obtain ⟨u, hu, hfin⟩ := exists_isMeanRepresentation_max_lt hx
  have h₀ : C.meanENormFst θ p₀ u < ⊤ := (le_max_left _ _).trans_lt hfin
  have h₁ : C.meanENormSnd θ p₁ u < ⊤ := (le_max_right _ _).trans_lt hfin
  obtain ⟨n, hn⟩ := ((hu.tendsto_secondMean_sub_setIntegral_Icc hθ (one_pos.trans_le hp₀).ne'
    (one_pos.trans_le hp₁).ne' hp h₀ h₁).eventually
    (gt_mem_nhds hε)).exists
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨v, hv⟩ := exists_fstToSum_interFst_eq_integral
    (integrableOn_Icc_multHaar_of_memLp_rpow_mul_norm hp₀ hpos
      (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict
      (((memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp₀).ne').2
        (by rwa [meanENormFst_def] at h₀)).restrict _))
    (integrableOn_Icc_multHaar_of_memLp_rpow_mul_norm hp₁ hpos
      (C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).restrict
      (((memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp₁).ne').2
        (by rwa [meanENormSnd_def] at h₁)).restrict _))
  exact ⟨v, hv ▸ hn⟩

end Density

/-! ### Countable subadditivity -/

section Tsum

variable [CompleteSpace X₀] [CompleteSpace X₁]

/-- **Summing mean representations.** For `0 < θ < 1` and `1 ≤ p₀, p₁`, let each `u n` be a mean
representation of `x n`, and let the two weighted norms of the `u n` have finite sums. Then the
pointwise sum `t ↦ ∑' n, u n t` is a mean representation of `∑' n, x n`; the series converges
for almost every `t` (`TauCeti.CompatibleCouple.ae_summable_of_tsum_meanENorm_ne_top`), and the
weighted norms of the sum are bounded by `TauCeti.CompatibleCouple.meanENormFst_tsum_le` and
`TauCeti.CompatibleCouple.meanENormSnd_tsum_le`. -/
theorem IsMeanRepresentation.tsum (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {u : ℕ → ℝ → C.inter} {x : ℕ → C.SumSpace} (hu : ∀ n, C.IsMeanRepresentation (u n) (x n))
    (h₀ : ∑' n, C.meanENormFst θ p₀ (u n) ≠ ⊤) (h₁ : ∑' n, C.meanENormSnd θ p₁ (u n) ≠ ⊤) :
    C.IsMeanRepresentation (fun t ↦ ∑' n, u n t) (∑' n, x n) := by
  have hum (n : ℕ) : AEStronglyMeasurable (u n) multHaar := (hu n).aestronglyMeasurable
  have hsum := ae_summable_of_tsum_meanENorm_ne_top hp₀ hp₁ hum h₀ h₁
  have hmeas : AEStronglyMeasurable (fun t ↦ ∑' n, u n t) multHaar :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ hum n)
      (hsum.mono fun t ht ↦ ht.hasSum.tendsto_sum_nat)
  refine ⟨hmeas, integrable_fstToSum_of_meanENorm_lt_top hθ hp₀ hp₁ hmeas
    ((meanENormFst_tsum_le hp₀ hum hmeas).trans_lt h₀.lt_top)
    ((meanENormSnd_tsum_le hp₁ hum hmeas).trans_lt h₁.lt_top), ?_⟩
  -- The integral of the sum is the sum of the integrals, by absolute integrability.
  have := ENNReal.HolderConjugate.conjExponent hp₀
  have := ENNReal.HolderConjugate.conjExponent hp₁
  have hlin : ∑' n, ∫⁻ t, ‖C.fstToSum (C.interFst (u n t))‖ₑ ∂multHaar ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦
      lintegral_eNorm_fstToSum_interFst_le (θ := θ) (p₀ := p₀) (p₁ := p₁)
        (q₀ := p₀.conjExponent) (q₁ := p₁.conjExponent) (hum n))
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have hc := ENNReal.add_ne_top.1 (kMethodConst_one_sub_add_ne_top hθ p₀.conjExponent
      p₁.conjExponent)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc.1 h₀, ENNReal.mul_ne_top hc.2 h₁⟩
  calc ∫ t, C.fstToSum (C.interFst (∑' n, u n t)) ∂multHaar
      = ∫ t, ∑' n, C.fstToSum (C.interFst (u n t)) ∂multHaar :=
        integral_congr_ae (hsum.mono fun t ht ↦ (C.fstToSum.comp C.interFst).map_tsum ht)
    _ = ∑' n, ∫ t, C.fstToSum (C.interFst (u n t)) ∂multHaar :=
        integral_tsum (fun n ↦ (hu n).integrable.1) hlin
    _ = ∑' n, x n := tsum_congr fun n ↦ (hu n).integral_eq

/-- **Countable subadditivity of the second mean.** For `0 < θ < 1` and `1 ≤ p₀, p₁`, the second
mean of `∑' n, x n` is at most `∑' n, S(x n)`. When the right side is finite the series converges
in the sum space (`TauCeti.CompatibleCouple.summable_of_tsum_secondMean_ne_top`). -/
theorem secondMean_tsum_le (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (x : ℕ → C.SumSpace) :
    C.secondMean θ p₀ p₁ (∑' n, x n) ≤ ∑' n, C.secondMean θ p₀ p₁ (x n) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  -- Choose mean representations whose weighted norms exceed the second means by less than `δ n`.
  choose u hu hlt' using fun n ↦ exists_isMeanRepresentation_max_lt
    (ENNReal.lt_add_right (ne_top_of_tsum_ne_top hlt.ne n) (hδ n).ne')
  have hbound : ∑' n, max (C.meanENormFst θ p₀ (u n)) (C.meanENormSnd θ p₁ (u n)) ≤
      ∑' n, C.secondMean θ p₀ p₁ (x n) + ε :=
    calc ∑' n, max (C.meanENormFst θ p₀ (u n)) (C.meanENormSnd θ p₁ (u n))
        ≤ ∑' n, (C.secondMean θ p₀ p₁ (x n) + δ n) := tsum_le_tsum fun n ↦ (hlt' n).le
      _ ≤ ∑' n, C.secondMean θ p₀ p₁ (x n) + ε := by
          rw [tsum_add]
          exact add_le_add le_rfl hδε.le
  have h₀ := (tsum_le_tsum fun n ↦ le_max_left _ _).trans hbound
  have h₁ := (tsum_le_tsum fun n ↦ le_max_right _ _).trans hbound
  have hne : ∑' n, C.secondMean θ p₀ p₁ (x n) + ε ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hlt.ne, ENNReal.coe_ne_top⟩
  have hrep := IsMeanRepresentation.tsum hθ hp₀ hp₁ hu (ne_top_of_le_ne_top hne h₀)
    (ne_top_of_le_ne_top hne h₁)
  exact (secondMean_le hrep).trans (max_le
    ((meanENormFst_tsum_le hp₀ (fun n ↦ (hu n).1) hrep.1).trans h₀)
    ((meanENormSnd_tsum_le hp₁ (fun n ↦ (hu n).1) hrep.1).trans h₁))

/-- For `0 < θ < 1` and `1 ≤ p₀, p₁`, a series in the sum space whose second means have a finite
sum converges in the sum space. -/
theorem summable_of_tsum_secondMean_ne_top (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    {x : ℕ → C.SumSpace} (hx : ∑' n, C.secondMean θ p₀ p₁ (x n) ≠ ⊤) : Summable x := by
  have := ENNReal.HolderConjugate.conjExponent hp₀
  have := ENNReal.HolderConjugate.conjExponent hp₁
  refine Summable.of_eNorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (kMethodConst_one_sub_add_ne_top hθ p₀.conjExponent p₁.conjExponent) hx) ?_)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n ↦
    eNorm_le_secondMean (q₀ := p₀.conjExponent) (q₁ := p₁.conjExponent) hθ (x n)

end Tsum

/-! ### The second mean space -/

section MeanSpace

/-- The elements of finite second mean are closed under addition, for all exponents. -/
private theorem secondMean_add_lt_top (hx : C.secondMean θ p₀ p₁ x < ⊤)
    (hy : C.secondMean θ p₀ p₁ y < ⊤) : C.secondMean θ p₀ p₁ (x + y) < ⊤ := by
  obtain ⟨u, hu, hu'⟩ := exists_isMeanRepresentation_max_lt hx
  obtain ⟨v, hv, hv'⟩ := exists_isMeanRepresentation_max_lt hy
  refine (secondMean_le (hu.add hv)).trans_lt (max_lt ?_ ?_)
  · rw [meanENormFst_def]
    exact eLpNorm_rpow_mul_norm_add_lt_top _ _ hu.1 hv.1
      ((le_max_left _ _).trans_lt hu') ((le_max_left _ _).trans_lt hv')
  · rw [meanENormSnd_def]
    exact eLpNorm_rpow_mul_norm_add_lt_top _ _ hu.1 hv.1
      ((le_max_right _ _).trans_lt hu') ((le_max_right _ _).trans_lt hv')

variable (C) in
/-- The domain of the second mean: the elements of the sum space `X₀ + X₁` of finite second mean,
as a submodule. Normed by the second mean, it is `TauCeti.CompatibleCouple.MeanSpace`. -/
def secondMeanDomain (θ : ℝ) (p₀ p₁ : ℝ≥0∞) : Submodule 𝕜 C.SumSpace where
  carrier := {x | C.secondMean θ p₀ p₁ x < ⊤}
  zero_mem' := by simp
  add_mem' := secondMean_add_lt_top
  smul_mem' c x hx := by
    simp only [mem_ofPred_eq, secondMean_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hx

theorem mem_secondMeanDomain_iff : x ∈ C.secondMeanDomain θ p₀ p₁ ↔ C.secondMean θ p₀ p₁ x < ⊤ :=
  Iff.rfl

/-- For `0 ≤ θ ≤ 1` the intersection lies in the domain of the second mean. -/
theorem fstToSum_interFst_mem_secondMeanDomain [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Icc 0 1) (v : C.inter) : C.fstToSum (C.interFst v) ∈ C.secondMeanDomain θ p₀ p₁ :=
  (secondMean_fstToSum_interFst_le hθ v).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

variable (C) in
/-- Lions and Peetre's *espace de moyennes* `S(p₀, -θ, X₀; p₁, 1 - θ, X₁)`: the elements of
`X₀ + X₁` of finite second mean, as a type normed by the second mean. The norm is defined for
`0 < θ < 1` and `1 ≤ p₀, p₁`, given as `Fact` instances, where the second mean is a norm
(`TauCeti.CompatibleCouple.secondMean_eq_zero_iff`). The space is then a normed space, and a
Banach space when `X₀` and `X₁` are. -/
def MeanSpace (θ : ℝ) (p₀ p₁ : ℝ≥0∞) : Type _ :=
  ↥(C.secondMeanDomain θ p₀ p₁)

namespace MeanSpace

instance : AddCommGroup (C.MeanSpace θ p₀ p₁) :=
  inferInstanceAs (AddCommGroup (C.secondMeanDomain θ p₀ p₁))

instance : Module 𝕜 (C.MeanSpace θ p₀ p₁) :=
  inferInstanceAs (Module 𝕜 (C.secondMeanDomain θ p₀ p₁))

/-- The element of the second mean space given by an element of the sum space of finite second
mean. -/
def mk (x : C.SumSpace) (hx : x ∈ C.secondMeanDomain θ p₀ p₁) : C.MeanSpace θ p₀ p₁ :=
  (⟨x, hx⟩ : ↥(C.secondMeanDomain θ p₀ p₁))

/-- The inclusion of the second mean space into the sum space, as a linear map. `toSum` is its
continuous version. -/
def toSumₗ : C.MeanSpace θ p₀ p₁ →ₗ[𝕜] C.SumSpace :=
  (C.secondMeanDomain θ p₀ p₁).subtype

@[simp]
theorem toSumₗ_mk (x : C.SumSpace) (hx : x ∈ C.secondMeanDomain θ p₀ p₁) : toSumₗ (mk x hx) = x :=
  (rfl)

theorem toSumₗ_mem (x : C.MeanSpace θ p₀ p₁) : toSumₗ x ∈ C.secondMeanDomain θ p₀ p₁ :=
  -- `MeanSpace` is by definition the subtype `↥(C.secondMeanDomain θ p₀ p₁)`
  (C.secondMeanDomain θ p₀ p₁).coe_mem x

@[simp]
theorem mk_toSumₗ (x : C.MeanSpace θ p₀ p₁) : mk (toSumₗ x) (toSumₗ_mem x) = x :=
  (rfl)

theorem toSumₗ_injective : Function.Injective (toSumₗ : C.MeanSpace θ p₀ p₁ → C.SumSpace) :=
  Subtype.val_injective

/-- If the intersection of the couple is trivial, then so is its second mean space. -/
theorem subsingleton_of_subsingleton_inter [Subsingleton C.inter] :
    Subsingleton (C.MeanSpace θ p₀ p₁) := by
  have hz (x : C.MeanSpace θ p₀ p₁) : toSumₗ x = 0 := by
    obtain ⟨u, hu, _⟩ := C.exists_isMeanRepresentation_max_lt
      (C.mem_secondMeanDomain_iff.mp (toSumₗ_mem x))
    exact hu.eq_zero_of_ae_eq_zero (.of_forall fun t ↦ Subsingleton.elim (u t) 0)
  exact ⟨fun x y ↦ toSumₗ_injective ((hz x).trans (hz y).symm)⟩

@[ext]
theorem ext {x y : C.MeanSpace θ p₀ p₁} (h : toSumₗ x = toSumₗ y) : x = y :=
  toSumₗ_injective h

private theorem secondMean_toSumₗ_lt_top (x : C.MeanSpace θ p₀ p₁) :
    C.secondMean θ p₀ p₁ (toSumₗ x) < ⊤ :=
  toSumₗ_mem x

variable [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Ioo 0 1)]

instance : NormedAddCommGroup (C.MeanSpace θ p₀ p₁) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := (C.secondMean θ p₀ p₁ (toSumₗ x)).toReal
      map_zero' := by simp
      add_le' x y := by
        rw [map_add, ← ENNReal.toReal_add (secondMean_toSumₗ_lt_top x).ne
          (secondMean_toSumₗ_lt_top y).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(secondMean_toSumₗ_lt_top x).ne,
          (secondMean_toSumₗ_lt_top y).ne⟩) (secondMean_add_le hp₀.out hp₁.out _ _)
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := by
        rw [ENNReal.toReal_eq_zero_iff, or_iff_left (secondMean_toSumₗ_lt_top x).ne,
          secondMean_eq_zero_iff hθ.out hp₀.out hp₁.out] at hx
        exact toSumₗ_injective (hx.trans (map_zero _).symm) }

theorem norm_def (x : C.MeanSpace θ p₀ p₁) : ‖x‖ = (C.secondMean θ p₀ p₁ (toSumₗ x)).toReal :=
  (rfl)

theorem ofReal_norm (x : C.MeanSpace θ p₀ p₁) :
    ENNReal.ofReal ‖x‖ = C.secondMean θ p₀ p₁ (toSumₗ x) :=
  ENNReal.ofReal_toReal (secondMean_toSumₗ_lt_top x).ne

theorem norm_mk (x : C.SumSpace) (hx : x ∈ C.secondMeanDomain θ p₀ p₁) :
    ‖mk x hx‖ = (C.secondMean θ p₀ p₁ x).toReal :=
  (rfl)

instance : NormedSpace 𝕜 (C.MeanSpace θ p₀ p₁) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, map_smul, secondMean_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- The inclusion into the sum space is bounded: `‖x‖ ≤ (c_{1-θ,p₀'} + c_{1-θ,p₁'}) S(x)`, where
`p₀'`, `p₁'` are the conjugate exponents and `c` is `TauCeti.CompatibleCouple.kMethodConst`. -/
theorem norm_toSumₗ_le (x : C.MeanSpace θ p₀ p₁) :
    ‖toSumₗ x‖ ≤ (kMethodConst (1 - θ) p₀.conjExponent +
      kMethodConst (1 - θ) p₁.conjExponent).toReal * ‖x‖ := by
  have := ENNReal.HolderConjugate.conjExponent hp₀.out
  have := ENNReal.HolderConjugate.conjExponent hp₁.out
  have hc := kMethodConst_one_sub_add_ne_top hθ.out p₀.conjExponent p₁.conjExponent
  calc ‖toSumₗ x‖ = ‖toSumₗ x‖ₑ.toReal := (toReal_eNorm _).symm
    _ ≤ ((kMethodConst (1 - θ) p₀.conjExponent + kMethodConst (1 - θ) p₁.conjExponent) *
          C.secondMean θ p₀ p₁ (toSumₗ x)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hc (secondMean_toSumₗ_lt_top x).ne)
          (eNorm_le_secondMean hθ.out _)
    _ = _ := by rw [ENNReal.toReal_mul, norm_def]

/-- The continuous inclusion of the second mean space into the sum space. -/
def toSum : C.MeanSpace θ p₀ p₁ →L[𝕜] C.SumSpace :=
  LinearMap.mkContinuous toSumₗ _ norm_toSumₗ_le

@[simp]
theorem toSum_apply (x : C.MeanSpace θ p₀ p₁) : toSum x = toSumₗ x :=
  (rfl)

/-- The continuous inclusion of the second mean space into the sum space is injective. -/
theorem toSum_injective : Function.Injective (toSum : C.MeanSpace θ p₀ p₁ → C.SumSpace) :=
  toSumₗ_injective

/-- **The second mean space of a couple of Banach spaces is a Banach space.** An absolutely
convergent series converges in the sum space, and by countable subadditivity of the second mean
(`TauCeti.CompatibleCouple.secondMean_tsum_le`) its tails tend to zero in the second mean. -/
instance [CompleteSpace X₀] [CompleteSpace X₁] : CompleteSpace (C.MeanSpace θ p₀ p₁) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun y hy ↦ ?_
  set S : ℕ → ℝ≥0∞ := fun n ↦ C.secondMean θ p₀ p₁ (toSumₗ (y n))
  have hS : ∑' n, S n ≠ ⊤ := by
    simp only [S, ← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) hy]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable fun n ↦ toSumₗ (y n) :=
    summable_of_tsum_secondMean_ne_top hθ.out hp₀.out hp₁.out hS
  -- The tails of the series are bounded by the tails of the series of second means.
  have htail (N : ℕ) : C.secondMean θ p₀ p₁
      ((∑' n, toSumₗ (y n)) - ∑ i ∈ Finset.range N, toSumₗ (y i)) ≤ ∑' n, S (n + N) := by
    rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    exact secondMean_tsum_le hθ.out hp₀.out hp₁.out _
  have hmem : ∑' n, toSumₗ (y n) ∈ C.secondMeanDomain θ p₀ p₁ := by
    rw [mem_secondMeanDomain_iff]
    simpa using (htail 0).trans_lt hS.lt_top
  refine ⟨mk _ hmem, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hlim : Tendsto (fun N ↦ (∑' n, S (n + N)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_sum_nat_add S hS)
    rwa [ENNReal.toReal_zero] at h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  rw [norm_sub_rev, norm_def, map_sub, map_sum, toSumₗ_mk]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hS
    (tsum_comp_le_tsum_of_injective (add_left_injective N) S)) (htail N)

variable [CompleteSpace X₀] [CompleteSpace X₁]

private theorem norm_mk_fstToSum_interFst_le (v : C.inter) :
    ‖mk (θ := θ) (p₀ := p₀) (p₁ := p₁) (C.fstToSum (C.interFst v))
      (fstToSum_interFst_mem_secondMeanDomain (Ioo_subset_Icc_self hθ.out) v)‖ ≤
      Real.exp 1 * ‖v‖ := by
  rw [norm_mk, ← toReal_eNorm v, ← ENNReal.toReal_ofReal (Real.exp_pos 1).le,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
    (secondMean_fstToSum_interFst_le (Ioo_subset_Icc_self hθ.out) v)

variable (θ p₀ p₁) in
/-- The continuous inclusion `X₀ ∩ X₁ → S(p₀, -θ, X₀; p₁, 1 - θ, X₁)`, of norm at most `e`. -/
def ofInter : C.inter →L[𝕜] C.MeanSpace θ p₀ p₁ :=
  LinearMap.mkContinuous
    { toFun v := mk (C.fstToSum (C.interFst v))
        (fstToSum_interFst_mem_secondMeanDomain (Ioo_subset_Icc_self hθ.out) v)
      map_add' v w := by ext; simp
      map_smul' c v := by ext; simp }
    (Real.exp 1) norm_mk_fstToSum_interFst_le

@[simp]
theorem toSumₗ_ofInter (v : C.inter) :
    toSumₗ (ofInter θ p₀ p₁ v) = C.fstToSum (C.interFst v) :=
  (rfl)

theorem norm_ofInter_le (v : C.inter) : ‖ofInter θ p₀ p₁ v‖ ≤ Real.exp 1 * ‖v‖ :=
  norm_mk_fstToSum_interFst_le v

/-- **The interpolation inequality on the intersection**, for extended norms. The second mean
norm of `v ∈ X₀ ∩ X₁` is at most `e ^ θ ‖v‖_{X₀} ^ (1 - θ) ‖v‖_{X₁} ^ θ`
(`TauCeti.CompatibleCouple.secondMean_fstToSum_interFst_le_rpow_mul_rpow`). -/
theorem enorm_ofInter_le_rpow_mul_rpow (v : C.inter) :
    ‖ofInter θ p₀ p₁ v‖ₑ ≤
      ENNReal.ofReal (Real.exp θ) * (‖C.interFst v‖ₑ ^ (1 - θ) * ‖C.interSnd v‖ₑ ^ θ) := by
  rw [← _root_.ofReal_norm, ofReal_norm, toSumₗ_ofInter]
  exact secondMean_fstToSum_interFst_le_rpow_mul_rpow hθ.out (one_pos.trans_le hp₀.out).ne'
    (one_pos.trans_le hp₁.out).ne' v

/-- **The interpolation inequality on the intersection.** The second mean norm of
`v ∈ X₀ ∩ X₁` is at most `e ^ θ ‖v‖_{X₀} ^ (1 - θ) ‖v‖_{X₁} ^ θ`
(`TauCeti.CompatibleCouple.MeanSpace.enorm_ofInter_le_rpow_mul_rpow`). -/
theorem norm_ofInter_le_rpow_mul_rpow (v : C.inter) :
    ‖ofInter θ p₀ p₁ v‖ ≤
      Real.exp θ * (‖C.interFst v‖ ^ (1 - θ) * ‖C.interSnd v‖ ^ θ) :=
  (enorm_le_ofReal_mul_rpow_mul_rpow_iff (Real.exp_pos θ).le (Ioo_subset_Icc_self hθ.out)).1
    (enorm_ofInter_le_rpow_mul_rpow v)

/-- **Density of the intersection** in the second mean space, when at least one exponent is
finite (`TauCeti.CompatibleCouple.exists_secondMean_sub_fstToSum_interFst_lt`). -/
theorem denseRange_ofInter (hp : p₀ ≠ ⊤ ∨ p₁ ≠ ⊤) : DenseRange (ofInter (C := C) θ p₀ p₁) := by
  refine Metric.denseRange_iff.2 fun x ε hε ↦ ?_
  obtain ⟨v, hv⟩ := exists_secondMean_sub_fstToSum_interFst_lt hθ.out hp₀.out hp₁.out hp
    (toSumₗ_mem x) (ENNReal.ofReal_pos.2 hε)
  refine ⟨v, ?_⟩
  rw [dist_eq_norm, norm_def, map_sub, toSumₗ_ofInter]
  exact ENNReal.toReal_lt_of_lt_ofReal hv

end MeanSpace

end MeanSpace

end CompatibleCouple

end TauCeti
