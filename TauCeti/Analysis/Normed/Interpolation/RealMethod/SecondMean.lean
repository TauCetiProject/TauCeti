/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic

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
  (`TauCeti.CompatibleCouple.secondMean_eq_iInf_mul`).
* For `1 ≤ p₀, p₁` it is a seminorm in `[0, ∞]`: it vanishes at zero, is absolutely homogeneous
  and subadditive.
* For `1 ≤ p₀, p₁`, any strongly measurable `u` with finite weighted norms is Bochner integrable
  in the sum space, by Hölder's inequality on `(0, 1)` and on `(1, ∞)`
  (`TauCeti.CompatibleCouple.integrable_fstToSum_of_meanNorm_lt_top`), and the sum norm is
  dominated by the second mean (`TauCeti.CompatibleCouple.eNorm_le_secondMean`). In particular
  the second mean is definite (`TauCeti.CompatibleCouple.secondMean_eq_zero_iff`).
* Every element of the intersection has finite second mean, at most `e` times its norm
  (`TauCeti.CompatibleCouple.secondMean_fstToSum_interFst_le`).

## Main definitions

* `TauCeti.CompatibleCouple.IsMeanRepresentation u x`: `u` is a strongly measurable
  intersection-valued function with `x = ∫ u(t) dt / t` in the sum space.
* `TauCeti.CompatibleCouple.meanNormFst θ p₀ u`, `TauCeti.CompatibleCouple.meanNormSnd θ p₁ u`:
  the weighted norms `‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and `‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}`.
* `TauCeti.CompatibleCouple.secondMean θ p₀ p₁ x`: the second mean, in `[0, ∞]`.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-! ### Power-weighted norms for `dt / t` -/

section WeightedNorm

/-! The facts shared by the two weighted norms, proved once for the power-weighted norm
`‖t ↦ t ^ a ‖g(t)‖‖_{L^p(dt / t)}` of a function `g` with values in a normed group. -/

variable {E : Type*} [NormedAddCommGroup E] {a : ℝ} {p : ℝ≥0∞} {g h : ℝ → E}

private theorem aestronglyMeasurable_rpow_mul_norm (hg : AEStronglyMeasurable g multHaar)
    (a : ℝ) : AEStronglyMeasurable (fun t ↦ t ^ a * ‖g t‖) multHaar :=
  (measurable_id.pow_const a).aestronglyMeasurable.mul hg.norm

private theorem eLpNorm_rpow_mul_norm_smul [NormedSpace 𝕜 E] (c : 𝕜) (g : ℝ → E) :
    eLpNorm (fun t ↦ t ^ a * ‖c • g t‖) p multHaar =
      ‖c‖ₑ * eLpNorm (fun t ↦ t ^ a * ‖g t‖) p multHaar := by
  have h : (fun t ↦ t ^ a * ‖c • g t‖) = ‖c‖ • fun t ↦ t ^ a * ‖g t‖ := by
    ext t
    simp only [Pi.smul_apply, norm_smul, smul_eq_mul]
    ring
  rw [h, eLpNorm_const_smul, eNorm_norm]

private theorem eLpNorm_rpow_mul_norm_add_le (hp : 1 ≤ p) (hg : AEStronglyMeasurable g multHaar)
    (hh : AEStronglyMeasurable h multHaar) :
    eLpNorm (fun t ↦ t ^ a * ‖g t + h t‖) p multHaar ≤
      eLpNorm (fun t ↦ t ^ a * ‖g t‖) p multHaar + eLpNorm (fun t ↦ t ^ a * ‖h t‖) p multHaar := by
  refine (eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_mul_norm (hg.add hh) a)
    ?_).trans (eLpNorm_add_le hp)
  filter_upwards [ae_pos_multHaar] with t ht
  have h0 : 0 ≤ t ^ a := Real.rpow_nonneg ht.le _
  simp only [Pi.add_apply, norm_mul, Real.norm_of_nonneg h0, norm_norm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0

/-- Dilating by `c > 0` multiplies the power-weighted norm with exponent `a` by `c ^ (-a)`. -/
private theorem eLpNorm_rpow_mul_comp_mul_left (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    eLpNorm (fun t ↦ t ^ a * f (c * t)) p multHaar =
      ENNReal.ofReal (c ^ (-a)) * eLpNorm (fun t ↦ t ^ a * f t) p multHaar := by
  have key : c ^ (-a) * c ^ a = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  have h : (fun t ↦ t ^ a * f (c * t)) =ᵐ[multHaar]
      c ^ (-a) • fun t ↦ (c * t) ^ a * f (c * t) := by
    filter_upwards [ae_pos_multHaar] with t ht
    simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc.le ht.le]
    linear_combination (-(t ^ a * f (c * t))) * key
  rw [eLpNorm_congr_ae h, eLpNorm_const_smul,
    eLpNorm_comp_mul_left_multHaar (fun s ↦ s ^ a * f s) hc,
    Real.eNorm_of_nonneg (Real.rpow_nonneg hc.le _)]

private theorem eLpNorm_rpow_mul_norm_eq_zero_iff (hp : p ≠ 0) :
    eLpNorm (fun t ↦ t ^ a * ‖g t‖) p multHaar = 0 ↔ ∀ᵐ t ∂multHaar, g t = 0 := by
  rw [eLpNorm_eq_zero_iff hp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun t ht ↦ by simp [ht]⟩
  filter_upwards [h, ae_pos_multHaar] with t ht htpos
  simpa [(Real.rpow_pos_of_pos htpos _).ne'] using ht

end WeightedNorm

/-! ### The weighted norms of a function with values in the intersection -/

section MeanNorm

/-- The first weighted norm `‖t ↦ t ^ (-θ) u(t)‖_{L^{p₀}(dt / t; X₀)}` of a function with values in
the intersection. -/
def meanNormFst (θ : ℝ) (p₀ : ℝ≥0∞) (u : ℝ → C.inter) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖) p₀ multHaar

/-- The second weighted norm `‖t ↦ t ^ (1 - θ) u(t)‖_{L^{p₁}(dt / t; X₁)}` of a function with
values in the intersection. -/
def meanNormSnd (θ : ℝ) (p₁ : ℝ≥0∞) (u : ℝ → C.inter) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖) p₁ multHaar

variable {C} {θ : ℝ} {p₀ p₁ : ℝ≥0∞} {u v : ℝ → C.inter}

theorem meanNormFst_def (θ : ℝ) (p₀ : ℝ≥0∞) (u : ℝ → C.inter) :
    C.meanNormFst θ p₀ u = eLpNorm (fun t ↦ t ^ (-θ) * ‖C.interFst (u t)‖) p₀ multHaar :=
  (rfl)

theorem meanNormSnd_def (θ : ℝ) (p₁ : ℝ≥0∞) (u : ℝ → C.inter) :
    C.meanNormSnd θ p₁ u = eLpNorm (fun t ↦ t ^ (1 - θ) * ‖C.interSnd (u t)‖) p₁ multHaar :=
  (rfl)

theorem aestronglyMeasurable_rpow_mul_norm_interFst (hu : AEStronglyMeasurable u multHaar)
    (a : ℝ) : AEStronglyMeasurable (fun t ↦ t ^ a * ‖C.interFst (u t)‖) multHaar :=
  aestronglyMeasurable_rpow_mul_norm (C.interFst.continuous.comp_aestronglyMeasurable hu) a

theorem aestronglyMeasurable_rpow_mul_norm_interSnd (hu : AEStronglyMeasurable u multHaar)
    (a : ℝ) : AEStronglyMeasurable (fun t ↦ t ^ a * ‖C.interSnd (u t)‖) multHaar :=
  aestronglyMeasurable_rpow_mul_norm (C.interSnd.continuous.comp_aestronglyMeasurable hu) a

@[simp]
theorem meanNormFst_zero : C.meanNormFst θ p₀ 0 = 0 := by
  simp [meanNormFst_def]

@[simp]
theorem meanNormSnd_zero : C.meanNormSnd θ p₁ 0 = 0 := by
  simp [meanNormSnd_def]

theorem meanNormFst_smul (c : 𝕜) (u : ℝ → C.inter) :
    C.meanNormFst θ p₀ (c • u) = ‖c‖ₑ * C.meanNormFst θ p₀ u := by
  simpa only [meanNormFst_def, Pi.smul_apply, map_smul] using
    eLpNorm_rpow_mul_norm_smul c fun t ↦ C.interFst (u t)

theorem meanNormSnd_smul (c : 𝕜) (u : ℝ → C.inter) :
    C.meanNormSnd θ p₁ (c • u) = ‖c‖ₑ * C.meanNormSnd θ p₁ u := by
  simpa only [meanNormSnd_def, Pi.smul_apply, map_smul] using
    eLpNorm_rpow_mul_norm_smul c fun t ↦ C.interSnd (u t)

/-- The first weighted norm satisfies the triangle inequality for `1 ≤ p₀`. -/
theorem meanNormFst_add_le (hp₀ : 1 ≤ p₀) (hu : AEStronglyMeasurable u multHaar)
    (hv : AEStronglyMeasurable v multHaar) :
    C.meanNormFst θ p₀ (u + v) ≤ C.meanNormFst θ p₀ u + C.meanNormFst θ p₀ v := by
  simpa only [meanNormFst_def, Pi.add_apply, map_add] using eLpNorm_rpow_mul_norm_add_le hp₀
    (C.interFst.continuous.comp_aestronglyMeasurable hu)
    (C.interFst.continuous.comp_aestronglyMeasurable hv)

/-- The second weighted norm satisfies the triangle inequality for `1 ≤ p₁`. -/
theorem meanNormSnd_add_le (hp₁ : 1 ≤ p₁) (hu : AEStronglyMeasurable u multHaar)
    (hv : AEStronglyMeasurable v multHaar) :
    C.meanNormSnd θ p₁ (u + v) ≤ C.meanNormSnd θ p₁ u + C.meanNormSnd θ p₁ v := by
  simpa only [meanNormSnd_def, Pi.add_apply, map_add] using eLpNorm_rpow_mul_norm_add_le hp₁
    (C.interSnd.continuous.comp_aestronglyMeasurable hu)
    (C.interSnd.continuous.comp_aestronglyMeasurable hv)

/-- Dilating `u` by `c > 0` multiplies the first weighted norm by `c ^ θ`. -/
theorem meanNormFst_comp_mul_left (u : ℝ → C.inter) {c : ℝ} (hc : 0 < c) :
    C.meanNormFst θ p₀ (fun t ↦ u (c * t)) = ENNReal.ofReal (c ^ θ) * C.meanNormFst θ p₀ u := by
  rw [meanNormFst_def, meanNormFst_def,
    eLpNorm_rpow_mul_comp_mul_left (fun s ↦ ‖C.interFst (u s)‖) hc, neg_neg]

/-- Dilating `u` by `c > 0` multiplies the second weighted norm by `c ^ (θ - 1)`. -/
theorem meanNormSnd_comp_mul_left (u : ℝ → C.inter) {c : ℝ} (hc : 0 < c) :
    C.meanNormSnd θ p₁ (fun t ↦ u (c * t)) =
      ENNReal.ofReal (c ^ (θ - 1)) * C.meanNormSnd θ p₁ u := by
  rw [meanNormSnd_def, meanNormSnd_def,
    eLpNorm_rpow_mul_comp_mul_left (fun s ↦ ‖C.interSnd (u s)‖) hc, neg_sub]

/-- For `p₀ ≠ 0`, the first weighted norm of a function vanishes exactly when
the function vanishes almost everywhere. -/
theorem meanNormFst_eq_zero_iff (hp₀ : p₀ ≠ 0) :
    C.meanNormFst θ p₀ u = 0 ↔ u =ᵐ[multHaar] 0 := by
  rw [meanNormFst_def, eLpNorm_rpow_mul_norm_eq_zero_iff hp₀]
  exact eventually_congr (.of_forall fun t ↦ map_eq_zero_iff _ C.interFst_injective)

/-- For `p₁ ≠ 0`, the second weighted norm of a function vanishes exactly when
the function vanishes almost everywhere. -/
theorem meanNormSnd_eq_zero_iff (hp₁ : p₁ ≠ 0) :
    C.meanNormSnd θ p₁ u = 0 ↔ u =ᵐ[multHaar] 0 := by
  rw [meanNormSnd_def, eLpNorm_rpow_mul_norm_eq_zero_iff hp₁]
  exact eventually_congr (.of_forall fun t ↦ map_eq_zero_iff _ C.interSnd_injective)

end MeanNorm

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
      kMethodConst (1 - θ) q₀ * C.meanNormFst θ p₀ u +
        kMethodConst (1 - θ) q₁ * C.meanNormSnd θ p₁ u := by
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
        simp only [w, g₀, g₁, kMethodConst_def, meanNormFst_def, meanNormSnd_def]

/-- For `0 < θ < 1` and `1 ≤ p₀, p₁`, a strongly measurable intersection-valued function with
finite weighted norms is Bochner integrable in the sum space for `dt / t`. -/
theorem integrable_fstToSum_of_meanNorm_lt_top (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hu : AEStronglyMeasurable u multHaar) (h₀ : C.meanNormFst θ p₀ u < ⊤)
    (h₁ : C.meanNormSnd θ p₁ u < ⊤) :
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
    max (C.meanNormFst θ p₀ u) (C.meanNormSnd θ p₁ u)

variable {C} {θ : ℝ} {p₀ p₁ : ℝ≥0∞} {u v : ℝ → C.inter} {x y : C.SumSpace}

theorem isMeanRepresentation_iff : C.IsMeanRepresentation u x ↔
    AEStronglyMeasurable u multHaar ∧
      Integrable (fun t ↦ C.fstToSum (C.interFst (u t))) multHaar ∧
      ∫ t, C.fstToSum (C.interFst (u t)) ∂multHaar = x :=
  Iff.rfl

theorem secondMean_def (θ : ℝ) (p₀ p₁ : ℝ≥0∞) (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x = ⨅ (u : ℝ → C.inter) (_ : C.IsMeanRepresentation u x),
      max (C.meanNormFst θ p₀ u) (C.meanNormSnd θ p₁ u) :=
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

end IsMeanRepresentation

/-! ### Basic properties of the second mean -/

theorem secondMean_le (hu : C.IsMeanRepresentation u x) :
    C.secondMean θ p₀ p₁ x ≤ max (C.meanNormFst θ p₀ u) (C.meanNormSnd θ p₁ u) :=
  iInf₂_le u hu

theorem le_secondMean {c : ℝ≥0∞}
    (h : ∀ u, C.IsMeanRepresentation u x → c ≤ max (C.meanNormFst θ p₀ u) (C.meanNormSnd θ p₁ u)) :
    c ≤ C.secondMean θ p₀ p₁ x :=
  le_iInf₂ h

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
  simpa only [meanNormFst_smul, meanNormSnd_smul] using secondMean_le (hu.smul c)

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
      refine (max_le_max (meanNormFst_add_le hp₀ hu.1 hv.1)
        (meanNormSnd_add_le hp₁ hu.1 hv.1)).trans max_add_add_le_max_add_max
    · simp [iInf_neg hv]
  · simp [iInf_neg hu]

/-! ### Balancing the two weighted norms -/

/-- **Balancing by dilation.** For `0 < θ < 1` and nonzero exponents, the second mean of `x` is
at most the geometric mean `‖t ^ (-θ) u‖_{p₀} ^ (1 - θ) ‖t ^ (1 - θ) u‖_{p₁} ^ θ` of the weighted
norms of any mean representation `u` of `x`: dilating `u` by `c > 0` multiplies the two weighted
norms by `c ^ θ` and `c ^ (θ - 1)`, and a suitable `c` makes them equal. -/
theorem secondMean_le_rpow_mul_rpow (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hu : C.IsMeanRepresentation u x) :
    C.secondMean θ p₀ p₁ x ≤ C.meanNormFst θ p₀ u ^ (1 - θ) * C.meanNormSnd θ p₁ u ^ θ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  -- If one weighted norm vanishes, the representation vanishes, and so does `x`.
  rcases eq_or_ne (C.meanNormFst θ p₀ u) 0 with hA0 | hA0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanNormFst_eq_zero_iff hp₀).1 hA0), secondMean_zero]
    exact zero_le
  rcases eq_or_ne (C.meanNormSnd θ p₁ u) 0 with hB0 | hB0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanNormSnd_eq_zero_iff hp₁).1 hB0), secondMean_zero]
    exact zero_le
  -- If one weighted norm is infinite, so is the geometric mean.
  rcases eq_or_ne (C.meanNormFst θ p₀ u) ⊤ with hAt | hAt
  · rw [hAt, ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul fun h ↦ ?_]
    · exact le_top
    rcases ENNReal.rpow_eq_zero_iff.1 h with h | h
    exacts [hB0 h.1, by linarith [h.2]]
  rcases eq_or_ne (C.meanNormSnd θ p₁ u) ⊤ with hBt | hBt
  · rw [hBt, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top fun h ↦ ?_]
    · exact le_top
    rcases ENNReal.rpow_eq_zero_iff.1 h with h | h
    exacts [hA0 h.1, by linarith [h.2]]
  -- Otherwise dilate by `c = b / a` to make both weighted norms equal to the geometric mean.
  obtain ⟨a, ha, hAa⟩ : ∃ a : ℝ, 0 < a ∧ C.meanNormFst θ p₀ u = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_pos hA0 hAt, (ENNReal.ofReal_toReal hAt).symm⟩
  obtain ⟨b, hb, hBb⟩ : ∃ b : ℝ, 0 < b ∧ C.meanNormSnd θ p₁ u = ENNReal.ofReal b :=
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
      ≤ max (C.meanNormFst θ p₀ fun t ↦ u (b / a * t)) (C.meanNormSnd θ p₁ fun t ↦ u (b / a * t)) :=
        secondMean_le (hu.comp_mul_left hc)
    _ = ENNReal.ofReal (a ^ (1 - θ) * b ^ θ) := by
        rw [meanNormFst_comp_mul_left _ hc, meanNormSnd_comp_mul_left _ hc, hAa, hBb,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h₀, h₁,
          max_self]
    _ = C.meanNormFst θ p₀ u ^ (1 - θ) * C.meanNormSnd θ p₁ u ^ θ := by
        rw [hAa, hBb, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg ha.le (by linarith),
          ENNReal.ofReal_rpow_of_nonneg hb.le hθ0.le]

/-- For `0 < θ < 1` and nonzero exponents, the second mean is also the infimum over mean
representations of the geometric means `‖t ^ (-θ) u‖_{p₀} ^ (1 - θ) ‖t ^ (1 - θ) u‖_{p₁} ^ θ`
of the two weighted norms. -/
theorem secondMean_eq_iInf_mul (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (x : C.SumSpace) :
    C.secondMean θ p₀ p₁ x = ⨅ (u : ℝ → C.inter) (_ : C.IsMeanRepresentation u x),
      C.meanNormFst θ p₀ u ^ (1 - θ) * C.meanNormSnd θ p₁ u ^ θ := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ secondMean_le_rpow_mul_rpow hθ hp₀ hp₁ hu)
    (iInf₂_mono fun u _ ↦ ?_)
  -- A weighted geometric mean is at most the maximum.
  set M := max (C.meanNormFst θ p₀ u) (C.meanNormSnd θ p₁ u)
  calc C.meanNormFst θ p₀ u ^ (1 - θ) * C.meanNormSnd θ p₁ u ^ θ ≤ M ^ (1 - θ) * M ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) (by linarith [hθ.2]))
          (ENNReal.rpow_le_rpow (le_max_right _ _) hθ.1.le)
    _ = M := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith [hθ.2]) hθ.1.le, sub_add_cancel,
          ENNReal.rpow_one]

/-! ### Comparison with the sum norm -/

/-- The sum norm of an element is at most `c_{1-θ,q₀}` times the first plus `c_{1-θ,q₁}` times the
second weighted norm of any of its mean representations. -/
theorem eNorm_le_of_isMeanRepresentation {q₀ q₁ : ℝ≥0∞}
    [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁] (hu : C.IsMeanRepresentation u x) :
    ‖x‖ₑ ≤ kMethodConst (1 - θ) q₀ * C.meanNormFst θ p₀ u +
      kMethodConst (1 - θ) q₁ * C.meanNormSnd θ p₁ u := by
  rw [← hu.integral_eq]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_fstToSum_interFst_le hu.1)

/-- **The sum norm is dominated by the second mean**: for `0 < θ < 1` and conjugate pairs
`(p₀, q₀)`, `(p₁, q₁)`, `‖x‖ ≤ (c_{1-θ,q₀} + c_{1-θ,q₁}) S(x)`. -/
theorem eNorm_le_secondMean (hθ : θ ∈ Ioo 0 1) {q₀ q₁ : ℝ≥0∞} [p₀.HolderConjugate q₀]
    [p₁.HolderConjugate q₁] (x : C.SumSpace) :
    ‖x‖ₑ ≤ (kMethodConst (1 - θ) q₀ + kMethodConst (1 - θ) q₁) * C.secondMean θ p₀ p₁ x := by
  have hθ' : 1 - θ ∈ Ioo 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hc0 : kMethodConst (1 - θ) q₀ + kMethodConst (1 - θ) q₁ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.2 (kMethodConst_ne_zero _
      (ENNReal.HolderConjugate.ne_zero q₀ p₀))) zero_le).ne'
  have hct : kMethodConst (1 - θ) q₀ + kMethodConst (1 - θ) q₁ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(kMethodConst_lt_top hθ' _).ne, (kMethodConst_lt_top hθ' _).ne⟩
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

/-- Every element `v` of the intersection, viewed in the sum space, has second mean at most
`e ‖v‖` for `0 ≤ θ ≤ 1`: it is represented by `v` times the indicator of `[1, e]`, an interval
of measure one for `dt / t`, on which the weights `t ^ (-θ)` and `t ^ (1 - θ)` are at most `1`
and `e`. -/
theorem secondMean_fstToSum_interFst_le [CompleteSpace X₀] [CompleteSpace X₁] (hθ : θ ∈ Icc 0 1)
    (v : C.inter) :
    C.secondMean θ p₀ p₁ (C.fstToSum (C.interFst v)) ≤ ENNReal.ofReal (Real.exp 1) * ‖v‖ₑ := by
  set s := Icc (1 : ℝ) (Real.exp 1)
  have hs : MeasurableSet s := measurableSet_Icc
  have hμs : multHaar s = 1 := multHaar_Icc_one_exp_one
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hrep := isMeanRepresentation_indicator hs hμs v
  set u : ℝ → C.inter := s.indicator fun _ ↦ v
  have h₀ : C.meanNormFst θ p₀ u ≤ ‖C.interFst v‖ₑ := by
    refine (eLpNorm_mono_ae_real (g := s.indicator fun _ ↦ ‖C.interFst v‖)
      (aestronglyMeasurable_rpow_mul_norm_interFst hrep.1 _)
      (Eventually.of_forall fun t ↦ ?_)).trans
      ((eLpNorm_indicator_const_le _ _ hs.nullMeasurableSet).trans_eq (by
        rw [hμs, ENNReal.one_rpow, mul_one, eNorm_norm]))
    by_cases ht : t ∈ s
    · have h1 : t ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.1 (by linarith [hθ.1])
      have h0 : 0 ≤ t ^ (-θ) := Real.rpow_nonneg (zero_le_one.trans ht.1) _
      simp only [u, indicator_of_mem ht, norm_mul, Real.norm_of_nonneg h0, norm_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · simp [u, ht]
  have h₁ : C.meanNormSnd θ p₁ u ≤ ENNReal.ofReal (Real.exp 1) * ‖C.interSnd v‖ₑ := by
    refine (eLpNorm_mono_ae_real (g := s.indicator fun _ ↦ Real.exp 1 * ‖C.interSnd v‖)
      (aestronglyMeasurable_rpow_mul_norm_interSnd hrep.1 _)
      (Eventually.of_forall fun t ↦ ?_)).trans
      ((eLpNorm_indicator_const_le _ _ hs.nullMeasurableSet).trans_eq (by
        simp [hμs, eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos 1).le]))
    by_cases ht : t ∈ s
    · have h1 : t ^ (1 - θ) ≤ Real.exp 1 :=
        (Real.rpow_le_rpow_of_exponent_le ht.1 (by linarith [hθ.1] : 1 - θ ≤ 1)).trans
          ((Real.rpow_one t).trans_le ht.2)
      have h0 : 0 ≤ t ^ (1 - θ) := Real.rpow_nonneg (zero_le_one.trans ht.1) _
      simp only [u, indicator_of_mem ht, norm_mul, Real.norm_of_nonneg h0, norm_norm]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · simp [u, ht]
  refine (secondMean_le hrep).trans (max_le (h₀.trans ?_) (h₁.trans ?_))
  · calc ‖C.interFst v‖ₑ ≤ ‖v‖ₑ := by
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (C.norm_interFst_le v)
      _ ≤ ENNReal.ofReal (Real.exp 1) * ‖v‖ₑ :=
          le_mul_of_one_le_left zero_le (by simp [he])
  · gcongr
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (C.norm_interSnd_le v)

end CompatibleCouple

end TauCeti
