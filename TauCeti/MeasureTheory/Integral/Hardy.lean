/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Weighted Hardy inequalities on `(0, ∞)`

For `θ > 0` and `1 ≤ q ≤ ∞`, the prefix and tail integration operators satisfy the weighted norm
bounds with respect to the multiplicative Haar measure `dt / t` (`TauCeti.multHaar`):

* `‖t ↦ t ^ (-θ) ∫₀ᵗ ψ(s) ds / s‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ (-θ) ψ(s)‖_{L^q(ds / s)}`,
* `‖t ↦ t ^ θ ∫_t^∞ ψ(s) ds / s‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ θ ψ(s)‖_{L^q(ds / s)}`.

Substituting `ψ(s) = s φ(s)` turns the inner integrals into Lebesgue integrals on `(0, t]` and
`[t, ∞)`:

* `‖t ↦ t ^ (-θ) ∫₀ᵗ φ(s) ds‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ (1 - θ) φ(s)‖_{L^q(ds / s)}`,
* `‖t ↦ t ^ θ ∫_t^∞ φ(s) ds‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ (1 + θ) φ(s)‖_{L^q(ds / s)}`.

Both pairs follow uniformly across `1 ≤ q ≤ ∞` from Schur's test
(`TauCeti.eLpNorm_lintegral_mul_le`) applied to `k(t, s) = 1_{0 < s ≤ t} (s / t) ^ θ` and its
transpose on `multHaar`, whose row and column integrals against `dt / t` both equal `θ⁻¹`. In real
interpolation, the prefix inequality bounds the `K`-method norm of `(L¹, L^∞)` by `‖·‖_{p, q}`
(`1 / p = 1 - θ`), while both inequalities together underlie Holmstedt's reiteration estimates.

For `p ≥ 1` and a real `ε`, the case `q = p` of the second pair with `θ = 1 - 1/p - ε`
(respectively `θ = ε - 1 + 1/p`), raised to the power `p` and with `dt / t` rewritten as
`t⁻¹ dt` (`TauCeti.setLIntegral_rpow_weight_le_of_eLpNorm_multHaar_le`), gives Hardy's
inequalities with power weights:

* if `ε < 1 - 1/p`,
  `∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`;
* if `ε > 1 - 1/p`,
  `∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`.

The values are in `ℝ≥0∞`, so no integrability hypothesis is needed.

Neither constant can be lowered, for any `p > 0`; for `p ≥ 1` they are therefore the best
constants. Below `(1 - 1/p - ε)^(-p)` the first inequality fails for `x ^ (δ - ε - 1/p)` cut off to
`(0, 1]`, and below `(ε - 1 + 1/p)^(-p)` the second fails for `x ^ (-δ - ε - 1/p)` cut off to
`(1, ∞)`, once `δ > 0` is small. At `ε = 0` the first says that `(p / (p - 1))^p` is the best
constant in Hardy's inequality `∫₀^∞ (x⁻¹ ∫₀ˣ f)^p dx ≤ (p / (p - 1))^p ∫₀^∞ f^p dx`, to which the
optimality of the constant `p / (p - 1)` in Doob's maximal inequality reduces.

## Main declarations

* `TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le`: prefix Hardy inequality (`dt / t`).
* `TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le`: prefix Hardy inequality (`∫₀ᵗ φ(s) ds`).
* `TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le`: tail Hardy inequality (`dt / t`).
* `TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_le`: tail Hardy inequality (`∫_t^∞ φ(s) ds`).
* `TauCeti.hardy_rpow_weight_le`: Hardy's inequality with a power weight.
* `TauCeti.hardy_le`: its unweighted case `ε = 0`, with the constant `(p / (p - 1))^p`.
* `TauCeti.hardy_tail_rpow_weight_le`: its tail form.
* `TauCeti.hardy_rpow_weight_sharp`, `TauCeti.hardy_tail_rpow_weight_sharp`: their constants
  cannot be lowered.
* `TauCeti.hardy_sharp`: the unweighted case `ε = 0`, so `(p / (p - 1))^p` is the best constant
  in `TauCeti.hardy_le`.
* `TauCeti.setLIntegral_Ioc_multHaar_ne_top`: for `θ > 0`, `1 ≤ p ≤ ∞` and an almost everywhere
  measurable `ψ`, the prefix integral `a(s) = ∫₀ˢ ψ(r) dr / r` is finite when
  `‖r ^ (-θ) ψ‖_{L^p(dr / r)}` is.
* `TauCeti.setLIntegral_Ici_multHaar_ne_top`: likewise the tail integral
  `b(s) = ∫ₛ^∞ ψ(r) dr / r`, `s > 0`, is finite when `‖r ^ θ ψ‖_{L^p(dr / r)}` is.
* `TauCeti.lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_le`: for `θ > 0`, `1 ≤ p < ∞` and an
  almost everywhere measurable `ψ`, Hölder's inequality and the prefix inequality bound
  `∫ (r ^ (-θ) a(r)) ^ (p - 1) r ^ (-θ) ψ(r) dr / r` by `θ ^ (1 - p)` times the `p`-th power of
  `‖r ^ (-θ) ψ‖_{L^p(dr / r)}`.
* `TauCeti.lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_mul_setLIntegral_Ici_rpow_le`: its
  form with a power of a weighted tail integral as a third factor, through Hölder's inequality with
  three factors and both Hardy inequalities.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Lemma 5.3.1.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 330.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1 and its proof, pp. 3–4.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

/-- The homogeneous Schur kernel `1_{0 < s ≤ t} (s / t) ^ θ` on `(0, ∞) × (0, ∞)`. Its transpose
`(t, s) ↦ hardyKernel θ s t` is the kernel of the tail Hardy operator. -/
private noncomputable def hardyKernel (θ t s : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ 0 < s ∧ s ≤ t then ENNReal.ofReal ((s / t) ^ θ) else 0

private theorem measurable_uncurry_hardyKernel (θ : ℝ) :
    Measurable (Function.uncurry (hardyKernel θ)) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)))
    (((measurable_snd.div measurable_fst).pow_const θ).ennreal_ofReal) measurable_const

private theorem measurable_uncurry_hardyKernel_swap (θ : ℝ) :
    Measurable (Function.uncurry fun t s ↦ hardyKernel θ s t) :=
  (measurable_uncurry_hardyKernel θ).comp measurable_swap

private theorem lintegral_hardyKernel_row {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    ∫⁻ s, hardyKernel θ t s ∂multHaar = ENNReal.ofReal θ⁻¹ := by
  have hae : hardyKernel θ t =ᵐ[multHaar]
      (Iic t).indicator fun s ↦ ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal (s ^ θ) := by
    filter_upwards [ae_pos_multHaar] with s hs
    by_cases hst : s ≤ t
    · simp only [hardyKernel, ht, hs, hst, and_self, ↓reduceIte, indicator_of_mem (mem_Iic.2 hst)]
      rw [Real.div_rpow hs.le ht.le, div_eq_mul_inv, mul_comm, ← Real.rpow_neg ht.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    · simp [hardyKernel, hst]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Iic,
    lintegral_const_mul _ (by fun_prop), lintegral_Iic_multHaar_rpow hθ ht,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos ht θ).ne', one_mul]

private theorem lintegral_hardyKernel_col {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    ∫⁻ t, hardyKernel θ t s ∂multHaar = ENNReal.ofReal θ⁻¹ := by
  have hae : (fun t ↦ hardyKernel θ t s) =ᵐ[multHaar] fun t ↦ hardyKernel θ 1 (s / t) := by
    filter_upwards [ae_pos_multHaar] with t ht
    simp only [hardyKernel, ht, hs, zero_lt_one, div_pos hs ht, true_and, div_one, div_le_one ht]
  have hm : Measurable (hardyKernel θ 1) :=
    (measurable_uncurry_hardyKernel θ).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_congr_ae hae, (measurePreserving_div_left_multHaar hs).lintegral_comp hm,
    lintegral_hardyKernel_row hθ one_pos]

/-- **Prefix Hardy inequality** in multiplicative Haar form: for `θ > 0` and `1 ≤ q ≤ ∞`,
`‖t ↦ t ^ (-θ) ∫₀ᵗ ψ(s) ds / s‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ (-θ) ψ(s)‖_{L^q(ds / s)}`. -/
theorem eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le {θ : ℝ} (hθ : 0 < θ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {ψ : ℝ → ℝ≥0∞} (hψ : AEMeasurable ψ multHaar) :
    eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-θ)) * ∫⁻ s in Ioc 0 t, ψ s ∂multHaar) q multHaar ≤
      ENNReal.ofReal θ⁻¹ * eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (-θ)) * ψ s) q multHaar := by
  set g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-θ)) * ψ s
  have hg : AEMeasurable g multHaar :=
    ((measurable_id.pow_const (-θ)).ennreal_ofReal).aemeasurable.mul hψ
  have hae : (fun t ↦ ENNReal.ofReal (t ^ (-θ)) * ∫⁻ s in Ioc 0 t, ψ s ∂multHaar) =ᵐ[multHaar]
      fun t ↦ ∫⁻ s, hardyKernel θ t s * g s ∂multHaar := by
    filter_upwards [ae_pos_multHaar] with t ht
    rw [← lintegral_const_mul'' _ hψ.restrict, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioc 0 t
    · have hpow : (s / t) ^ θ * s ^ (-θ) = t ^ (-θ) := by
        rw [Real.div_rpow hs.1.le ht.le, Real.rpow_neg hs.1.le, Real.rpow_neg ht.le,
          div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs.1 θ).ne',
          one_mul]
      simp only [indicator_of_mem hs, hardyKernel, ht, hs.1, hs.2, and_self, ↓reduceIte, g]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hs.1.le ht.le) θ), hpow]
    · rw [indicator_of_notMem hs, hardyKernel, ite_eq_right fun h ↦ hs ⟨h.2.1, h.2.2⟩, zero_mul]
  rw [eLpNorm_congr_ae hae]
  exact (eLpNorm_lintegral_mul_le (measurable_uncurry_hardyKernel θ).aemeasurable hg hq
    (ae_pos_multHaar.mono fun t ht ↦ (lintegral_hardyKernel_row hθ ht).le)
    (ae_pos_multHaar.mono fun s hs ↦ (lintegral_hardyKernel_col hθ hs).le)).trans_eq <| by
      rw [mul_comm (_ ^ _), ENNReal.rpow_mul_rpow_one_sub _ (by positivity)
        (sub_nonneg.1 (by simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hq))]

/-- **Prefix Hardy inequality** for Lebesgue integrals on `(0, t]`: for `θ > 0` and `1 ≤ q ≤ ∞`,
`‖t ↦ t ^ (-θ) ∫₀ᵗ φ(s) ds‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ (1 - θ) φ(s)‖_{L^q(ds / s)}`. -/
theorem eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le {θ : ℝ} (hθ : 0 < θ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ (volume.restrict (Ioi 0))) :
    eLpNorm (fun t ↦ ENNReal.ofReal (t ^ (-θ)) * ∫⁻ s in Ioc 0 t, φ s) q multHaar ≤
      ENNReal.ofReal θ⁻¹ * eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (1 - θ)) * φ s) q multHaar := by
  have hφ_mh : AEMeasurable φ multHaar :=
    hφ.mono_ac multHaar_absolutelyContinuous_volume_Ioi
  simp_rw [setLIntegral_eq_setLIntegral_multHaar measurableSet_Ioc Ioc_subset_Ioi_self]
  refine (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ hq
    (measurable_id.ennreal_ofReal.aemeasurable.mul hφ_mh)).trans_eq ?_
  congr 1; refine eLpNorm_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
  dsimp only [Pi.mul_apply, id_eq]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add_one hs.ne',
    neg_add_eq_sub]

/-- **Tail Hardy inequality** in multiplicative Haar form: for `θ > 0` and `1 ≤ q ≤ ∞`,
`‖t ↦ t ^ θ ∫_t^∞ ψ(s) ds / s‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ θ ψ(s)‖_{L^q(ds / s)}`. -/
theorem eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le {θ : ℝ} (hθ : 0 < θ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {ψ : ℝ → ℝ≥0∞} (hψ : AEMeasurable ψ multHaar) :
    eLpNorm (fun t ↦ ENNReal.ofReal (t ^ θ) * ∫⁻ s in Ici t, ψ s ∂multHaar) q multHaar ≤
      ENNReal.ofReal θ⁻¹ * eLpNorm (fun s ↦ ENNReal.ofReal (s ^ θ) * ψ s) q multHaar := by
  set g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ θ) * ψ s
  have hg : AEMeasurable g multHaar :=
    ((measurable_id.pow_const θ).ennreal_ofReal).aemeasurable.mul hψ
  have hae : (fun t ↦ ENNReal.ofReal (t ^ θ) * ∫⁻ s in Ici t, ψ s ∂multHaar) =ᵐ[multHaar]
      fun t ↦ ∫⁻ s, hardyKernel θ s t * g s ∂multHaar := by
    filter_upwards [ae_pos_multHaar] with t ht
    rw [← lintegral_const_mul'' _ hψ.restrict, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ici t
    · have hs0 : 0 < s := ht.trans_le hs
      have hst : t ≤ s := hs
      have hpow : (t / s) ^ θ * s ^ θ = t ^ θ := by
        rw [Real.div_rpow ht.le hs0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs0 θ).ne']
      simp only [indicator_of_mem hs, hardyKernel, hs0, ht, hst, and_self, ↓reduceIte, g]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ht.le hs0.le) θ), hpow]
    · rw [indicator_of_notMem hs, hardyKernel, ite_eq_right fun h ↦ hs h.2.2, zero_mul]
  rw [eLpNorm_congr_ae hae]
  exact (eLpNorm_lintegral_mul_le (measurable_uncurry_hardyKernel_swap θ).aemeasurable hg hq
    (ae_pos_multHaar.mono fun t ht ↦ (lintegral_hardyKernel_col hθ ht).le)
    (ae_pos_multHaar.mono fun s hs ↦ (lintegral_hardyKernel_row hθ hs).le)).trans_eq <| by
      rw [mul_comm (_ ^ _), ENNReal.rpow_mul_rpow_one_sub _ (by positivity)
        (sub_nonneg.1 (by simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hq))]

/-- **Tail Hardy inequality** for Lebesgue integrals on `[t, ∞)`: for `θ > 0` and `1 ≤ q ≤ ∞`,
`‖t ↦ t ^ θ ∫_t^∞ φ(s) ds‖_{L^q(dt / t)} ≤ θ⁻¹ ‖s ↦ s ^ (1 + θ) φ(s)‖_{L^q(ds / s)}`. -/
theorem eLpNorm_rpow_mul_setLIntegral_Ici_le {θ : ℝ} (hθ : 0 < θ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ (volume.restrict (Ioi 0))) :
    eLpNorm (fun t ↦ ENNReal.ofReal (t ^ θ) * ∫⁻ s in Ici t, φ s) q multHaar ≤
      ENNReal.ofReal θ⁻¹ * eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (1 + θ)) * φ s) q multHaar := by
  have hφ_mh : AEMeasurable φ multHaar :=
    hφ.mono_ac multHaar_absolutelyContinuous_volume_Ioi
  have hlhs : (fun t ↦ ENNReal.ofReal (t ^ θ) * ∫⁻ s in Ici t, φ s) =ᵐ[multHaar]
      fun t ↦ ENNReal.ofReal (t ^ θ) * ∫⁻ s in Ici t, ENNReal.ofReal s * φ s ∂multHaar :=
    ae_pos_multHaar.mono fun t ht ↦ by
      dsimp only; rw [setLIntegral_eq_setLIntegral_multHaar measurableSet_Ici (Ici_subset_Ioi.2 ht)]
  rw [eLpNorm_congr_ae hlhs]
  refine (eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le hθ hq
    (measurable_id.ennreal_ofReal.aemeasurable.mul hφ_mh)).trans_eq ?_
  congr 1; refine eLpNorm_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
  dsimp only [Pi.mul_apply, id_eq]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add_one hs.ne',
    add_comm θ 1]

/-- A bound `‖t ^ a g t‖_{Lᵖ(dt / t)} ≤ c⁻¹ ‖t ^ (a + 1) f t‖_{Lᵖ(dt / t)}` with
`a = ε - 1 + 1/p`, raised to the power `p`:
`∫₀^∞ g^p x^(p(ε - 1)) dx ≤ c^(-p) ∫₀^∞ f^p x^(εp) dx`. Each weighted Hardy inequality below
supplies its own identities for `a` and `a + 1`. -/
private theorem setLIntegral_rpow_weight_le_of_eLpNorm_le {p ε a b c : ℝ} (hp : 0 < p)
    (hc : 0 < c) (ha : a = ε - 1 + p⁻¹) (hb : b = a + 1) {g f : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g multHaar) (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (H : eLpNorm (fun t ↦ ENNReal.ofReal (t ^ a) * g t) (ENNReal.ofReal p) multHaar ≤
      ENNReal.ofReal c⁻¹ *
        eLpNorm (fun t ↦ ENNReal.ofReal (t ^ b) * f t) (ENNReal.ofReal p) multHaar) :
    ∫⁻ x in Ioi 0, g x ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal (c ^ (-p)) * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hα : a * p - 1 = p * (ε - 1) := by rw [ha]; field_simp; ring
  have hβ : b * p - 1 = ε * p := by rw [hb, ha]; field_simp; ring
  have h := setLIntegral_rpow_weight_le_of_eLpNorm_multHaar_le hp hg
    (hf.mono_ac multHaar_absolutelyContinuous_volume_Ioi) H
  rwa [hα, hβ, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hc.le) hp.le,
    ← Real.rpow_neg_eq_inv_rpow] at h

/-- **Hardy's inequality with a power weight** (Hardy–Littlewood–Pólya, Theorem 330;
Balinsky–Evans–Lewis, Theorem 1.2.1, (1.2.1)): for `p ≥ 1` and `ε < 1 - 1/p`,
`∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_rpow_weight_le {p ε : ℝ} (hp : 1 ≤ p) (hε : ε < 1 - p⁻¹) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hc : 0 < 1 - p⁻¹ - ε := by linarith
  exact setLIntegral_rpow_weight_le_of_eLpNorm_le (zero_lt_one.trans_le hp) hc (by ring)
    (by ring) (monotone_setLIntegral_Ioc f 0).measurable.aemeasurable hf
    (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le hc (ENNReal.one_le_ofReal.2 hp) hf)

/-- At the weight exponent `ε = 0`, the constant `(1 - 1/p - ε)^(-p)` of the weighted Hardy
inequality is `(p / (p - 1))^p`. -/
private theorem one_sub_inv_sub_zero_rpow_neg {p : ℝ} (hp : 1 < p) :
    (1 - p⁻¹ - 0) ^ (-p) = (p / (p - 1)) ^ p := by
  rw [sub_zero, (Real.HolderConjugate.conjExponent hp).one_sub_inv, Real.rpow_neg_eq_inv_rpow,
    inv_inv, Real.conjExponent]

/-- **Hardy's inequality** (Hardy–Littlewood–Pólya, Theorem 327): for `p > 1`,
`∫₀^∞ ((∫₀ˣ f) / x)^p dx ≤ (p / (p - 1))^p ∫₀^∞ f^p dx`. This is the case `ε = 0` of
`TauCeti.hardy_rpow_weight_le`. -/
theorem hardy_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ((∫⁻ t in Ioc 0 x, f t) / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, f x ^ p := by
  have h := hardy_rpow_weight_le hp.le (ε := 0) (by linarith [inv_lt_one_of_one_lt₀ hp]) hf
  simp only [one_sub_inv_sub_zero_rpow_neg hp, zero_mul, Real.rpow_zero, ENNReal.ofReal_one,
    mul_one, zero_sub, mul_neg] at h
  exact le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
    ENNReal.div_ofReal_rpow_of_pos hx _) h

/-- **The tail form of Hardy's inequality with a power weight** (Balinsky–Evans–Lewis,
Theorem 1.2.1, (1.2.2); Hardy–Littlewood–Pólya, Theorem 330): for `p ≥ 1` and `ε > 1 - 1/p`,
`∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_tail_rpow_weight_le {p ε : ℝ} (hp : 1 ≤ p) (hε : 1 - p⁻¹ < ε) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hc : 0 < ε - 1 + p⁻¹ := by linarith
  have hanti : Antitone fun t ↦ ∫⁻ s in Ici t, f s :=
    fun _ _ hst ↦ lintegral_mono_set (Ici_subset_Ici.2 hst)
  exact setLIntegral_rpow_weight_le_of_eLpNorm_le (zero_lt_one.trans_le hp) hc rfl
    (add_comm _ _) hanti.measurable.aemeasurable hf
    (eLpNorm_rpow_mul_setLIntegral_Ici_le hc (ENNReal.one_le_ofReal.2 hp) hf)

/-- A constant below `θ ^ (-p)` stays below `(θ + δ) ^ (-p)` for some `δ > 0`. This is the room
left by a constant below the best one in the weighted Hardy inequalities. -/
private theorem exists_pos_lt_ofReal_add_rpow_neg {p θ : ℝ} (hθ : 0 < θ) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (θ ^ (-p))) :
    ∃ δ : ℝ, c < ENNReal.ofReal ((θ + δ) ^ (-p)) ∧ 0 < δ := by
  have hcont : ContinuousAt (fun δ : ℝ ↦ ENNReal.ofReal ((θ + δ) ^ (-p))) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp <|
      (Real.continuousAt_rpow_const _ _ (Or.inl (by simpa using hθ.ne'))).comp
        (continuousAt_const.add continuousAt_id)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [add_zero] at hlim
  exact ((hlim.eventually (eventually_gt_nhds hc)).and self_mem_nhdsWithin).exists

/-- `(x ^ s) ^ p * x ^ r = x ^ (s * p + r)` in `ℝ≥0∞`, for `x > 0` and `p ≥ 0`: the right-hand
integrand of the weighted Hardy inequality at a power of `x`. -/
private theorem ofReal_rpow_rpow_mul_ofReal_rpow {x s p r : ℝ} (hx : 0 < x) (hp : 0 ≤ p) :
    ENNReal.ofReal (x ^ s) ^ p * ENNReal.ofReal (x ^ r) = ENNReal.ofReal (x ^ (s * p + r)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx.le _) hp, ← Real.rpow_mul hx.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_add hx]

/-- `(x ^ s / b) ^ p * x ^ r = b ^ (-p) * x ^ (s * p + r)` in `ℝ≥0∞`, for `x > 0`, `b > 0` and
`p ≥ 0`: the left-hand integrand of the weighted Hardy inequality at a power of `x`. -/
private theorem ofReal_rpow_div_rpow_mul_ofReal_rpow {x b s p r : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hp : 0 ≤ p) :
    ENNReal.ofReal (x ^ s / b) ^ p * ENNReal.ofReal (x ^ r) =
      ENNReal.ofReal (b ^ (-p)) * ENNReal.ofReal (x ^ (s * p + r)) := by
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hb.le), ENNReal.mul_rpow_of_nonneg _ _ hp,
    mul_assoc, ofReal_rpow_rpow_mul_ofReal_rpow hx hp,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hb.le) hp, Real.inv_rpow hb.le, Real.rpow_neg hb.le]

/-- **The constant of Hardy's inequality with a power weight cannot be lowered**
(Balinsky–Evans–Lewis, Theorem 1.2.1, p. 4; Hardy–Littlewood–Pólya, Theorems 327 and 330): for
`p > 0`, `ε < 1 - 1/p` and every `c < (1 - 1/p - ε)^(-p)` there is a measurable `f` with
`∫₀^∞ f^p x^(εp) dx < ∞` and
`c ∫₀^∞ f^p x^(εp) dx < ∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx`.
For `p ≥ 1`, together with `TauCeti.hardy_rpow_weight_le`, the constant is best possible. -/
theorem hardy_rpow_weight_sharp {p ε : ℝ} (hp : 0 < p) (hε : ε < 1 - p⁻¹) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p))) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧
      ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ∞ ∧
      c * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) <
        ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
  obtain ⟨δ, hcδ, hδ⟩ := exists_pos_lt_ofReal_add_rpow_neg (by linarith) hc
  set a := δ - ε - p⁻¹ with ha
  have ha1 : 0 < a + 1 := by linarith
  have hδp : 0 < δ * p := mul_pos hδ hp
  set f : ℝ → ℝ≥0∞ := (Ioc 0 1).indicator fun x ↦ ENNReal.ofReal (x ^ a) with hf
  -- Both sides reduce to the integral of `x ^ (δ * p - 1)` over `(0, 1]`, which is `(δ * p)⁻¹`.
  have hI : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (δ * p - 1)) = ENNReal.ofReal (δ * p)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_ofReal_rpow_Ioo (by linarith)
      zero_le_one, sub_add_cancel, Real.one_rpow, one_div]
  have hR : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) = ENNReal.ofReal (δ * p)⁻¹ := by
    calc ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p))
        = ∫⁻ x in Ioi 0, (Ioc 0 1).indicator (fun x ↦ ENNReal.ofReal (x ^ (δ * p - 1))) x :=
          setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      _ = ENNReal.ofReal (δ * p)⁻¹ := by
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_self_of_subset_left Ioc_subset_Ioi_self, hI]
    by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
    · rw [hf, indicator_of_mem hx1, indicator_of_mem hx1,
        ofReal_rpow_rpow_mul_ofReal_rpow hx hp.le]
      congr 2
      rw [ha]; field_simp; ring
    · rw [hf, indicator_of_notMem hx1, indicator_of_notMem hx1, ENNReal.zero_rpow_of_pos hp,
        zero_mul]
  have hL : ENNReal.ofReal ((1 - p⁻¹ - ε + δ) ^ (-p)) * ENNReal.ofReal (δ * p)⁻¹ ≤
      ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
    rw [← hI, ← lintegral_const_mul _ (by fun_prop)]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_))
      (lintegral_mono_set Ioc_subset_Ioi_self)
    have hF : ∫⁻ t in Ioc 0 x, f t = ENNReal.ofReal (x ^ (a + 1) / (a + 1)) := by
      rw [hf, setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          indicator_of_mem (⟨ht.1, ht.2.trans hx.2⟩ : t ∈ Ioc (0 : ℝ) 1) _,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_ofReal_rpow_Ioo (by linarith) hx.1.le]
    rw [hF, ofReal_rpow_div_rpow_mul_ofReal_rpow hx.1 ha1 hp.le]
    congr 3
    · rw [ha]; ring
    · rw [ha]; field_simp; ring
  refine ⟨f, (measurable_id.pow_const a).ennreal_ofReal.indicator measurableSet_Ioc,
    hR ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hR]
  exact (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (inv_pos.2 hδp)).ne'
    ENNReal.ofReal_ne_top hcδ).trans_le hL

/-- **The constant of Hardy's inequality cannot be lowered** (Hardy–Littlewood–Pólya,
Theorem 327): for `p > 1` and every `c < (p / (p - 1))^p` there is a measurable `f` with
`∫₀^∞ f^p dx < ∞` and `c ∫₀^∞ f^p dx < ∫₀^∞ ((∫₀ˣ f) / x)^p dx`. Together with
`TauCeti.hardy_le`, `(p / (p - 1))^p` is the best constant. This is the case `ε = 0` of
`TauCeti.hardy_rpow_weight_sharp`. -/
theorem hardy_sharp {p : ℝ} (hp : 1 < p) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal ((p / (p - 1)) ^ p)) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ ∫⁻ x in Ioi 0, f x ^ p ≠ ∞ ∧
      c * ∫⁻ x in Ioi 0, f x ^ p <
        ∫⁻ x in Ioi 0, ((∫⁻ t in Ioc 0 x, f t) / ENNReal.ofReal x) ^ p := by
  obtain ⟨f, hf, hfin, hlt⟩ := hardy_rpow_weight_sharp (zero_lt_one.trans hp) (ε := 0)
    (by linarith [inv_lt_one_of_one_lt₀ hp]) ((one_sub_inv_sub_zero_rpow_neg hp).symm ▸ hc)
  simp only [zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_sub, mul_neg]
    at hfin hlt
  exact ⟨f, hf, hfin, hlt.trans_eq (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
    (ENNReal.div_ofReal_rpow_of_pos hx _).symm)⟩

/-- **The constant of the tail form of Hardy's inequality with a power weight cannot be lowered**
(Balinsky–Evans–Lewis, Theorem 1.2.1, p. 4): for `p > 0`, `ε > 1 - 1/p` and every
`c < (ε - 1 + 1/p)^(-p)` there is a measurable `f` with `∫₀^∞ f^p x^(εp) dx < ∞` and
`c ∫₀^∞ f^p x^(εp) dx < ∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx`.
For `p ≥ 1`, together with `TauCeti.hardy_tail_rpow_weight_le`, the constant is best possible. -/
theorem hardy_tail_rpow_weight_sharp {p ε : ℝ} (hp : 0 < p) (hε : 1 - p⁻¹ < ε) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p))) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧
      ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ∞ ∧
      c * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) <
        ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
  obtain ⟨δ, hcδ, hδ⟩ := exists_pos_lt_ofReal_add_rpow_neg (by linarith) hc
  set a := -δ - ε - p⁻¹ with ha
  have ha1 : 0 < -(a + 1) := by linarith
  have hδp : 0 < δ * p := mul_pos hδ hp
  set f : ℝ → ℝ≥0∞ := (Ioi 1).indicator fun x ↦ ENNReal.ofReal (x ^ a) with hf
  -- Both sides reduce to the integral of `x ^ (-(δ * p) - 1)` over `(1, ∞)`, which is `(δ * p)⁻¹`.
  have hI : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-(δ * p) - 1)) =
      ENNReal.ofReal (δ * p)⁻¹ := by
    rw [lintegral_ofReal_rpow_Ioi_of_lt (by linarith) one_pos, sub_add_cancel, Real.one_rpow,
      neg_div_neg_eq, one_div]
  have hR : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) = ENNReal.ofReal (δ * p)⁻¹ := by
    calc ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p))
        = ∫⁻ x in Ioi 0, (Ioi 1).indicator (fun x ↦ ENNReal.ofReal (x ^ (-(δ * p) - 1))) x :=
          setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      _ = ENNReal.ofReal (δ * p)⁻¹ := by
          rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one), hI]
    by_cases hx1 : x ∈ Ioi (1 : ℝ)
    · rw [hf, indicator_of_mem hx1, indicator_of_mem hx1,
        ofReal_rpow_rpow_mul_ofReal_rpow hx hp.le]
      congr 2
      rw [ha]; field_simp; ring
    · rw [hf, indicator_of_notMem hx1, indicator_of_notMem hx1, ENNReal.zero_rpow_of_pos hp,
        zero_mul]
  have hL : ENNReal.ofReal ((ε - 1 + p⁻¹ + δ) ^ (-p)) * ENNReal.ofReal (δ * p)⁻¹ ≤
      ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) := by
    rw [← hI, ← lintegral_const_mul _ (by fun_prop)]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_))
      (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hF : ∫⁻ t in Ici x, f t = ENNReal.ofReal (x ^ (a + 1) / -(a + 1)) := by
      rw [hf, setLIntegral_congr_fun measurableSet_Ici fun t ht ↦
          indicator_of_mem (hx.trans_le ht : t ∈ Ioi (1 : ℝ)) _,
        ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
        lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hx0, neg_div, div_neg]
    rw [hF, ofReal_rpow_div_rpow_mul_ofReal_rpow hx0 ha1 hp.le]
    congr 3
    · rw [ha]; ring
    · rw [ha]; field_simp; ring
  refine ⟨f, (measurable_id.pow_const a).ennreal_ofReal.indicator measurableSet_Ioi,
    hR ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hR]
  exact (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (inv_pos.2 hδp)).ne'
    ENNReal.ofReal_ne_top hcδ).trans_le hL

/-! ### Prefix integrals against `dt / t` -/

/-- If `t ^ c f(t)` is finite for almost every `t` with respect to `dt / t`, then each interval
`[a, b]` with `0 < a < b` contains a point where `f` is finite, since it has positive mass. -/
private theorem exists_mem_Icc_ne_top_of_ae_ofReal_rpow_mul_lt_top {a b c : ℝ} (ha : 0 < a)
    (hab : a < b) {f : ℝ → ℝ≥0∞} (h : ∀ᵐ t ∂multHaar, ENNReal.ofReal (t ^ c) * f t < ⊤) :
    ∃ t ∈ Icc a b, f t ≠ ⊤ := by
  have hpos : multHaar (Icc a b) ≠ 0 := by
    rw [multHaar_Icc ha hab.le, Ne, ENNReal.ofReal_eq_zero, sub_nonpos, not_le]
    exact Real.log_lt_log ha hab
  obtain ⟨t, ht_mem, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae h)
  refine ⟨t, ht_mem, fun hft ↦ ?_⟩
  simp only [hft, ENNReal.mul_top (ENNReal.ofReal_pos.2
    (Real.rpow_pos_of_pos (ha.trans_le ht_mem.1) _)).ne', lt_self_iff_false] at ht

/-- The prefix integrals `a(s) = ∫₀ˢ ψ(r) dr / r` are finite when `‖r ^ (-θ) ψ‖_{L^p(dr / r)}` is,
for `θ > 0` and `1 ≤ p ≤ ∞`. -/
theorem setLIntegral_Ioc_multHaar_ne_top {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : 0 < θ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hA : eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) p multHaar ≠ ⊤) (s : ℝ) :
    ∫⁻ r in Ioc 0 s, ψ r ∂multHaar ≠ ⊤ := by
  -- By the prefix Hardy inequality `r ↦ r ^ (-θ) a(r)` is finite almost everywhere, so `a` is
  -- finite at some `t ∈ [m, m + 1]`, `m = max s 1`; as `a` is monotone, `a s ≤ a t < ⊤`.
  obtain ⟨t, ht_mem, ht⟩ := exists_mem_Icc_ne_top_of_ae_ofReal_rpow_mul_lt_top
    (lt_max_of_lt_right one_pos) (lt_add_one (max s 1))
    (ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hp).ne'
      ((eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ hp hψ).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.lt_top)).ne)
  exact ne_top_of_le_ne_top ht
    (monotone_setLIntegral_Ioc ψ 0 ((le_max_left s 1).trans ht_mem.1))

/-- The tail integrals `b(s) = ∫ₛ^∞ ψ(r) dr / r`, `s > 0`, are finite when
`‖r ^ θ ψ‖_{L^p(dr / r)}` is, for `θ > 0` and `1 ≤ p ≤ ∞`. -/
theorem setLIntegral_Ici_multHaar_ne_top {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : 0 < θ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hB : eLpNorm (fun r ↦ ENNReal.ofReal (r ^ θ) * ψ r) p multHaar ≠ ⊤) {s : ℝ} (hs : 0 < s) :
    ∫⁻ r in Ici s, ψ r ∂multHaar ≠ ⊤ := by
  -- By the tail Hardy inequality `r ↦ r ^ θ b(r)` is finite almost everywhere, so `b` is finite
  -- at some `t ∈ [s / 2, s]`; as `b` is antitone, `b s ≤ b t < ⊤`.
  obtain ⟨t, ht_mem, ht⟩ := exists_mem_Icc_ne_top_of_ae_ofReal_rpow_mul_lt_top
    (half_pos hs) (half_lt_self hs)
    (ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hp).ne'
      ((eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le hθ hp hψ).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top)).ne)
  exact ne_top_of_le_ne_top ht (antitone_setLIntegral_Ici ψ ht_mem.2)

/-- **Hölder and Hardy for a prefix and a tail integral.** For `θ, η > 0`, `1 ≤ p < ∞`,
`1 ≤ q ≤ ∞`, `Q ≥ 1` and `γ ≥ 0` with `Q / p + γ / q = 1`, with `a(r) = ∫₀ʳ ψ(v) dv / v`,
`b(r) = ∫ᵣ^∞ φ(v) dv / v`, `A = ‖r ^ (-θ) ψ‖_{L^p(dr / r)}` and `B = ‖r ^ η φ‖_{L^q(dr / r)}`,
`∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ψ(r) (r ^ η b(r)) ^ γ dr / r ≤
(θ⁻¹ A) ^ (Q - 1) A (η⁻¹ B) ^ γ`. -/
theorem lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_mul_setLIntegral_Ici_rpow_le {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) (hq : 1 ≤ q)
    {ψ φ : ℝ → ℝ≥0∞} (hψ : AEMeasurable ψ multHaar) (hφ : AEMeasurable φ multHaar) {Q γ : ℝ}
    (hQ : 1 ≤ Q) (hγ : 0 ≤ γ) (hQγ : Q / p.toReal + γ * (q⁻¹).toReal = 1) :
    ∫⁻ r, (ENNReal.ofReal (r ^ (-θ)) * ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (Q - 1) *
        (ENNReal.ofReal (r ^ (-θ)) * ψ r) *
          (ENNReal.ofReal (r ^ η) * ∫⁻ v in Ici r, φ v ∂multHaar) ^ γ ∂multHaar ≤
      (ENNReal.ofReal θ⁻¹ * eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) p multHaar) ^
          (Q - 1) * eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) p multHaar *
        (ENNReal.ofReal η⁻¹ * eLpNorm (fun r ↦ ENNReal.ofReal (r ^ η) * φ r) q multHaar) ^ γ := by
  have hh : AEMeasurable (fun r ↦ ENNReal.ofReal (r ^ (-θ)) *
      ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) multHaar :=
    ((measurable_id.pow_const _).ennreal_ofReal.mul
      (monotone_setLIntegral_Ioc (μ := multHaar) ψ 0).measurable).aemeasurable
  have hψ' : AEMeasurable (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) multHaar :=
    (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-θ))).aemeasurable.mul hψ
  have hw : AEMeasurable (fun r ↦ ENNReal.ofReal (r ^ η) * ∫⁻ v in Ici r, φ v ∂multHaar)
      multHaar :=
    ((measurable_id.pow_const _).ennreal_ofReal.mul
      (antitone_setLIntegral_Ici (μ := multHaar) φ).measurable).aemeasurable
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop
  have h := lintegral_rpow_sub_one_mul_mul_rpow_le hh hψ' hw hQ hP hγ
    (zero_lt_one.trans_le hq).ne' hQγ
  rw [ENNReal.ofReal_toReal hptop] at h
  exact h.trans (mul_le_mul' (mul_le_mul_left (ENNReal.rpow_le_rpow
    (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ hp hψ) (by linarith)) _)
    (ENNReal.rpow_le_rpow (eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le hη hq hφ) hγ))

/-- **Hölder and Hardy for prefix integrals.** For `θ > 0` and `1 ≤ p < ∞`, with
`a(r) = ∫₀ʳ ψ(v) dv / v` and `A = ‖r ^ (-θ) ψ‖_{L^p(dr / r)}`,
`∫ (r ^ (-θ) a(r)) ^ (p - 1) r ^ (-θ) ψ(r) dr / r ≤ (θ⁻¹ A) ^ (p - 1) A`. -/
theorem lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_le {θ : ℝ} (hθ : 0 < θ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hptop : p ≠ ⊤) {ψ : ℝ → ℝ≥0∞} (hψ : AEMeasurable ψ multHaar) :
    ∫⁻ r, (ENNReal.ofReal (r ^ (-θ)) * ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (p.toReal - 1) *
        (ENNReal.ofReal (r ^ (-θ)) * ψ r) ∂multHaar ≤
      (ENNReal.ofReal θ⁻¹ * eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) p multHaar) ^
          (p.toReal - 1) * eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) p multHaar := by
  -- The case `γ = 0` of the three-factor bound, with a vanishing tail integrand.
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  simpa using lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_mul_setLIntegral_Ici_rpow_le hθ
    one_pos hp hptop le_rfl hψ (aemeasurable_const (b := (0 : ℝ≥0∞))) hP le_rfl (q := 1)
    (by simp [div_self (by linarith : p.toReal ≠ 0)])

end TauCeti
