/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.SchurTest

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

## Main declarations

* `TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le`: prefix Hardy inequality (`dt / t`).
* `TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le`: prefix Hardy inequality (`∫₀ᵗ φ(s) ds`).
* `TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le`: tail Hardy inequality (`dt / t`).
* `TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_le`: tail Hardy inequality (`∫_t^∞ φ(s) ds`).
* `TauCeti.hardy_rpow_weight_le`: Hardy's inequality with a power weight.
* `TauCeti.hardy_le`: its unweighted case `ε = 0`, with the constant `(p / (p - 1))^p`.
* `TauCeti.hardy_tail_rpow_weight_le`: its tail form.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Lemma 5.3.1.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 330.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1, p. 3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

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
  have hmono : Monotone fun t ↦ ∫⁻ s in Ioc 0 t, f s :=
    fun _ _ hst ↦ lintegral_mono_set (Ioc_subset_Ioc_right hst)
  exact setLIntegral_rpow_weight_le_of_eLpNorm_le (zero_lt_one.trans_le hp) hc (by ring)
    (by ring) hmono.measurable.aemeasurable hf
    (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le hc (ENNReal.one_le_ofReal.2 hp) hf)

/-- **Hardy's inequality** (Hardy–Littlewood–Pólya, Theorem 327): for `p > 1`,
`∫₀^∞ ((∫₀ˣ f) / x)^p dx ≤ (p / (p - 1))^p ∫₀^∞ f^p dx`. This is the case `ε = 0` of
`TauCeti.hardy_rpow_weight_le`. -/
theorem hardy_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ((∫⁻ t in Ioc 0 x, f t) / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := hardy_rpow_weight_le hp.le (ε := 0) (by linarith [inv_lt_one_of_one_lt₀ hp]) hf
  have hc : (1 - p⁻¹ - 0) ^ (-p) = (p / (p - 1)) ^ p := by
    rw [sub_zero, (Real.HolderConjugate.conjExponent hp).one_sub_inv, Real.rpow_neg_eq_inv_rpow,
      inv_inv, Real.conjExponent]
  simp only [hc, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_sub, mul_neg] at h
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) h
  rw [← ENNReal.ofReal_rpow_of_pos hx, ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg _ _ hp0.le,
    div_eq_mul_inv]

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

end TauCeti
