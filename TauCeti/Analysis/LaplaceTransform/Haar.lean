/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.LaplaceTransform.Bromwich

/-!
# Haar's method for inverse Laplace transforms

Let `q` and `f` be the inverse Laplace transforms of `Q` and `F` on the line `Re z = c`, given
by improper Bromwich integrals

`q(t) = lim_{η → ∞} (2πi)⁻¹ ∫_{c-iη}^{c+iη} e^{tz} Q(z) dz`,

and likewise `f` from `F`. Haar's method compares `q` with a known `f` through the difference
`Q - F` on the line. If `τ ↦ Q(c + iτ) - F(c + iτ)` is integrable on `ℝ`, the Bromwich integral
of `Q - F` converges absolutely, so that
`q(t) - f(t) = (2π)⁻¹ e^{ct} ∫ e^{itτ} (Q - F)(c + iτ) dτ`; by the Riemann–Lebesgue lemma,
`q(t) = f(t) + o(e^{ct})` as `t → +∞` (DLMF 2.4.8). If moreover the derivatives of `Q - F` of
order at most `m` are integrable on the line, integrating by parts `m` times improves this to
`q(t) = f(t) + o(t^{-m} e^{ct})` (DLMF 2.4.9).

## Main results

* `TauCeti.isLittleO_inverseLaplace_sub_exp`: DLMF 2.4.8, `q(t) - f(t) = o(e^{ct})`.
* `TauCeti.isLittleO_inverseLaplace_sub_exp_div_pow_of_differentiable_iteratedDeriv`: if the
  derivatives of `y ↦ (Q - F)(c + iy)` below order `m` are differentiable and those of order at
  most `m` are integrable, then `q(t) - f(t) = o(e^{ct} / t^m)`.
* `TauCeti.isLittleO_inverseLaplace_sub_exp_div_pow`: DLMF 2.4.9, the same conclusion when
  `Q - F` is analytic on the line and its complex derivatives of order at most `m` are integrable
  there.

## Implementation notes

The Bromwich integrals are written with the path `z = c + iy`, `dz = i dy`, as
`(2πi)⁻¹ ∫_{-η}^{η} e^{t(c+iy)} Q(c+iy) i dy`, as in `TauCeti.tendsto_inverseLaplace_sub`.
When `F` is locally integrable on the line, the truncated Bromwich integrals of `Q` and `F`
differ by that of `Q - F`, which converges by `TauCeti.tendsto_inverseLaplace_of_integrable`.
Otherwise neither `F` nor `Q` is locally integrable there, both truncated integrals are eventually
the junk value `0` of the interval integral, and `q = f = 0`; so no hypothesis on `F` alone is
needed.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 2 (F. W. J. Olver and R. Wong),
  §2.4(ii), <https://dlmf.nist.gov/2.4.ii>, equations 2.4.6–2.4.9.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex Asymptotics
open scoped Topology Real FourierTransform

namespace TauCeti

/-- On the line `Re z = c`, two improper Bromwich integrals `q(t)` and `f(t)` whose transforms
differ by an integrable function differ by `(2π)⁻¹ e^{ct}` times a value of the Fourier transform
of that difference, provided the second transform is locally integrable on the line. -/
private theorem inverseLaplace_sub_eq_fourier {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c t : ℝ}
    (hq : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hF : LocallyIntegrable fun y : ℝ ↦ F (c + y * I))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) :
    q t - f t = (2 * π : ℂ)⁻¹ * Real.exp (c * t) *
      𝓕 (fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) ((2 * π)⁻¹ • -t) := by
  have hφ : Continuous fun y : ℝ ↦ cexp (t * (c + y * I)) := by fun_prop
  have hg : Integrable fun y : ℝ ↦ cexp (t * (c + y * I)) * (Q (c + y * I) - F (c + y * I)) :=
    hQF.bdd_mul (c := Real.exp (c * t)) hφ.aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Complex.norm_exp]
      simp [mul_comm])
  refine (tendsto_nhds_unique ((hq.sub hf).congr fun η ↦ ?_)
    (tendsto_inverseLaplace_of_integrable (R := fun z ↦ Q z - F z) hg)).trans ?_
  · have hFi : IntervalIntegrable (fun y : ℝ ↦ cexp (t * (c + y * I)) * F (c + y * I) * I)
        volume (-η) η :=
      ((hF.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.continuousOn_mul
        hφ.continuousOn).mul_const I
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (hFi.add (hg.mul_const I).intervalIntegrable |>.congr fun y _ ↦ by ring) hFi]
    congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  · rw [← integral_exp_smul_eq_fourier, mul_assoc, ← integral_const_mul (Real.exp (c * t) : ℂ)]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- If `y ↦ G(c + iy)` is not locally integrable, then, for every `t`, the truncated Bromwich
integrals of `G` on the line `Re z = c` are eventually the junk value `0`. -/
private theorem eventually_intervalIntegral_bromwich_eq_zero {G : ℂ → ℂ} {c : ℝ} (t : ℝ)
    (hG : ¬LocallyIntegrable fun y : ℝ ↦ G (c + y * I)) :
    ∀ᶠ η in atTop, ∫ y in -η..η, cexp (t * (c + y * I)) * G (c + y * I) * I = 0 := by
  rw [locallyIntegrable_iff] at hG
  push Not at hG
  obtain ⟨K, hK, hKi⟩ := hG
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  filter_upwards [eventually_ge_atTop (max R 0)] with η hη
  refine intervalIntegral.integral_undef fun hi ↦ hKi ?_
  have hη0 : -η ≤ η := by linarith [le_max_right R 0]
  have h := hi.continuousOn_mul (g := fun y : ℝ ↦ (cexp (t * (c + y * I)) * I)⁻¹)
    (by fun_prop (disch := exact fun y _ ↦ mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hη0] at h
  refine (h.congr_fun (fun y _ ↦ ?_) measurableSet_Icc).mono_set (hR.trans ?_)
  · field_simp [Complex.exp_ne_zero]
  · rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Icc_subset_Icc (by linarith [le_max_left R 0]) (by linarith [le_max_left R 0])

/-- The common estimate behind Haar's method: if the Fourier transform of
`y ↦ Q(c + iy) - F(c + iy)` is `o(|u|^{-m})`, then `q(t) - f(t) = o(e^{ct} / t^m)`. -/
private theorem isLittleO_inverseLaplace_sub_of_fourier {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c : ℝ}
    {m : ℕ}
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))
    (hdec : 𝓕 (fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) =o[cocompact ℝ] fun u ↦ (u ^ m)⁻¹) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m := by
  by_cases hF : LocallyIntegrable fun y : ℝ ↦ F (c + y * I)
  · have hξ : Tendsto (fun t : ℝ ↦ (2 * π)⁻¹ • -t) atTop (cocompact ℝ) :=
      (tendsto_neg_atTop_atBot.const_mul_atBot (by positivity)).mono_right atBot_le_cocompact
    have h1 : (fun t : ℝ ↦ (((2 * π)⁻¹ • -t) ^ m)⁻¹) =O[atTop] fun t ↦ (t ^ m)⁻¹ :=
      .of_bound ((2 * π) ^ m) (.of_forall fun t ↦ le_of_eq (by
        simp [mul_pow, abs_of_pos Real.pi_pos, mul_comm]))
    have h2 : (fun t : ℝ ↦ (2 * π : ℂ)⁻¹ * Real.exp (c * t)) =O[atTop]
        fun t ↦ Real.exp (c * t) :=
      .of_bound (2 * π)⁻¹ (.of_forall fun t ↦ le_of_eq (by
        simp [abs_of_pos Real.pi_pos, Complex.norm_exp]))
    refine (h2.mul_isLittleO ((hdec.comp_tendsto hξ).trans_isBigO h1)).congr' ?_
      (.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
    filter_upwards [hq, hf] with t hqt hft
    exact (inverseLaplace_sub_eq_fourier hqt hft hF hQF).symm
  · -- otherwise neither `F` nor `Q` is locally integrable on the line, every truncated Bromwich
    -- integral is eventually the junk value `0`, and so `q(t) = f(t) = 0`
    have hQ : ¬LocallyIntegrable fun y : ℝ ↦ Q (c + y * I) := fun h ↦
      hF (by convert h.sub hQF.locallyIntegrable using 1; ext y; simp)
    have h0 {G : ℂ → ℂ} {g : ℂ} {t : ℝ} (hG : ¬LocallyIntegrable fun y : ℝ ↦ G (c + y * I))
        (hg : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (c + y * I)) * G (c + y * I) * I) atTop (𝓝 g)) : g = 0 := by
      refine tendsto_nhds_unique hg (Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℂ))))
      filter_upwards [eventually_intervalIntegral_bromwich_eq_zero t hG] with η hη
      rw [hη, mul_zero]
    refine (isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [hq, hf] with t hqt hft
    rw [h0 hQ hqt, h0 hF hft, sub_zero]

/-- **Haar's method** (DLMF 2.4.8). Let `q(t)` and `f(t)` be the improper Bromwich integrals of
`Q` and `F` on the line `Re z = c`, for all large `t`. If `τ ↦ Q(c + iτ) - F(c + iτ)` is
integrable on `ℝ`, then `q(t) = f(t) + o(e^{ct})` as `t → +∞`. -/
theorem isLittleO_inverseLaplace_sub_exp {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c : ℝ}
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) := by
  simpa using isLittleO_inverseLaplace_sub_of_fourier (m := 0) hq hf hQF
    (by simpa using (isLittleO_one_iff ℝ).2
          (Real.zero_at_infty_fourier fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)))

/-- **Haar's method with derivatives**, for a difference differentiable along the line. Let
`q(t)` and `f(t)` be the improper Bromwich integrals of `Q` and `F` on the line `Re z = c`, for
all large `t`. If the derivatives of `g(τ) = Q(c + iτ) - F(c + iτ)` below order `m` are
differentiable on `ℝ` and those of order at most `m` are integrable, then
`q(t) = f(t) + o(t^{-m} e^{ct})` as `t → +∞`. -/
theorem isLittleO_inverseLaplace_sub_exp_div_pow_of_differentiable_iteratedDeriv {Q F : ℂ → ℂ}
    {q f : ℝ → ℂ} {c : ℝ} {m : ℕ}
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hQF : ∀ k < m, Differentiable ℝ (iteratedDeriv k fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)))
    (hQF' : ∀ k ≤ m, Integrable (iteratedDeriv k fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m :=
  isLittleO_inverseLaplace_sub_of_fourier hq hf (by simpa using hQF' 0 m.zero_le)
    (isLittleO_fourier_inv_pow_cocompact hQF hQF')

/-- **Haar's method with derivatives** (DLMF 2.4.9). Let `q(t)` and `f(t)` be the improper
Bromwich integrals of `Q` and `F` on the line `Re z = c`, for all large `t`. If `Q - F` is
analytic at every point of the line and its complex derivatives `(Q - F)^{(k)}` of order `k ≤ m`
are integrable on it, then `q(t) = f(t) + o(t^{-m} e^{ct})` as `t → +∞`. When `Q` and `F` are
themselves analytic on the line, `(Q - F)^{(k)} = Q^{(k)} - F^{(k)}` there (`iteratedDeriv_sub`).
-/
theorem isLittleO_inverseLaplace_sub_exp_div_pow {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c : ℝ} {m : ℕ}
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hQF : ∀ y : ℝ, AnalyticAt ℂ (fun z ↦ Q z - F z) (c + y * I))
    (hQF' : ∀ k ≤ m, Integrable fun y : ℝ ↦ iteratedDeriv k (fun z ↦ Q z - F z) (c + y * I)) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m := by
  have hc : ContDiff ℝ m fun y : ℝ ↦ Q (c + y * I) - F (c + y * I) :=
    contDiff_iff_contDiffAt.2 fun y ↦ ((hQF y).contDiffAt.restrict_scalars ℝ).comp
      (f := fun y : ℝ ↦ (c : ℂ) + y * I) y
        (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)).contDiffAt
  refine isLittleO_inverseLaplace_sub_exp_div_pow_of_differentiable_iteratedDeriv hq hf
    (fun k hk ↦ hc.differentiable_iteratedDeriv k (by exact_mod_cast hk)) fun k hk ↦ ?_
  rw [iteratedDeriv_comp_const_add_ofReal_mul hQF k]
  simpa only [smul_eq_mul] using (hQF' k hk).const_mul (I ^ k)

end TauCeti
