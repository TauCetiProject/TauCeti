/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.LaplaceTransform.Bromwich
import TauCeti.Analysis.LaplaceTransform.Fourier

/-!
# Haar's method for inverse Laplace transforms

Let `q` and `f` be the inverse Laplace transforms of `Q` and `F` on the line `Re z = c`, given
by improper Bromwich integrals

`q(t) = lim_{η → ∞} (2πi)⁻¹ ∫_{c-iη}^{c+iη} e^{tz} Q(z) dz`,

and likewise `f` from `F`. Haar's method compares `q` with a known `f` through the difference
`Q - F` on the line. Suppose that `τ ↦ Q(c + iτ) - F(c + iτ)` is integrable on `ℝ`. If `F` is
moreover locally integrable on the line, the Bromwich integral of `Q - F` converges absolutely,
so that `q(t) - f(t) = (2π)⁻¹ e^{ct} ∫ e^{itτ} (Q - F)(c + iτ) dτ`; otherwise
`q(t) = f(t) = 0` for all sufficiently large `t`. Either way, by the Riemann–Lebesgue lemma,
`q(t) = f(t) + o(e^{ct})` as `t → +∞` (DLMF 2.4.8). If moreover the derivatives of `Q - F` below
order `m` are differentiable along the line and those of order at most `m` are integrable there,
integrating by parts `m` times improves this to `q(t) = f(t) + o(t^{-m} e^{ct})` (DLMF 2.4.9).

## Main results

* `Filter.Tendsto.inverseLaplace_sub_eq_fourier`: for a fixed `t`, if `Q - F` is integrable
  and `F` locally integrable on the line, then
  `q(t) - f(t) = (2π)⁻¹ e^{ct} 𝓕 (Q - F)(c + i·) (-t / 2π)`.
* `Filter.Eventually.isLittleO_inverseLaplace_sub_exp`: DLMF 2.4.8, `q(t) - f(t) = o(e^{ct})`.
* `Filter.Eventually.isLittleO_inverseLaplace_sub_exp_div_pow_of_differentiable_iteratedDeriv`:
  if the derivatives of `y ↦ (Q - F)(c + iy)` below order `m` are differentiable and those of
  order at most `m` are integrable, then `q(t) - f(t) = o(e^{ct} / t^m)`.
* `Filter.Eventually.isLittleO_inverseLaplace_sub_exp_div_pow`: DLMF 2.4.9, the same conclusion
  when the complex derivatives of `Q - F` below order `m` are differentiable at every point of the
  line and those of order at most `m` are integrable there.
* `TauCeti.isLittleO_exp_div_pow_of_tendsto_inverseLaplace_of_analyticAt`: the holomorphic case
  with integrability stated for the differences of the individual derivatives.
* `MeasureTheory.LocallyIntegrable.sub_eq_integral_of_tendsto_inverseLaplace`: the absolutely
  convergent integral formula for the difference.

## Implementation notes

The Bromwich integrals are written with the path `z = c + iy`, `dz = i dy`, as
`(2πi)⁻¹ ∫_{-η}^{η} e^{t(c+iy)} Q(c+iy) i dy`, as in `TauCeti.tendsto_inverseLaplace_sub`.
Throughout, `Q - F` is assumed integrable on the line. When `F` is also locally integrable
there, the truncated Bromwich integrals of `Q` and `F` differ by that of `Q - F`, which converges
by `MeasureTheory.Integrable.tendsto_inverseLaplace`. Otherwise neither `F` nor `Q` is locally
integrable there, both truncated integrals are eventually the junk value `0` of the interval
integral, and `q(t) = f(t) = 0` for all sufficiently large `t`; so no hypothesis on `F` alone is
needed.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 2 (F. W. J. Olver and R. Wong),
  §2.4(ii), <https://dlmf.nist.gov/2.4.ii>, equations 2.4.6–2.4.9.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/AsymptoticApproximations/Integrals/Watson.lean` (`haar_sub`, `haar_isLittleO`,
`haar_isLittleO_pow'`), where the integrals of the difference are assumed to converge uniformly
for large `t`; here the difference is integrable.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex Asymptotics
open scoped Topology Real FourierTransform

namespace TauCeti

variable {Q F : ℂ → ℂ} {c : ℝ}

/-- **The difference of two inverse Laplace transforms** (DLMF 2.4.6–2.4.7). Let the symmetric
truncations of the Bromwich integrals of `Q` and of `F` on the line `Re z = c` tend to `v` and to
`w` at `t`. If `F` is locally integrable and `Q - F` is integrable along the line, then
`v - w = (2π)⁻¹ ∫ e^{t(c+iy)} (Q - F)(c + iy) dy`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.sub_eq_integral_of_tendsto_inverseLaplace
    {t : ℝ} {v w : ℂ}
    (hF : LocallyIntegrable fun y : ℝ ↦ F (c + y * I))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I))
    (hq : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 v))
    (hf : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 w)) :
    v - w = (2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (c + y * I)) * (Q (c + y * I) - F (c + y * I)) := by
  have he : Integrable fun y : ℝ ↦ cexp (t * (c + y * I)) * (Q - F) (c + y * I) := by
    refine hQF.bdd_mul (c := Real.exp (t * c)) (by fun_prop) (.of_forall fun y ↦ ?_)
    simp [norm_exp]
  refine tendsto_nhds_unique (hq.sub hf)
    (he.tendsto_inverseLaplace.congr fun η ↦ ?_)
  have hFi : IntervalIntegrable (fun y : ℝ ↦ F (c + y * I)) volume (-η) η :=
    (hF.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hQi : IntervalIntegrable (fun y : ℝ ↦ Q (c + y * I)) volume (-η) η := by
    simpa only [sub_add_cancel] using hQF.intervalIntegrable.add hFi
  rw [← mul_sub, ← intervalIntegral.integral_sub ((t.intervalIntegrable_bromwich_iff _ _).mpr hQi)
    ((t.intervalIntegrable_bromwich_iff _ _).mpr hFi)]
  simp only [Pi.sub_apply, mul_sub, sub_mul]

/-- On the line `Re z = c`, two improper Bromwich integrals `q(t)` and `f(t)` whose transforms
differ by an integrable function differ by `(2π)⁻¹ e^{ct}` times a value of the Fourier transform
of that difference, provided the second transform is locally integrable on the line. -/
theorem _root_.Filter.Tendsto.inverseLaplace_sub_eq_fourier {Q F : ℂ → ℂ} {q f : ℝ → ℂ}
    {c t : ℝ}
    (hq : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hF : LocallyIntegrable fun y : ℝ ↦ F (c + y * I))
    (hQF : Integrable fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) :
    q t - f t = (2 * π : ℂ)⁻¹ * Real.exp (c * t) *
      𝓕 (fun y : ℝ ↦ Q (c + y * I) - F (c + y * I)) ((2 * π)⁻¹ • -t) := by
  rw [hF.sub_eq_integral_of_tendsto_inverseLaplace hQF hq hf, integral_bromwich_eq_fourier,
    ← mul_assoc, ofReal_exp, ofReal_mul, smul_eq_mul, mul_neg]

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
  rw [Real.intervalIntegrable_bromwich_iff, intervalIntegrable_iff_integrableOn_Icc_of_le hη0] at hi
  refine hi.mono_set (hR.trans ?_)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
  exact Icc_subset_Icc (by linarith [le_max_left R 0]) (by linarith [le_max_left R 0])

/-- The common estimate behind Haar's method: if `y ↦ Q(c + iy) - F(c + iy)` is integrable on
`ℝ` and its Fourier transform is `o(|u|^{-m})`, then `q(t) - f(t) = o(e^{ct} / t^m)`. -/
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
    exact (hqt.inverseLaplace_sub_eq_fourier hft hF hQF).symm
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

end TauCeti

namespace Filter.Eventually

open TauCeti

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
Bromwich integrals of `Q` and `F` on the line `Re z = c`, for all large `t`. If the complex
derivatives `(Q - F)^{(k)}` of order `k < m` are differentiable at every point of the line and
those of order `k ≤ m` are integrable on it, then `q(t) = f(t) + o(t^{-m} e^{ct})` as
`t → +∞`. Analyticity of `Q - F` on the line discharges the differentiability hypothesis `hQF`,
but the integrability hypothesis `hQF'` through order `m` is still required; when `Q` and `F` are
themselves analytic there, `(Q - F)^{(k)} = Q^{(k)} - F^{(k)}` (`iteratedDeriv_sub`). -/
theorem isLittleO_inverseLaplace_sub_exp_div_pow {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c : ℝ} {m : ℕ}
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t)))
    (hQF : ∀ k < m, ∀ y : ℝ,
      DifferentiableAt ℂ (iteratedDeriv k fun z ↦ Q z - F z) (c + y * I))
    (hQF' : ∀ k ≤ m, Integrable fun y : ℝ ↦ iteratedDeriv k (fun z ↦ Q z - F z) (c + y * I)) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m := by
  have hline : Differentiable ℝ fun y : ℝ ↦ (c : ℂ) + y * I := by fun_prop
  have hl {k : ℕ} (hk : k ≤ m) := iteratedDeriv_comp_const_add_ofReal_mul (k := k) (a := c)
    (b := I) fun j hj ↦ hQF j (by omega)
  refine hq.isLittleO_inverseLaplace_sub_exp_div_pow_of_differentiable_iteratedDeriv hf
    (fun k hk ↦ ?_) fun k hk ↦ ?_
  · rw [hl hk.le]
    exact fun y ↦ (((hQF k hk y).restrictScalars ℝ).comp y (hline y)).const_smul (I ^ k)
  · rw [hl hk]
    simpa only [smul_eq_mul] using (hQF' k hk).const_mul (I ^ k)

end Filter.Eventually

namespace TauCeti

variable {Q F : ℂ → ℂ} {q f : ℝ → ℂ} {c : ℝ}

/-- **Haar's method with `m` derivatives, for holomorphic functions** (DLMF 2.4.9). Let `Q` and `F`
be holomorphic at every point of the line `Re z = c`, and let the symmetric truncations of their
Bromwich integrals on this line tend to `q t` and to `f t` for all large `t`. If `Q⁽ʲ⁾ - F⁽ʲ⁾` is
integrable along the line for every `j ≤ m`, then `q(t) = f(t) + o(t^{-m} e^{ct})` as
`t → +∞`. -/
theorem isLittleO_exp_div_pow_of_tendsto_inverseLaplace_of_analyticAt {m : ℕ}
    (hQ : ∀ y : ℝ, AnalyticAt ℂ Q (c + y * I)) (hF : ∀ y : ℝ, AnalyticAt ℂ F (c + y * I))
    (hQF : ∀ j ≤ m, Integrable fun y : ℝ ↦
      iteratedDeriv j Q (c + y * I) - iteratedDeriv j F (c + y * I))
    (hq : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * Q (c + y * I) * I) atTop (𝓝 (q t)))
    (hf : ∀ᶠ t : ℝ in atTop, Tendsto (fun η : ℝ ↦ (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (c + y * I)) * F (c + y * I) * I) atTop (𝓝 (f t))) :
    (fun t ↦ q t - f t) =o[atTop] fun t ↦ Real.exp (c * t) / t ^ m := by
  refine hq.isLittleO_inverseLaplace_sub_exp_div_pow hf (fun j hj y ↦ ?_) fun j hj ↦ ?_
  · suffices AnalyticAt ℂ (iteratedDeriv j fun z ↦ Q z - F z) (c + y * I) from
      this.differentiableAt
    clear hj
    induction j with
    | zero => rw [iteratedDeriv_zero]; exact (hQ y).sub (hF y)
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  · refine (hQF j hj).congr (.of_forall fun y ↦ ?_)
    exact (iteratedDeriv_sub (hQ y).contDiffAt (hF y).contDiffAt).symm

end TauCeti
