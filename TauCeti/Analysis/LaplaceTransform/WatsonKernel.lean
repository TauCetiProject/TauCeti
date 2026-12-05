/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.LaplaceTransform.Remainder
import TauCeti.Analysis.MellinTransform.Growth
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Watson's lemma for general kernels

Let `f` be a kernel on `(0, ∞)` with `‖f(t)‖ ≤ A e^{-a t^κ}` for `t > 0`, where `a, κ > 0`, and
let `q` be locally integrable on `(0, ∞)`, with `q(t) = O(e^{b t^κ})` as `t → +∞` and, for every
`N`, `q(t) - ∑_{s<N} c_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`, where `Re α_s > 0`. Then

`∫₀^∞ f(xt) q(t) dt ∼ ∑ 𝓜f(α_s) c_s x^{-α_s}`   as `x → +∞`,

with `𝓜f = mellin f` (DLMF 2.3.10–2.3.12). The kernel `f(t) = e^{-t}` gives Watson's lemma
`Asymptotics.hasAsymptoticExpansion_laplace`, with `𝓜f = Γ`.

The `N`th term is the Mellin moment `∫₀^∞ f(xt) t^{α_N - 1} dt = x^{-α_N} 𝓜f(α_N)`, and the
remainder after `N` terms is the integral of `f(xt)` against
`R(t) = q(t) - ∑_{s<N} c_s t^{α_s - 1}`. It is at most `A ∫₀^∞ e^{-a x^κ t^κ} ‖R(t)‖ dt`, a
Laplace integral in the variable `u = t^κ` at the rate `a x^κ`, which Watson's remainder bound
`TauCeti.isBigO_integral_exp_neg_mul_smul` estimates.

## Main results

* `TauCeti.integrableOn_exp_neg_mul_rpow_mul_of_isBigO`: a function locally integrable on
  `(0, ∞)`, `O(t^{s-1})` at `0+` with `s > 0` and `O(e^{b t^κ})` at `+∞`, is integrable against
  `e^{-c t^κ}` for every `c > b`.
* `TauCeti.isBigO_integral_exp_neg_mul_rpow_smul`: Watson's remainder bound for stretched
  exponentials: if `G(t) = O(t^{s-1})` as `t → 0+`, then
  `∫₀^∞ e^{-z t^κ} G(t) dt = O(z^{-s/κ})` as `z → +∞`, for `κ ≥ 0`.
* `TauCeti.integrableOn_kernel_mul`: integrability of `f(xt) G(t)` on `(0, ∞)` once `a x^κ` is at
  least a rate `c` with `e^{-c t^κ} ‖G(t)‖` integrable.
* `TauCeti.isBigO_integral_kernel_mul`: if `G(t) = O(t^{s-1})` as `t → 0+`, then
  `∫₀^∞ f(xt) G(t) dt = O(x^{-s})` as `x → +∞`.
* `TauCeti.integral_kernel_mul_sum_cpow`: the dilated kernel integrated against a finite sum of
  powers `∑_{s<N} c_s t^{α_s - 1}` gives `∑_{s<N} x^{-α_s} 𝓜f(α_s) c_s`.
* `Asymptotics.hasAsymptoticExpansion_integral_kernel_mul`: Watson's lemma for general kernels.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean`
(`hasAsymptoticExpansion_integral_kernel_mul_rpow_seq`, `isBigO_integral_kernel_mul`,
`integrableOn_exp_neg_mul_rpow_mul_of_isBigO`, `isBigO_integral_exp_neg_mul_rpow_mul`), with real
exponents there and complex exponents here.

## References

* DLMF §2.3(iii), <https://dlmf.nist.gov/2.3.iii>.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset Asymptotics
open scoped Topology

namespace TauCeti

/-- A function `G` locally integrable on `(0, ∞)`, with `G(t) = O(t^{s-1})` as `t → 0+` for some
`s > 0` and `G(t) = O(e^{b t^κ})` as `t → +∞` with `κ > 0`, is integrable on `(0, ∞)` against
`e^{-c t^κ}` for every `c > b`. -/
theorem integrableOn_exp_neg_mul_rpow_mul_of_isBigO {G : ℝ → ℝ} {κ b c s : ℝ}
    (hκ : 0 < κ) (hbc : b < c) (hs : 0 < s) (hGi : LocallyIntegrableOn G (Ioi 0))
    (hG0 : G =O[𝓝[>] 0] fun t => t ^ (s - 1))
    (hGtop : G =O[atTop] fun t => Real.exp (b * t ^ κ)) :
    IntegrableOn (fun t => Real.exp (-c * t ^ κ) * G t) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * t ^ κ)) (Ioi 0) := fun t _ =>
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const t κ (Or.inr hκ.le)))).continuousWithinAt
  have hloc := hGi.continuousOn_mul hcont isOpen_Ioi.isLocallyClosed
  -- at `+∞` the product is `O(e^{-(c-b) t^κ}) = O(t^{-2})`
  have htop : (fun t : ℝ => Real.exp (-c * t ^ κ) * G t) =O[atTop] fun t : ℝ => t ^ (-2 : ℝ) := by
    have h := (isBigO_refl (fun t : ℝ => Real.exp (-c * t ^ κ)) atTop).mul hGtop
    have he : (fun t : ℝ => Real.exp (-c * t ^ κ) * Real.exp (b * t ^ κ)) =
        fun t => Real.exp (-(c - b) * t ^ κ) := by
      ext t
      rw [← Real.exp_add]
      ring_nf
    rw [he] at h
    exact h.trans (isLittleO_exp_neg_mul_rpow_rpow_atTop (sub_pos.2 hbc) hκ (-2)).isBigO
  -- at `0+` the factor `e^{-c t^κ}` tends to `1`
  have hzero : (fun t : ℝ => Real.exp (-c * t ^ κ) * G t) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (s - 1) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-c * t ^ κ)) (𝓝[>] 0) (𝓝 1) := by
      have hpow : Tendsto (fun t : ℝ => t ^ κ) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.zero_rpow hκ.ne'] using
          (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hpow.const_mul (-c))
    simpa only [one_mul] using (isBigO_const_of_tendsto he one_ne_zero).mul hG0
  simpa only [sub_self, Real.rpow_zero, one_mul] using
    mellin_convergent_of_isBigO_scalar (s := 1) (a := 2) (b := 1 - s) hloc htop
      (by norm_num) (by simpa using hzero) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Watson's remainder bound for stretched exponentials.** If `G(t) = O(t^{s-1})` as `t → 0+`
and `κ ≥ 0`, then `∫₀^∞ e^{-z t^κ} G(t) dt = O(z^{-s/κ})` as `z → +∞`. For `κ > 0` the
substitution `u = t^κ` reduces it to `TauCeti.isBigO_integral_exp_neg_mul_smul`; for `κ = 0`,
where `s / κ = 0`, the integral is `e^{-z} ∫₀^∞ G`, which is bounded. -/
theorem isBigO_integral_exp_neg_mul_rpow_smul {G : ℝ → E} {κ s : ℝ} (hκ : 0 ≤ κ)
    (hG : G =O[𝓝[>] 0] fun t => t ^ (s - 1)) :
    (fun z : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-z * t ^ κ) • G t) =O[atTop]
      fun z => z ^ (-(s / κ)) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simp only [Real.rpow_zero, mul_one, div_zero, neg_zero, integral_smul]
    refine IsBigO.of_bound ‖∫ t in Ioi (0 : ℝ), G t‖ ?_
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  have hp : 0 < κ⁻¹ := inv_pos.2 hκ
  -- the substitution `t = u^{1/κ}`, with its Jacobian
  have hsub (z : ℝ) : ∫ t in Ioi (0 : ℝ), Real.exp (-z * t ^ κ) • G t =
      ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) • ((κ⁻¹ * u ^ (κ⁻¹ - 1)) • G (u ^ κ⁻¹)) := by
    rw [← integral_comp_rpow_Ioi_of_pos hp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [← Real.rpow_mul (le_of_lt hu), inv_mul_cancel₀ hκ.ne', Real.rpow_one, smul_comm]
  -- the transformed function is `O(u^{s/κ - 1})` as `u → 0+`
  have hmaps : Tendsto (fun u : ℝ => u ^ κ⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu =>
      Real.rpow_pos_of_pos hu _⟩
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 κ⁻¹ (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hJ : (fun u : ℝ => (κ⁻¹ * u ^ (κ⁻¹ - 1)) • G (u ^ κ⁻¹)) =O[𝓝[>] 0]
      fun u => u ^ (s / κ - 1) := by
    refine IsBigO.of_const_mul_right (c := κ⁻¹) <|
      ((isBigO_refl (fun u : ℝ => κ⁻¹ * u ^ (κ⁻¹ - 1)) _).smul (hG.comp_tendsto hmaps)).congr'
        EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [Function.comp_apply, smul_eq_mul, ← Real.rpow_mul hu.le, mul_assoc, ← Real.rpow_add hu]
    ring_nf
  simpa only [hsub] using isBigO_integral_exp_neg_mul_smul hJ

/-- Integrability against a stretched exponential `e^{-c t^κ}` on `(0, ∞)` passes to every
larger rate `z ≥ c`. -/
theorem _root_.MeasureTheory.IntegrableOn.exp_neg_mul_rpow_mul_of_le {g : ℝ → ℝ} {κ c z : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) * g t) (Ioi 0)) (hcz : c ≤ z) :
    IntegrableOn (fun t => Real.exp (-z * t ^ κ) * g t) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t => Real.exp (-(z - c) * t ^ κ) *
      (Real.exp (-c * t ^ κ) * g t)) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable fun t : ℝ => Real.exp (-(z - c) * t ^ κ)).aestronglyMeasurable.mul
      hint.aestronglyMeasurable
  refine hint.norm.mono' (hm.congr (Eventually.of_forall fun t => ?_)) ?_
  · simp only [← mul_assoc, ← Real.exp_add]
    ring_nf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

/-- The kernel bound `‖f(u)‖ ≤ A e^{-a u^κ}` after dilation by `x > 0`. -/
private lemma norm_kernel_mul_le {f G : ℝ → ℂ} {A a κ x t : ℝ}
    (hf : ∀ u, 0 < u → ‖f u‖ ≤ A * Real.exp (-a * u ^ κ)) (hx : 0 < x) (ht : 0 < t) :
    ‖f (x * t) * G t‖ ≤ A * (Real.exp (-(a * x ^ κ) * t ^ κ) * ‖G t‖) := by
  have h := hf _ (mul_pos hx ht)
  rw [Real.mul_rpow hx.le ht.le, show -a * (x ^ κ * t ^ κ) = -(a * x ^ κ) * t ^ κ by ring] at h
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- A kernel `f` with `‖f(u)‖ ≤ A e^{-a u^κ}` for `u > 0`, dilated by `x > 0`, is integrable on
`(0, ∞)` against a function `G` with `e^{-c t^κ} ‖G(t)‖` integrable there, once `c ≤ a x^κ`. -/
theorem integrableOn_kernel_mul {f G : ℝ → ℂ} {A a κ c x : ℝ} (hx : 0 < x)
    (hcx : c ≤ a * x ^ κ) (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ A * Real.exp (-a * t ^ κ))
    (hGm : AEStronglyMeasurable G (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) * ‖G t‖) (Ioi 0)) :
    IntegrableOn (fun t => f (x * t) * G t) (Ioi 0) := by
  have hdil : AEStronglyMeasurable (fun t => f (x * t)) (volume.restrict (Ioi 0)) :=
    hfm.comp_quasiMeasurePreserving <|
      (Measure.quasiMeasurePreserving_smul volume hx.ne').restrict fun t (ht : 0 < t) =>
        mul_pos hx ht
  refine ((hint.exp_neg_mul_rpow_mul_of_le hcx).const_mul A).mono' (hdil.mul hGm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact norm_kernel_mul_le hf hx ht

/-- **The remainder bound for general kernels.** Let `‖f(u)‖ ≤ A e^{-a u^κ}` for `u > 0`, with
`a, κ > 0`, and let `e^{-c t^κ} ‖G(t)‖` be integrable on `(0, ∞)` for some `c`. If
`G(t) = O(t^{s-1})` as `t → 0+`, then `∫₀^∞ f(xt) G(t) dt = O(x^{-s})` as `x → +∞`. -/
theorem isBigO_integral_kernel_mul {f G : ℝ → ℂ} {A a κ c s : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ A * Real.exp (-a * t ^ κ))
    (hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) * ‖G t‖) (Ioi 0))
    (hG0 : G =O[𝓝[>] 0] fun t => t ^ (s - 1)) :
    (fun x : ℝ => ∫ t in Ioi (0 : ℝ), f (x * t) * G t) =O[atTop] fun x => x ^ (-s) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf 1 one_pos))
    (Real.exp_pos _)
  have hrate : Tendsto (fun x : ℝ => a * x ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).const_mul_atTop ha
  -- the stretched Laplace integral of `‖G‖` at the rate `a x^κ` is `O(x^{-s})`
  have hpow : (fun x : ℝ => (a * x ^ κ) ^ (-(s / κ))) =O[atTop] fun x => x ^ (-s) :=
    IsBigO.of_bound (a ^ (-(s / κ))) <| by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        Real.mul_rpow ha.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        mul_neg, mul_div_cancel₀ s hκ.ne']
  have hL := ((isBigO_integral_exp_neg_mul_rpow_smul hκ.le hG0.norm_left).comp_tendsto
    hrate).trans hpow
  refine IsBigO.trans (IsBigO.of_bound A ?_) hL
  filter_upwards [hrate.eventually (eventually_ge_atTop c), eventually_gt_atTop 0] with x hcx hx
  have hi := hint.exp_neg_mul_rpow_mul_of_le hcx
  simp only [Function.comp_apply, smul_eq_mul]
  calc ‖∫ t in Ioi (0 : ℝ), f (x * t) * G t‖
      ≤ ∫ t in Ioi (0 : ℝ), A * (Real.exp (-(a * x ^ κ) * t ^ κ) * ‖G t‖) :=
        norm_integral_le_of_norm_le (hi.const_mul A) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact norm_kernel_mul_le hf hx ht
    _ = A * ∫ t in Ioi (0 : ℝ), Real.exp (-(a * x ^ κ) * t ^ κ) * ‖G t‖ :=
        integral_const_mul _ _
    _ ≤ A * ‖∫ t in Ioi (0 : ℝ), Real.exp (-(a * x ^ κ) * t ^ κ) * ‖G t‖‖ :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hA

/-- **Mellin moments of a dilated kernel.** Let `‖f(u)‖ ≤ A e^{-a u^κ}` for `u > 0`, with
`a, κ > 0`, let `Re α_s > 0` for `s < N`, and let `x > 0`. Then the dilated kernel `f(xt)` is
integrable on `(0, ∞)` against `∑_{s<N} c_s t^{α_s - 1}`, and the integral is
`∑_{s<N} x^{-α_s} 𝓜f(α_s) c_s`. -/
theorem integral_kernel_mul_sum_cpow {f : ℝ → ℂ} {A a κ x : ℝ} {α c : ℕ → ℂ} {N : ℕ}
    (ha : 0 < a) (hκ : 0 < κ) (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ A * Real.exp (-a * t ^ κ)) (hα : ∀ s < N, 0 < (α s).re)
    (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => f (x * t) * ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), f (x * t) * ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1) =
        ∑ s ∈ range N, (x : ℂ) ^ (-α s) • (mellin f (α s) * c s) := by
  have hterm (s : ℕ) (hs : s ∈ range N) :
      IntegrableOn (fun t : ℝ => f (x * t) * (c s * (t : ℂ) ^ (α s - 1))) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), f (x * t) * (c s * (t : ℂ) ^ (α s - 1)) =
          (x : ℂ) ^ (-α s) • (mellin f (α s) * c s) := by
    have hM : MellinConvergent (fun t => f (x * t)) (α s) := (MellinConvergent.comp_mul_left hx).2
      (mellinConvergent_of_norm_le_exp_neg_mul_rpow ha hκ hfm hf (hα s (mem_range.1 hs)))
    have heq : (fun t : ℝ => f (x * t) * (c s * (t : ℂ) ^ (α s - 1))) =
        fun t : ℝ => c s * ((t : ℂ) ^ (α s - 1) • f (x * t)) := by
      ext t
      rw [smul_eq_mul]
      ring
    rw [heq]
    refine ⟨hM.const_mul (c s), ?_⟩
    rw [integral_const_mul, ← mellin, mellin_comp_mul_left _ _ hx, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [mul_sum]
  refine ⟨integrable_finsetSum _ fun s hs => (hterm s hs).1, ?_⟩
  rw [integral_finsetSum _ fun s hs => (hterm s hs).1]
  exact sum_congr rfl fun s hs => (hterm s hs).2

end TauCeti

namespace Asymptotics

open TauCeti

/-- **Watson's lemma for general kernels** (DLMF 2.3.10–2.3.12). Let `f` be a kernel on `(0, ∞)`,
almost everywhere strongly measurable there, with `‖f(t)‖ ≤ A e^{-a t^κ}` for `t > 0`, where
`a, κ > 0`. Let `α : ℕ → ℂ` have `Re α_s > 0` for all `s`, and let `q : ℝ → ℂ` be locally
integrable on `(0, ∞)`, with `q(t) = O(e^{b t^κ})` as `t → +∞` and, for every `N`,
`q(t) - ∑_{s<N} c_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`. Then
`∫₀^∞ f(xt) q(t) dt ∼ ∑ 𝓜f(α_s) c_s x^{-α_s}` as `x → +∞`, with `𝓜f = mellin f`, in the sense of
`HasAsymptoticExpansion`: for every `N` the remainder after `N` terms is `O(x^{-Re α_N})`. This
is an asymptotic expansion in DLMF's sense when `Re α_s` is strictly increasing; otherwise it is
only this family of remainder bounds. -/
theorem hasAsymptoticExpansion_integral_kernel_mul {f q : ℝ → ℂ} {α c : ℕ → ℂ} {A a b κ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (ha : 0 < a) (hκ : 0 < κ)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ A * Real.exp (-a * t ^ κ))
    (hqi : LocallyIntegrableOn q (Ioi 0)) (hqb : q =O[atTop] fun t => Real.exp (b * t ^ κ))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s))
      (fun s => mellin f (α s) * c s) fun x : ℝ => ∫ t in Ioi (0 : ℝ), f (x * t) * q t := by
  -- every remainder `q - ∑_{s<N}` is integrable against `e^{-c₀ t^κ}`, `c₀ = max b 1 + 1`
  have hgrow : (fun t : ℝ => Real.exp (b * t ^ κ)) =O[atTop]
      fun t => Real.exp (max b 1 * t ^ κ) := IsBigO.of_bound 1 <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht _))
  have hterm (s : ℕ) : (fun t : ℝ => c s * (t : ℂ) ^ (α s - 1)) =O[atTop]
      fun t => Real.exp (max b 1 * t ^ κ) := by
    refine IsBigO.const_mul_left (IsBigO.of_bound 1 ?_) _
    filter_upwards [eventually_rpow_le_exp_rpow ((α s).re - 1) hκ, eventually_gt_atTop 0]
      with t ht ht0
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.sub_re, Complex.one_re]
    exact ht.trans (Real.exp_le_exp.2
      (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) (le_max_right _ _)))
  have hint (N : ℕ) : IntegrableOn (fun t => Real.exp (-(max b 1 + 1) * t ^ κ) *
      ‖q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1)‖) (Ioi 0) := by
    have hsum : LocallyIntegrableOn
        (fun t : ℝ => ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1)) (Ioi 0) := by
      simpa only [smul_eq_mul, mul_comm] using
        locallyIntegrableOn_sum_cpow_smul (fun s => α s - 1) c N
    exact integrableOn_exp_neg_mul_rpow_mul_of_isBigO hκ (lt_add_one _) (hα N)
      (hqi.sub hsum).norm (hq N).norm_left
      ((hqb.trans hgrow).sub (IsBigO.fun_sum fun s _ => hterm s)).norm_left
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  have hscale : (fun x : ℝ => x ^ (-(α N).re)) =O[atTop] fun x => (x : ℂ) ^ (-α N) :=
    IsBigO.of_bound 1 <| by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        one_mul, Complex.neg_re]
  refine ((isBigO_integral_kernel_mul ha hκ hf (hint N) (hq N)).trans hscale).congr' ?_
    EventuallyEq.rfl
  filter_upwards [((tendsto_rpow_atTop hκ).const_mul_atTop ha).eventually
    (eventually_ge_atTop (max b 1 + 1)), eventually_gt_atTop 0] with x hcx hx
  have hq0 : IntegrableOn (fun t => Real.exp (-(max b 1 + 1) * t ^ κ) * ‖q t‖) (Ioi 0) := by
    simpa only [range_zero, sum_empty, sub_zero] using hint 0
  obtain ⟨hiP, heP⟩ := integral_kernel_mul_sum_cpow (c := c) (N := N) ha hκ hfm hf
    (fun s _ => hα s) hx
  rw [← heP, ← integral_sub (integrableOn_kernel_mul hx hcx hfm hf hqi.aestronglyMeasurable hq0)
    hiP]
  simp only [mul_sub]

end Asymptotics
