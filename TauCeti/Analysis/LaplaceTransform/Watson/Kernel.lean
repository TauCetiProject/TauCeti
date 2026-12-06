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
import TauCeti.MeasureTheory.Integral.Exp.Damped

/-!
# Watson's lemma for general kernels

Let `f` be a kernel a.e. strongly measurable on `(0, ∞)` with `‖f(t)‖ ≤ A e^{-a t^κ}`
for `t > 0`, where `a, κ > 0`. Let `e^{-b t^κ} q(t)` be integrable on `(0, ∞)` for some real `b`
and, for every `N`, let
`q(t) - ∑_{s<N} c_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`, where `Re α_s > 0`. Then the
remainder after `N` terms of the following expansion is `O(x^{-Re α_N})` as `x → +∞`:

`∫₀^∞ f(xt) q(t) dt ∼ ∑ 𝓜f(α_s) c_s x^{-α_s}`.

Here `𝓜f = mellin f` (DLMF 2.3.10–2.3.12). This is an asymptotic expansion in DLMF's sense
when `Re α_s` is strictly increasing; otherwise only the family of remainder bounds is asserted.
Local integrability of `q` and `q(t) = O(e^{b t^κ})` at infinity imply the weighted-integrability
hypothesis at any larger rate. The kernel `f(t) = e^{-t}` gives Watson's lemma
`Asymptotics.hasAsymptoticExpansion_laplace`, with `𝓜f = Γ`.

The `N`th term is `c_N` times the Mellin moment
`∫₀^∞ f(xt) t^{α_N - 1} dt = x^{-α_N} 𝓜f(α_N)`. The remainder after `N` terms is the integral
of `f(xt)` against `R(t) = q(t) - ∑_{s<N} c_s t^{α_s - 1}`. For sufficiently large `x`, its norm
is at most `A ∫₀^∞ e^{-a x^κ t^κ} ‖R(t)‖ dt`, a Laplace integral in the variable `u = t^κ` at
the rate `a x^κ`, which Watson's remainder bound `TauCeti.isBigO_integral_exp_neg_mul_smul`
estimates.

## Main results

* `TauCeti.integrableOn_exp_neg_mul_rpow_mul_of_isBigO`: a function locally integrable on
  `(0, ∞)`, `O(t^{s-1})` at `0+` with `s > 0` and `O(e^{b t^κ})` at `+∞`, is integrable against
  `e^{-c t^κ}` for every `c > b`, when `κ > 0`.
* `TauCeti.isBigO_integral_exp_neg_mul_rpow_smul`: Watson's remainder bound for stretched
  exponentials: if `G(t) = O(t^{s-1})` as `t → 0+`, then
  `∫₀^∞ e^{-z t^κ} G(t) dt = O(z^{-s/κ})` as `z → +∞`, for `κ ≥ 0`.
* `TauCeti.integrableOn_kernel_mul`: integrability of `f(xt) G(t)` for a.e. strongly measurable
  `f` and `G` on `(0, ∞)`, once `a x^κ` is at least a rate `c` with `e^{-c t^κ} ‖G(t)‖` integrable.
* `TauCeti.isBigO_integral_kernel_mul`: if `G(t) = O(t^{s-1})` as `t → 0+` and
  `e^{-c t^κ} ‖G(t)‖` is integrable on `(0, ∞)` for some real `c`, then
  `∫₀^∞ f(xt) G(t) dt = O(x^{-s})` as `x → +∞`.
* `TauCeti.integrableOn_and_integral_kernel_mul_sum_cpow`: the dilated kernel integrated against
  a finite sum of powers `∑_{s<N} c_s t^{α_s - 1}` gives
  `∑_{s<N} x^{-α_s} 𝓜f(α_s) c_s`, assuming only Mellin convergence at each sampled exponent.
* `Asymptotics.hasAsymptoticExpansion_integral_kernel_mul`: Watson's lemma for general kernels.
* `Asymptotics.hasAsymptoticExpansion_integral_kernel_mul_of_isBigO`: the form with local
  integrability and a stretched-exponential growth bound on `q`.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean`
(`hasAsymptoticExpansion_integral_kernel_mul_rpow_seq`, `isBigO_integral_kernel_mul`,
`integrableOn_exp_neg_mul_rpow_mul_of_isBigO`, `isBigO_integral_exp_neg_mul_rpow_mul`), with real
exponents there and complex exponents here.

## References

* DLMF §2.3(ii), <https://dlmf.nist.gov/2.3.ii>.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset Asymptotics
open scoped Topology

namespace TauCeti

/-- The kernel bound `‖f(u)‖ ≤ A e^{-a u^κ}` after dilation by `x > 0`. -/
private lemma norm_kernel_mul_le {f G : ℝ → ℂ} {A a κ x t : ℝ}
    (hf : ∀ u, 0 < u → ‖f u‖ ≤ A * Real.exp (-a * u ^ κ)) (hx : 0 < x) (ht : 0 < t) :
    ‖f (x * t) * G t‖ ≤ A * (Real.exp (-(a * x ^ κ) * t ^ κ) * ‖G t‖) := by
  have h := hf _ (mul_pos hx ht)
  rw [Real.mul_rpow hx.le ht.le] at h
  rw [norm_mul]
  simpa only [neg_mul, mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (G t))

/-- A kernel `f` with `‖f(u)‖ ≤ A e^{-a u^κ}` for `u > 0`, dilated by `x > 0`, is integrable on
`(0, ∞)` against a function `G` with `e^{-c t^κ} ‖G(t)‖` integrable there, once `c ≤ a x^κ`,
provided both `f` and `G` are a.e. strongly measurable on `(0, ∞)`. -/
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

/-- **Mellin moments of a dilated kernel.** If the Mellin transform of `f` converges at `α s`
for each `s < N` and `x > 0`, then the dilated kernel `f(xt)` is integrable on `(0, ∞)` against
`∑_{s<N} c_s t^{α_s - 1}`, and the integral is `∑_{s<N} x^{-α_s} 𝓜f(α_s) c_s`.
Mellin convergence includes a.e. strong measurability of each weighted kernel. -/
theorem integrableOn_and_integral_kernel_mul_sum_cpow {f : ℝ → ℂ} {x : ℝ} {α c : ℕ → ℂ} {N : ℕ}
    (hM : ∀ s < N, MellinConvergent f (α s))
    (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => f (x * t) * ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), f (x * t) * ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1) =
        ∑ s ∈ range N, (x : ℂ) ^ (-α s) • (mellin f (α s) * c s) := by
  have hterm (s : ℕ) (hs : s ∈ range N) :
      IntegrableOn (fun t : ℝ => f (x * t) * (c s * (t : ℂ) ^ (α s - 1))) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), f (x * t) * (c s * (t : ℂ) ^ (α s - 1)) =
          (x : ℂ) ^ (-α s) • (mellin f (α s) * c s) := by
    have hM : MellinConvergent (fun t => f (x * t)) (α s) := (MellinConvergent.comp_mul_left hx).2
      (hM s (mem_range.1 hs))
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
`a, κ > 0`. Let `α : ℕ → ℂ` have `Re α_s > 0` for all `s`, and let `q : ℝ → ℂ` satisfy
integrability of `e^{-b t^κ} q(t)` on `(0, ∞)` for some real `b` and, for every `N`,
`q(t) - ∑_{s<N} c_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`. Then
`∫₀^∞ f(xt) q(t) dt ∼ ∑ 𝓜f(α_s) c_s x^{-α_s}` as `x → +∞`, with `𝓜f = mellin f`, in the sense of
`HasAsymptoticExpansion`: for every `N` the remainder after `N` terms is `O(x^{-Re α_N})`. This
is an asymptotic expansion in DLMF's sense when `Re α_s` is strictly increasing; otherwise it is
only this family of remainder bounds. -/
theorem hasAsymptoticExpansion_integral_kernel_mul {f q : ℝ → ℂ} {α c : ℕ → ℂ} {A a b κ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (ha : 0 < a) (hκ : 0 < κ)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ A * Real.exp (-a * t ^ κ))
    (hqi : IntegrableOn (fun t => Real.exp (-b * t ^ κ) • q t) (Ioi 0))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s))
      (fun s => mellin f (α s) * c s) fun x : ℝ => ∫ t in Ioi (0 : ℝ), f (x * t) * q t := by
  have hqm : AEStronglyMeasurable q (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_fun_smul_iff₀
      (by fun_prop : Measurable fun t : ℝ => Real.exp (-b * t ^ κ)).aestronglyMeasurable
      (.of_forall fun _ => Real.exp_ne_zero _)).1 hqi.aestronglyMeasurable
  have hq0 : IntegrableOn (fun t => Real.exp (-(max b 1) * t ^ κ) * ‖q t‖) (Ioi 0) :=
    (MeasureTheory.IntegrableOn.exp_neg_mul_rpow_mul_of_le
      (by simpa only [IntegrableOn, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        using hqi.norm)
      (le_max_left b 1))
  have hterm (s : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-(max b 1) * t ^ κ) •
      (c s * (t : ℂ) ^ (α s - 1))) (Ioi 0) := by
    have hM := mellinConvergent_of_norm_le_exp_neg_mul_rpow (f := fun t =>
      (Real.exp (-(max b 1) * t ^ κ) : ℂ)) (lt_of_lt_of_le one_pos (le_max_right b 1)) hκ
      (by fun_prop) (C₀ := 1) (by
        intro t _
        simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          one_mul, le_refl]) (hα s)
    simpa only [MellinConvergent, IntegrableOn, smul_eq_mul, Complex.real_smul,
      mul_comm, mul_left_comm, mul_assoc] using hM.const_mul (c s)
  have hint (N : ℕ) : IntegrableOn (fun t => Real.exp (-(max b 1) * t ^ κ) *
      ‖q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1)‖) (Ioi 0) := by
    have hP := integrable_finsetSum (range N) fun s _ => hterm s
    simp_rw [← Finset.smul_sum] at hP
    have hqI : IntegrableOn (fun t => Real.exp (-(max b 1) * t ^ κ) • q t) (Ioi 0) :=
      (integrable_norm_iff ((by fun_prop : Measurable fun t : ℝ =>
        Real.exp (-(max b 1) * t ^ κ)).aestronglyMeasurable.smul hqm)).1
        (by simpa only [IntegrableOn, Pi.smul_apply', norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le] using hq0)
    simpa only [IntegrableOn, Pi.sub_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le] using
      (hqI.sub hP).norm
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  have hscale : (fun x : ℝ => x ^ (-(α N).re)) =O[atTop] fun x => (x : ℂ) ^ (-α N) :=
    IsBigO.of_bound 1 <| by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        one_mul, Complex.neg_re]
  refine ((isBigO_integral_kernel_mul ha hκ hf (hint N) (hq N)).trans hscale).congr' ?_
    EventuallyEq.rfl
  filter_upwards [((tendsto_rpow_atTop hκ).const_mul_atTop ha).eventually
    (eventually_ge_atTop (max b 1)), eventually_gt_atTop 0] with x hcx hx
  obtain ⟨hiP, heP⟩ := integrableOn_and_integral_kernel_mul_sum_cpow (c := c) (N := N)
    (fun s _ => mellinConvergent_of_norm_le_exp_neg_mul_rpow ha hκ hfm hf (hα s)) hx
  rw [← heP, ← integral_sub (integrableOn_kernel_mul hx hcx hfm hf hqm hq0)
    hiP]
  simp only [mul_sub]

/-- **Watson's lemma for general kernels with a growth bound on the amplitude.**
For a.e. strongly measurable `f` satisfying `‖f(t)‖ ≤ A e^{-a t^κ}` on `(0, ∞)` with `a, κ > 0`,
local integrability of `q`, the tail bound `q(t) = O(e^{b t^κ})`, and the power remainder bounds
at `0+` give the same Mellin-coefficient expansion as
`hasAsymptoticExpansion_integral_kernel_mul`. -/
theorem hasAsymptoticExpansion_integral_kernel_mul_of_isBigO
    {f q : ℝ → ℂ} {α c : ℕ → ℂ} {A a b κ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (ha : 0 < a) (hκ : 0 < κ)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ A * Real.exp (-a * t ^ κ))
    (hqi : LocallyIntegrableOn q (Ioi 0)) (hqb : q =O[atTop] fun t => Real.exp (b * t ^ κ))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s))
      (fun s => mellin f (α s) * c s) fun x : ℝ => ∫ t in Ioi (0 : ℝ), f (x * t) * q t := by
  have hq0 : q =O[𝓝[>] 0] fun t => t ^ ((α 0).re - 1) := by
    simpa only [range_zero, sum_empty, sub_zero] using hq 0
  have hint := integrableOn_exp_neg_mul_rpow_mul_of_isBigO hκ (lt_add_one b) (hα 0)
    hqi.norm hq0.norm_left hqb.norm_left
  have hm := (by fun_prop : Measurable fun t : ℝ => Real.exp (-(b + 1) * t ^ κ)
    ).aestronglyMeasurable.smul hqi.aestronglyMeasurable
  exact hasAsymptoticExpansion_integral_kernel_mul hα ha hκ hfm hf
    ((integrable_norm_iff hm).1 (by
      simpa only [IntegrableOn, Pi.smul_apply', norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le] using hint)) hq

end Asymptotics
