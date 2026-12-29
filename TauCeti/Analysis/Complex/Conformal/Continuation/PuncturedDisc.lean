/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Cusp-coordinate continuation along arbitrary loops

For a holomorphic function `G` on the upper half-plane, a loop in the punctured unit disc whose
continuous logarithm has displacement `2πin` carries the germ of
`G (Complex.logBranch (ℓ 0) q / (2πi))` to its translate by `n` in the argument of `G`.
At any base point the initial and terminal germs can also be written with the principal
logarithm, for any lift with the given displacement. On the negative real axis the hypothesis on
the initial germ forces `G` to be `1`-periodic on the upper half-plane: the germ agrees with the
compositions through the two sides of the cut, and the identity theorem spreads
`G w = G (w - 1)` from a neighbourhood of one point.
The target normed space need not be complete.

`Complex.exists_continuous_exp_eq_of_loop` supplies the logarithm lift for any continuous
nonvanishing loop at any complex base point. Positive winding is counterclockwise and gives
positive translation.

For example, at width two put `G(u) = (2u)^j h(2u)`. The coordinate
`q = exp(πiτ)` then gives `τ ↦ τ + 2n`; for a 2-periodic `h` the terminal germ is
`(τ + 2n)^j h(τ)`. The coordinate `x = λ/16 = q + O(q²)`, with `λ` the modular lambda
function, has the same local winding number.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  arXiv:2109.09040v4 (2024), equation (1.0.2), p. 2, for `λ/16`, and Remark 7.2.3,
  pp. 51–52, for the positive-weight monodromy application.
* F. Diamond and J. Shurman, *A First Course in Modular Forms* (2005), §§1.1–1.2, pp. 3 and 16,
  for the coordinate `exp(2πiτ/h)` and its local logarithms.

The continuation framework and its original textbook references are in
`TauCeti.Analysis.Complex.Conformal.Continuation.Basic`; this file consumes its path uniqueness.
-/

public section

namespace TauCeti

open Filter Metric Set Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Continuation of a function of the cusp variable along a continuous lift.** Let `G` be
holomorphic on the upper half-plane and `L` continuous on `s` with negative real part there. Along
`t ↦ exp (L t)`, the functions `q ↦ G (Complex.logBranch (L t) q / (2πi))` form an analytic
continuation over `s`. -/
theorem isAnalyticContinuationAlong_comp_logBranch {X : Type*} [TopologicalSpace X]
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {L : X → ℂ} {s : Set X}
    (hL : ContinuousOn L s) (hre : ∀ t ∈ s, (L t).re < 0) :
    IsAnalyticContinuationAlong
      (fun t q ↦ G (Complex.logBranch (L t) q / (2 * Real.pi * Complex.I)))
      (fun t ↦ Complex.exp (L t)) s := by
  have hdiv := (isAnalyticContinuationAlong_logBranch hL).analyticAt_comp
    (Φ := fun w ↦ w / (2 * Real.pi * Complex.I))
    fun t _ ↦ analyticAt_id.div analyticAt_const Complex.two_pi_I_ne_zero
  refine hdiv.analyticAt_comp fun t ht ↦ hG _ ?_
  have hpos : 0 < (Complex.logBranch (L t) (Complex.exp (L t)) /
      (2 * Real.pi * Complex.I)).im := by
    rw [Complex.logBranch_exp_self]
    exact Complex.im_div_two_pi_I_pos (hre t ht)
  exact hpos

/-- **Existence along an arbitrary cusp loop.** A continuous exponential lift whose endpoint
changes by `2πin` gives the based initial function and its translated terminal function. -/
theorem exists_isAnalyticContinuationAlong_comp_logBranch_of_loop {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im})
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) {n : ℤ} {ℓ : I → ℂ} (hℓ : Continuous ℓ)
    (hexp : ∀ t, Complex.exp (ℓ t) = γ t)
    (hℓ1 : ℓ 1 = ℓ 0 + n * (2 * Real.pi * Complex.I)) :
    ∃ f : I → ℂ → E, IsAnalyticContinuationAlong f γ univ ∧
      f 0 = (fun q ↦ G (Complex.logBranch (ℓ 0) q / (2 * Real.pi * Complex.I))) ∧
      f 1 = (fun q ↦ G (Complex.logBranch (ℓ 0) q / (2 * Real.pi * Complex.I) + n)) := by
  have hre : ∀ t, (ℓ t).re < 0 := fun t ↦
    Real.exp_lt_one_iff.mp (by simpa only [← hexp t, Complex.norm_exp] using hγ1 t)
  have hf := (isAnalyticContinuationAlong_comp_logBranch (s := univ) hG
    hℓ.continuousOn fun t _ ↦ hre t).congr_path
    (γ' := γ) fun t _ ↦ (hexp t).symm
  refine ⟨_, hf, rfl, ?_⟩
  funext q
  rw [hℓ1, Complex.logBranch_add_int_mul_two_pi_mul_I,
    add_div, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]

/-- **Uniqueness along an arbitrary cusp loop.** A continuation with the initial germ determined
by the chosen logarithm lift ends at the integer translate determined by its displacement. -/
theorem IsAnalyticContinuationAlong.eventuallyEq_comp_logBranch_add_intCast_of_loop
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im})
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) {n : ℤ} {ℓ : I → ℂ} (hℓ : Continuous ℓ)
    (hexp : ∀ t, Complex.exp (ℓ t) = γ t)
    (hℓ1 : ℓ 1 = ℓ 0 + n * (2 * Real.pi * Complex.I)) {g : I → ℂ → E}
    (hg : IsAnalyticContinuationAlong g γ univ)
    (hg0 : g 0 =ᶠ[𝓝 (γ 0)] fun q ↦ G (Complex.logBranch (ℓ 0) q / (2 * Real.pi * Complex.I))) :
    g 1 =ᶠ[𝓝 (γ 0)] fun q ↦ G (Complex.logBranch (ℓ 0) q / (2 * Real.pi * Complex.I) + n) := by
  obtain ⟨f, hf, hf0, hf1⟩ :=
    exists_isAnalyticContinuationAlong_comp_logBranch_of_loop hG hγ1 hℓ hexp hℓ1
  have hγ : γ 1 = γ 0 := by
    rw [← hexp 1, hℓ1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp 0]
  have h := hg.eventuallyEq hf isPreconnected_univ (mem_univ 0) (mem_univ 1)
    (by rw [hf0]; exact hg0)
  simpa only [hγ, hf1] using h

/-- Near a point `x` of the negative real axis, the logarithm branch centred at `log x` is the
principal logarithm on the closed upper half-plane. -/
private theorem logBranch_log_eq_log_of_im_nonneg {x q : ℂ} (hx : x.re < 0) (hx' : x.im = 0)
    (hq : q.re < 0) (hq' : 0 ≤ q.im) : Complex.logBranch (Complex.log x) q = Complex.log q := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hxarg : Complex.arg x = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hx, hx'⟩
  have harg : 0 < Complex.arg q := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hq') fun h ↦
    (Complex.arg_eq_zero_iff.mp h.symm).1.not_gt hq
  have h := Complex.logBranch_exp (a := Complex.log x) (w := Complex.log q)
    (by simp only [Complex.sub_im, Complex.log_im, hxarg]; linarith)
    (by simp only [Complex.sub_im, Complex.log_im, hxarg]; linarith [Complex.arg_le_pi q])
  rwa [Complex.exp_log hq0] at h

/-- Near a point `x` of the negative real axis, the logarithm branch centred at `log x` exceeds
the principal logarithm by `2πi` on the open lower half-plane. -/
private theorem logBranch_log_eq_log_add_of_im_neg {x q : ℂ} (hx : x.re < 0) (hx' : x.im = 0)
    (hq : q.im < 0) :
    Complex.logBranch (Complex.log x) q = Complex.log q + 2 * Real.pi * Complex.I := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hxarg : Complex.arg x = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hx, hx'⟩
  have harg : Complex.arg q < 0 := Complex.arg_neg_iff.mpr hq
  have him : (Complex.log q + 2 * Real.pi * Complex.I - Complex.log x).im =
      Complex.arg q + Real.pi := by
    have h2 : (2 * Real.pi * Complex.I).im = 2 * Real.pi := by simp
    rw [Complex.sub_im, Complex.add_im, h2, Complex.log_im, Complex.log_im, hxarg]
    ring
  have h := Complex.logBranch_exp (a := Complex.log x)
    (w := Complex.log q + 2 * Real.pi * Complex.I)
    (by rw [him]; linarith [Complex.neg_pi_lt_arg q]) (by rw [him]; linarith)
  rwa [Complex.exp_add, Complex.exp_log hq0, Complex.exp_two_pi_mul_I, mul_one] at h

/-- At a point `x` of the negative real axis in the unit disc, the composition of `G` with the
branch centred at `log x`, shifted by a real constant, is analytic. -/
private theorem analyticAt_comp_logBranch_log_div_sub {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {x : ℂ} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) (b : ℝ) :
    AnalyticAt ℂ (fun q ↦
      G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - b)) x := by
  have hφ : AnalyticAt ℂ (Complex.logBranch (Complex.log x)) x :=
    Complex.analyticAt_logBranch (by
      rw [Complex.exp_log hx0, div_self hx0]
      exact Complex.one_mem_slitPlane)
  have hφx : Complex.logBranch (Complex.log x) x = Complex.log x := by
    simpa only [Complex.exp_log hx0] using Complex.logBranch_exp_self (Complex.log x)
  have hpos : 0 < (Complex.log x / (2 * Real.pi * Complex.I)).im :=
    Complex.im_div_two_pi_I_pos (by
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.mpr hx0) hx1)
  refine (hG _ ?_).comp ((hφ.div analyticAt_const Complex.two_pi_I_ne_zero).sub analyticAt_const)
  simpa only [Set.mem_ofPred_eq, hφx, Complex.sub_im, Complex.ofReal_im, sub_zero] using hpos

/-- **The germ at a cut base point.** If an analytic germ at a point `x` of the negative real axis
in the unit disc agrees with `q ↦ G (log q / (2πi))`, then it is the germ of the composition with
the branch centred at `log x`, and also of that composition shifted by `-1`: the principal
logarithm is the branch above the cut and the branch minus `2πi` below it, and both half-planes
accumulate at `x`. -/
private theorem eventuallyEq_comp_logBranch_of_not_mem_slitPlane {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {x : ℂ} (hx : x.re < 0) (hx' : x.im = 0)
    (hx1 : ‖x‖ < 1) {h : ℂ → E} (hh : AnalyticAt ℂ h x)
    (hhx : h =ᶠ[𝓝 x] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I))) :
    (h =ᶠ[𝓝 x] fun q ↦
        G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - (0 : ℝ))) ∧
      h =ᶠ[𝓝 x] fun q ↦
        G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - (1 : ℝ)) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hre : ∀ᶠ q in 𝓝 x, q.re < 0 :=
    (Complex.continuous_re.tendsto x).eventually (eventually_lt_nhds hx)
  -- Upper side of the cut: the principal logarithm is the branch centred at `log x`.
  have hup : ∀ᶠ q in 𝓝[{q : ℂ | 0 < q.im}] x, h q =
      G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - (0 : ℝ)) := by
    filter_upwards [nhdsWithin_le_nhds hhx, nhdsWithin_le_nhds hre, self_mem_nhdsWithin]
      with q hq hqre hqim
    rw [hq, logBranch_log_eq_log_of_im_nonneg hx hx' hqre (le_of_lt hqim), Complex.ofReal_zero,
      sub_zero]
  -- Lower side of the cut: the principal logarithm is that branch minus `2πi`.
  have hdown : ∀ᶠ q in 𝓝[{q : ℂ | q.im < 0}] x, h q =
      G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - (1 : ℝ)) := by
    filter_upwards [nhdsWithin_le_nhds hhx, self_mem_nhdsWithin] with q hq hqim
    rw [hq, logBranch_log_eq_log_add_of_im_neg hx hx' hqim, add_div,
      div_self Complex.two_pi_I_ne_zero, Complex.ofReal_one, add_sub_cancel_right]
  have hne_up : (𝓝[{q : ℂ | 0 < q.im}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [Complex.closure_setOfPred_lt_im]
    exact hx'.ge)
  have hne_down : (𝓝[{q : ℂ | q.im < 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [Complex.closure_setOfPred_im_lt]
    exact hx'.le)
  have hsub_up : {q : ℂ | 0 < q.im} ⊆ {x}ᶜ := fun q hq ↦
    ne_of_apply_ne Complex.im (by rw [hx']; exact hq.ne')
  have hsub_down : {q : ℂ | q.im < 0} ⊆ {x}ᶜ := fun q hq ↦
    ne_of_apply_ne Complex.im (by rw [hx']; exact hq.ne)
  exact ⟨(hh.frequently_eq_iff_eventually_eq
      (analyticAt_comp_logBranch_log_div_sub hG hx0 hx1 0)).mp
      (hup.frequently.filter_mono (nhdsWithin_mono _ hsub_up)),
    (hh.frequently_eq_iff_eventually_eq (analyticAt_comp_logBranch_log_div_sub hG hx0 hx1 1)).mp
      (hdown.frequently.filter_mono (nhdsWithin_mono _ hsub_down))⟩

/-- **Agreement of the two branch compositions forces periodicity.** If the compositions of `G`
with the branch centred at `log x` and with that branch shifted by `-1` have the same germ at
`x`, then `G` is `1`-periodic on the upper half-plane: pulling back along `w ↦ exp (2πi w)`
gives `G w = G (w - 1)` near `log x / (2πi)`, and the identity theorem spreads this over the
upper half-plane. -/
private theorem add_one_of_eventuallyEq_comp_logBranch {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {x : ℂ} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    (heq : (fun q ↦
        G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - (0 : ℝ))) =ᶠ[𝓝 x]
      fun q ↦ G (Complex.logBranch (Complex.log x) q / (2 * Real.pi * Complex.I) - (1 : ℝ)))
    {w : ℂ} (hw : 0 < w.im) : G (w + 1) = G w := by
  set c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := Complex.two_pi_I_ne_zero
  have hpos : 0 < (Complex.log x / c).im := Complex.im_div_two_pi_I_pos (by
    rw [Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr hx0) hx1)
  have hψ : Tendsto (fun w : ℂ ↦ Complex.exp (c * w)) (𝓝 (Complex.log x / c)) (𝓝 x) := by
    have h := (show Continuous fun w : ℂ ↦ Complex.exp (c * w) by fun_prop).tendsto
      (Complex.log x / c)
    simpa only [mul_div_cancel₀ _ hc, Complex.exp_log hx0] using h
  -- Near `log x / c`, the branch centred at `log x` inverts `w ↦ exp (c * w)`.
  have hstrip : ∀ᶠ w in 𝓝 (Complex.log x / c),
      (c * w - Complex.log x).im ∈ Set.Ioo (-Real.pi) Real.pi := by
    have h := (show Continuous fun w : ℂ ↦ (c * w - Complex.log x).im by fun_prop).tendsto
      (Complex.log x / c)
    simp only [mul_div_cancel₀ _ hc, sub_self, Complex.zero_im] at h
    exact h.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  have hloc : G =ᶠ[𝓝 (Complex.log x / c)] fun w ↦ G (w - 1) := by
    filter_upwards [hψ.eventually heq, hstrip] with w hw hw'
    rwa [Complex.logBranch_exp hw'.1 hw'.2.le, mul_div_cancel_left₀ _ hc, Complex.ofReal_zero,
      sub_zero, Complex.ofReal_one] at hw
  have hshift : AnalyticOnNhd ℂ (fun w ↦ G (w - 1)) {z | 0 < z.im} := fun w hw ↦
    AnalyticAt.comp (g := G) (f := fun z : ℂ ↦ z - 1)
      (hG (w - 1) (by simpa only [Set.mem_ofPred_eq, Complex.sub_im, Complex.one_im, sub_zero]
        using hw)) (analyticAt_id.sub analyticAt_const)
  have hEq := hG.eqOn_of_preconnected_of_eventuallyEq hshift
    (convex_halfSpace_im_gt 0).isPreconnected hpos hloc
  have h := hEq (show 0 < (w + 1).im by
    simpa only [Complex.add_im, Complex.one_im, add_zero] using hw)
  simpa only [add_sub_cancel_right] using h

/-- The loop statement with the initial germ given by the branch centred at the principal
logarithm of the base point. -/
private theorem IsAnalyticContinuationAlong.eventuallyEq_comp_logBranch_log_add_intCast_of_loop
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im})
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) {n : ℤ} {ℓ : I → ℂ}
    (hℓ : Continuous ℓ) (hexp : ∀ t, Complex.exp (ℓ t) = γ t)
    (hℓ1 : ℓ 1 = ℓ 0 + n * (2 * Real.pi * Complex.I))
    {g : I → ℂ → E} (hg : IsAnalyticContinuationAlong g γ univ) (hγ0 : γ 0 ≠ 0)
    (hg0 : g 0 =ᶠ[𝓝 (γ 0)] fun q ↦
      G (Complex.logBranch (Complex.log (γ 0)) q / (2 * Real.pi * Complex.I))) :
    g 1 =ᶠ[𝓝 (γ 0)] fun q ↦
      G (Complex.logBranch (Complex.log (γ 0)) q / (2 * Real.pi * Complex.I) + n) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((hexp 0).trans (Complex.exp_log hγ0).symm)
  let ℓ' : I → ℂ := fun t ↦ ℓ t - k * (2 * Real.pi * Complex.I)
  have hexp' (t : I) : Complex.exp (ℓ' t) = γ t := by
    simp only [ℓ', Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hexp]
  have hℓ1' : ℓ' 1 = ℓ' 0 + n * (2 * Real.pi * Complex.I) := by
    simp only [ℓ', hℓ1]
    ring
  have hℓ'0 : ℓ' 0 = Complex.log (γ 0) := by simp only [ℓ', hk, add_sub_cancel_right]
  have key := hg.eventuallyEq_comp_logBranch_add_intCast_of_loop hG hγ1
    (show Continuous ℓ' from hℓ.sub continuous_const) hexp' hℓ1'
  rw [hℓ'0] at key
  exact key hg0

/-- **Uniqueness with the principal logarithm.** At any base point, the initial and terminal
germs of the cusp loop statement can be written using the principal logarithm; the lift `ℓ`
enters only through its displacement `2πin`. At a base point on the negative real axis the
hypothesis on the initial germ forces `G` to be `1`-periodic on the upper half-plane, which
makes the principal logarithm's jump across the cut invisible. -/
theorem IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_intCast_of_loop
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im})
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) {n : ℤ} {ℓ : I → ℂ}
    (hℓ : Continuous ℓ) (hexp : ∀ t, Complex.exp (ℓ t) = γ t)
    (hℓ1 : ℓ 1 = ℓ 0 + n * (2 * Real.pi * Complex.I))
    {g : I → ℂ → E} (hg : IsAnalyticContinuationAlong g γ univ)
    (hg0 : g 0 =ᶠ[𝓝 (γ 0)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I))) :
    g 1 =ᶠ[𝓝 (γ 0)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
  have hγ0 : γ 0 ≠ 0 := by
    rw [← hexp 0]
    exact Complex.exp_ne_zero _
  have key := hg.eventuallyEq_comp_logBranch_log_add_intCast_of_loop hG hγ1 hℓ hexp hℓ1 hγ0
  by_cases h0 : γ 0 ∈ Complex.slitPlane
  · have hprincipal := Complex.logBranch_log_eventuallyEq h0
    filter_upwards [key (hg0.trans (hprincipal.fun_comp fun v ↦
      G (v / (2 * Real.pi * Complex.I))).symm), hprincipal] with q hq hq'
    rw [hq, hq']
  obtain ⟨hre, him⟩ : (γ 0).re < 0 ∧ (γ 0).im = 0 := by
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h0
    refine ⟨lt_of_le_of_ne h0.1 fun h ↦ hγ0 ?_, h0.2⟩
    exact Complex.ext (by simpa using h) (by simpa using h0.2)
  obtain ⟨h₀, h₁⟩ := eventuallyEq_comp_logBranch_of_not_mem_slitPlane hG hre him (hγ1 0)
    (hg.analyticAt 0 (mem_univ 0)) hg0
  have hg0' : g 0 =ᶠ[𝓝 (γ 0)] fun q ↦
      G (Complex.logBranch (Complex.log (γ 0)) q / (2 * Real.pi * Complex.I)) := by
    simpa only [Complex.ofReal_zero, sub_zero] using h₀
  have hre' : ∀ᶠ q in 𝓝 (γ 0), q.re < 0 :=
    (Complex.continuous_re.tendsto _).eventually (eventually_lt_nhds hre)
  have hnorm : ∀ᶠ q in 𝓝 (γ 0), ‖q‖ < 1 :=
    (continuous_norm.tendsto _).eventually (eventually_lt_nhds (hγ1 0))
  filter_upwards [key hg0', hre', hnorm] with q hq hqre hq1
  rw [hq]
  rcases le_or_gt 0 q.im with hqim | hqim
  · rw [logBranch_log_eq_log_of_im_nonneg hre him hqre hqim]
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hqre
  have hw : 0 < (Complex.log q / (2 * Real.pi * Complex.I) + n).im := by
    rw [Complex.add_im, Complex.intCast_im, add_zero]
    exact Complex.im_div_two_pi_I_pos (by
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.mpr hq0) hq1)
  rw [logBranch_log_eq_log_add_of_im_neg hre him hqim, add_div,
    div_self Complex.two_pi_I_ne_zero, add_right_comm,
    add_one_of_eventuallyEq_comp_logBranch hG hγ0 (hγ1 0) (h₀.symm.trans h₁) hw]

end TauCeti
