/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Analytic continuation of the complex logarithm around circles

Continuing the principal complex logarithm `Complex.log` around the circle
`t ↦ circleMap 0 r (2 * π * n * t)` of positive radius `r > 0`, which winds `n ∈ ℤ` times around
the origin (counterclockwise for `n > 0`), yields an analytic continuation whose terminal germ at
`r` is shifted by `2 * π * I * n`.

Consequently, for a function `G` holomorphic on the upper half-plane and `0 < r < 1`, the germ of
`q ↦ G (log q / (2πi))` at `r` continues around the same circle to the germ of
`q ↦ G (log q / (2πi) + n)`: on functions of the cusp coordinate `q = exp (2πiτ)`, winding `n`
times around `q = 0` is the translation `τ ↦ τ + n`. Every continuation along that circle from that
germ ends there.

* `TauCeti.exists_isAnalyticContinuationAlong_log_circleMap`: existence of an analytic continuation
  of `Complex.log` along `n` turns of `circleMap 0 r`, starting at `Complex.log` and ending at
  `fun z => Complex.log z + 2 * π * I * n`, each carried function being a logarithm off `0`.
* `TauCeti.exists_isAnalyticContinuationAlong_comp_log_circleMap`: the corresponding continuation of
  `q ↦ G (log q / (2πi))` ending at `q ↦ G (log q / (2πi) + n)`.
* `TauCeti.IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_intCast`: every continuation of
  that germ along the circle ends at the germ of `q ↦ G (log q / (2πi) + n)` at `r`.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 8 §1.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX §2.
-/

public section

namespace TauCeti

open Filter Metric Set Topology unitInterval

private noncomputable def logCircleCont (n : ℤ) (t : I) (z : ℂ) : ℂ :=
  Complex.log (z * Complex.exp (-(2 * Real.pi * Complex.I * n * (t : ℂ)))) +
    2 * Real.pi * Complex.I * n * (t : ℂ)

private theorem logCircleCont_zero (n : ℤ) : logCircleCont n 0 = Complex.log := by
  ext z; simp [logCircleCont]

private theorem logCircleCont_one (n : ℤ) (z : ℂ) :
    logCircleCont n 1 z = Complex.log z + 2 * Real.pi * Complex.I * n := by
  have h1 : (((1 : I) : ℝ) : ℂ) = 1 := by simp
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I * n)) = 1 := by
    rw [Complex.exp_neg, show 2 * Real.pi * Complex.I * n = n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, inv_one]
  rw [logCircleCont, h1, mul_one, hexp, mul_one]

private theorem exp_logCircleCont (n : ℤ) (t : I) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (logCircleCont n t z) = z := by
  rw [logCircleCont, Complex.exp_add, Complex.exp_log (mul_ne_zero hz (Complex.exp_ne_zero _)),
    mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- **Analytic continuation of `Complex.log` around a circle of positive radius.** Continuing
`Complex.log` around `t ↦ circleMap 0 r (2 * π * n * t)` (`0 < r`, `n ∈ ℤ`), which winds `n` times
around the origin, produces an analytic continuation starting at `Complex.log` and ending at
`fun z => Complex.log z + 2 * π * I * n`. Every carried function is a logarithm off the origin. -/
theorem exists_isAnalyticContinuationAlong_log_circleMap {r : ℝ} (hr : 0 < r) (n : ℤ) :
    ∃ f : I → ℂ → ℂ,
      IsAnalyticContinuationAlong f (fun t => circleMap 0 r (2 * Real.pi * n * t)) univ ∧
      f 0 = Complex.log ∧
      (∀ z, f 1 z = Complex.log z + 2 * Real.pi * Complex.I * n) ∧
      ∀ t z, z ≠ 0 → Complex.exp (f t z) = z := by
  have hrot : ∀ t : I, circleMap 0 r (2 * Real.pi * n * t) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * (t : ℂ))) = (r : ℂ) := fun t => by
    rw [circleMap_zero]
    have hexp : Complex.exp (↑(2 * Real.pi * n * (t : ℝ)) * Complex.I) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * (t : ℂ))) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    rw [mul_assoc, hexp, mul_one]
  have hr_slit : (r : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hr))
  refine ⟨logCircleCont n, ⟨(by fun_prop : Continuous fun t : I =>
      circleMap 0 r (2 * Real.pi * n * t)).continuousOn, fun t _ => ?_, fun t _ => ?_⟩,
    logCircleCont_zero n, logCircleCont_one n, fun t z hz => exp_logCircleCont n t hz⟩
  · have hval : circleMap 0 r (2 * Real.pi * n * t) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * (t : ℂ))) ∈ Complex.slitPlane :=
      (hrot t).symm ▸ hr_slit
    exact ((analyticAt_id.mul analyticAt_const).clog hval).add analyticAt_const
  · let rot : I × ℂ → ℂ := fun p =>
      p.2 * Complex.exp (-(2 * Real.pi * Complex.I * n * ((p.1 : ℝ) : ℂ)))
    have hrot_val : rot (t, circleMap 0 r (2 * Real.pi * n * t)) ∈ Complex.slitPlane := by
      dsimp only [rot]; exact (hrot t).symm ▸ hr_slit
    have hcont1 : ContinuousAt (fun p : I × ℂ => logCircleCont n p.1 p.2)
        (t, circleMap 0 r (2 * Real.pi * n * t)) :=
      ((by fun_prop : Continuous rot).continuousAt.clog hrot_val).add (by fun_prop)
    have hcont2 : ContinuousAt (fun p : I × ℂ => logCircleCont n t p.2)
        (t, circleMap 0 r (2 * Real.pi * n * t)) :=
      ((continuous_snd.mul continuous_const).continuousAt.clog hrot_val).add continuousAt_const
    have hlt : ∀ᶠ p : I × ℂ in 𝓝 (t, circleMap 0 r (2 * Real.pi * n * t)),
        ‖logCircleCont n p.1 p.2 - logCircleCont n t p.2‖ < 1 := by
      simpa using Metric.tendsto_nhds.mp (hcont1.sub hcont2) 1 zero_lt_one
    have hmem : {p : I × ℂ | ‖logCircleCont n p.1 p.2 - logCircleCont n t p.2‖ < 1 ∧ p.2 ≠ 0} ∈
        𝓝 t ×ˢ 𝓝 (circleMap 0 r (2 * Real.pi * n * t)) := by
      rw [← nhds_prod_eq]; exact hlt.and (continuous_snd.continuousAt.eventually
        (eventually_ne_nhds (circleMap_ne_center hr.ne')))
    obtain ⟨V, hV, W', hW', hVW'⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW'
    have hcont_c : Continuous fun t : I => circleMap 0 r (2 * Real.pi * n * t) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hV
      (hcont_c.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self hε))))] with u ⟨huV, huW⟩
    filter_upwards [isOpen_ball.mem_nhds huW] with z hzW
    obtain ⟨hnorm, hz0⟩ := hVW' (mk_mem_prod huV (hεW hzW))
    exact Complex.eq_of_exp_eq_of_norm_sub_lt
      ((exp_logCircleCont n u hz0).trans (exp_logCircleCont n t hz0).symm)
      (hnorm.trans (by linarith [Real.two_le_pi]))

/-- A logarithm of a point of modulus `r < 1`, divided by `2πi`, lies in the upper half-plane. -/
private theorem im_div_two_pi_I_pos {w : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hw : ‖Complex.exp w‖ = r) : 0 < (w / (2 * Real.pi * Complex.I)).im := by
  have hre : w.re = Real.log r := by
    rw [← hw, Complex.norm_exp, Real.log_exp]
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  have : (w / (2 * Real.pi * Complex.I)).im = -w.re / (2 * Real.pi) := by
    rw [div_eq_mul_inv]
    simp [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    field_simp
  rw [this, hre]
  exact div_pos (by linarith) (by positivity)

/-- **Translation is monodromy in the cusp coordinate.** Let `G` be holomorphic on the upper
half-plane, `0 < r < 1` and `n ∈ ℤ`. The germ of `q ↦ G (log q / (2πi))` at `r` continues around
`t ↦ circleMap 0 r (2 * π * n * t)` to `q ↦ G (log q / (2πi) + n)`. -/
theorem exists_isAnalyticContinuationAlong_comp_log_circleMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (n : ℤ) :
    ∃ f : I → ℂ → E,
      IsAnalyticContinuationAlong f (fun t => circleMap 0 r (2 * Real.pi * n * t)) univ ∧
      f 0 = (fun q => G (Complex.log q / (2 * Real.pi * Complex.I))) ∧
      ∀ q, f 1 q = G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
  obtain ⟨l, hl, hl0, hl1, hexp⟩ := exists_isAnalyticContinuationAlong_log_circleMap hr n
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv := hl.analyticAt_comp (Φ := fun w => w / (2 * Real.pi * Complex.I))
    fun t _ => analyticAt_id.div analyticAt_const h2
  refine ⟨fun t q => G (l t q / (2 * Real.pi * Complex.I)), hdiv.analyticAt_comp fun t _ => ?_,
    by simp only [hl0], fun q => ?_⟩
  · refine hG _ (im_div_two_pi_I_pos hr hr1 ?_)
    rw [hexp t _ (circleMap_ne_center hr.ne'), norm_circleMap_zero, abs_of_pos hr]
  · simp only [hl1, add_div, mul_div_cancel_left₀ _ h2]

/-- **Every continuation around the circle ends at the translate.** Under the hypotheses of
`TauCeti.exists_isAnalyticContinuationAlong_comp_log_circleMap`, every analytic continuation along
`t ↦ circleMap 0 r (2 * π * n * t)` starting at the germ of `q ↦ G (log q / (2πi))` at `r` ends at
the germ of `q ↦ G (log q / (2πi) + n)` at `r`. -/
theorem IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_intCast {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {n : ℤ}
    {g : I → ℂ → E}
    (hg : IsAnalyticContinuationAlong g (fun t => circleMap 0 r (2 * Real.pi * n * t)) univ)
    (hg0 : g 0 =ᶠ[𝓝 (r : ℂ)] fun q => G (Complex.log q / (2 * Real.pi * Complex.I))) :
    g 1 =ᶠ[𝓝 (r : ℂ)] fun q => G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
  obtain ⟨f, hf, hf0, hf1⟩ := exists_isAnalyticContinuationAlong_comp_log_circleMap hG hr hr1 n
  have hc : ∀ t : I, t = 0 ∨ t = 1 → circleMap 0 r (2 * Real.pi * n * t) = r := by
    rintro t (rfl | rfl)
    · simp [circleMap_zero]
    · rw [circleMap_zero]
      have : Complex.exp (↑(2 * Real.pi * n * ((1 : I) : ℝ)) * Complex.I) = 1 := by
        rw [show (↑(2 * Real.pi * n * ((1 : I) : ℝ)) * Complex.I : ℂ) =
          n * (2 * Real.pi * Complex.I) by push_cast; simp; ring]
        exact Complex.exp_int_mul_two_pi_mul_I n
      rw [this, mul_one]
  have h := hg.eventuallyEq hf isPreconnected_univ (mem_univ 0) (mem_univ 1)
    (by rw [hc 0 (Or.inl rfl), hf0]; exact hg0)
  rw [hc 1 (Or.inr rfl)] at h
  exact h.trans (Filter.Eventually.of_forall fun q => hf1 q)

end TauCeti
