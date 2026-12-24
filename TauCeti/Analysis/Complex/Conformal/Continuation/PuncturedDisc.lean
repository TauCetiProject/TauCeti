/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
public import TauCeti.Analysis.Complex.Conformal.Monodromy
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Monodromy around the cusp along arbitrary loops

Let `G` be holomorphic on the upper half-plane and `0 < r < 1`. Consider a loop `γ` based at `r`
that stays in the punctured unit disc `0 < |q| < 1`. This file shows that the germ of
`q ↦ G (log q / (2πi))` at `r` continues along `γ` to the germ of `q ↦ G (log q / (2πi) + n)`,
where `n ∈ ℤ` is the winding number of `γ` around `0`. The argument reduces `γ` to the standard
circle `t ↦ circleMap 0 r (2πnt)`:

* `exp` is a covering map of `ℂ ∖ {0}` (`Complex.isCoveringMap_exp`), so `γ` has a continuous
  logarithm `ℓ` with `ℓ 0 = log r` (`IsCoveringMap.exists_path_lifts`). Its displacement
  `ℓ 1 - ℓ 0` is `2πin` for an integer `n`, which is the winding number.
* The straight-line homotopy from `ℓ` to `t ↦ log r + 2πint`, pushed through `exp`, is a homotopy
  from `γ` to the standard circle. It stays in the punctured unit disc because real parts of the
  interpolated logarithms stay negative, and it fixes the base point `r` at both ends
  (`TauCeti.exists_homotopy_circleMap_of_loop`).
* Along every path `exp ∘ L` with `L` continuous and `Re L < 0`, the germ continues through the
  local logarithms `q ↦ L t + log (q / exp (L t))`
  (`TauCeti.isAnalyticContinuationAlong_comp_logNear`). The free-homotopy monodromy theorem
  `TauCeti.monodromy_theorem_of_free_homotopy` therefore identifies the result along `γ` with the
  result along the standard circle. That result is
  `TauCeti.IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_intCast`.

The base point `r` lies on the positive real axis, and the principal logarithm is used there at
both ends. A positive winding number is counterclockwise and corresponds to `τ ↦ τ + n`.

* `TauCeti.exists_lift_of_loop`: the continuous logarithm and the winding number of a loop.
* `TauCeti.IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_of_loop`: given such a logarithm,
  every continuation of the germ along `γ` ends at the germ of `q ↦ G (log q / (2πi) + n)`.
-/

public section

namespace TauCeti

open Filter Metric Set Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The determination of the logarithm near `exp w` that takes the value `w` at `exp w`. -/
noncomputable def logNear (w q : ℂ) : ℂ :=
  w + Complex.log (q / Complex.exp w)

theorem exp_logNear (w : ℂ) {q : ℂ} (hq : q ≠ 0) : Complex.exp (logNear w q) = q := by
  rw [logNear, Complex.exp_add, Complex.exp_log (div_ne_zero hq (Complex.exp_ne_zero w)),
    mul_div_cancel₀ _ (Complex.exp_ne_zero w)]

theorem logNear_exp (w : ℂ) : logNear w (Complex.exp w) = w := by
  simp [logNear, Complex.exp_ne_zero]

/-- At a positive real base point `r`, `logNear (log r)` is the principal logarithm. -/
theorem logNear_log_ofReal {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : q ≠ 0) :
    logNear (Real.log r) q = Complex.log q := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [logNear, ← Complex.ofReal_exp, Real.exp_log hr, ← Complex.log_ofReal_mul hr
    (div_ne_zero hq hr'), mul_div_cancel₀ _ hr']

private theorem slit_div_exp (w : ℂ) : Complex.exp w / Complex.exp w ∈ Complex.slitPlane := by
  rw [div_self (Complex.exp_ne_zero w)]
  exact Complex.one_mem_slitPlane

private theorem im_div_two_pi_I (w : ℂ) :
    (w / (2 * Real.pi * Complex.I)).im = -w.re / (2 * Real.pi) := by
  rw [div_eq_mul_inv]
  simp [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  field_simp

/-- **The local logarithms form a continuation.** Along `t ↦ exp (L t)` with `L` continuous, the
functions `q ↦ L t + log (q / exp (L t))` form an analytic continuation. -/
theorem isAnalyticContinuationAlong_logNear {L : I → ℂ} (hL : Continuous L) :
    IsAnalyticContinuationAlong (fun t q ↦ logNear (L t) q) (fun t ↦ Complex.exp (L t)) univ := by
  have hcpt : ∀ t : I, ContinuousAt (fun p : I × ℂ ↦ logNear (L p.1) p.2)
      (t, Complex.exp (L t)) := fun t ↦ by
    have hc : ContinuousAt (fun p : I × ℂ ↦ p.2 / Complex.exp (L p.1)) (t, Complex.exp (L t)) :=
      (continuous_snd.div (Complex.continuous_exp.comp (hL.comp continuous_fst))
        fun p ↦ Complex.exp_ne_zero _).continuousAt
    exact ((hL.comp continuous_fst).continuousAt).add (hc.clog (slit_div_exp _))
  refine ⟨(Complex.continuous_exp.comp hL).continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have ha : AnalyticAt ℂ (fun q : ℂ ↦ q / Complex.exp (L t)) (Complex.exp (L t)) := by
      fun_prop (disch := exact Complex.exp_ne_zero _)
    exact analyticAt_const.add (ha.clog (slit_div_exp _))
  · have hcont2 : ContinuousAt (fun p : I × ℂ ↦ logNear (L t) p.2) (t, Complex.exp (L t)) :=
      continuousAt_const.add (((continuous_snd.div_const _).continuousAt).clog (slit_div_exp _))
    have hlt : ∀ᶠ p : I × ℂ in 𝓝 (t, Complex.exp (L t)),
        ‖logNear (L p.1) p.2 - logNear (L t) p.2‖ < 1 := by
      have := Metric.tendsto_nhds.mp ((hcpt t).sub hcont2) 1 zero_lt_one
      simpa using this
    have hmem : {p : I × ℂ | ‖logNear (L p.1) p.2 - logNear (L t) p.2‖ < 1 ∧ p.2 ≠ 0} ∈
        𝓝 t ×ˢ 𝓝 (Complex.exp (L t)) := by
      rw [← nhds_prod_eq]
      exact hlt.and (continuous_snd.continuousAt.eventually
        (eventually_ne_nhds (Complex.exp_ne_zero _)))
    obtain ⟨V, hV, W', hW', hVW'⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW'
    have hcont_c : Continuous fun t : I ↦ Complex.exp (L t) := Complex.continuous_exp.comp hL
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hV
      (hcont_c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hε))))]
      with u ⟨huV, huW⟩
    filter_upwards [isOpen_ball.mem_nhds huW] with z hzW
    obtain ⟨hnorm, hz0⟩ := hVW' (mk_mem_prod huV (hεW hzW))
    exact Complex.eq_of_exp_eq_of_norm_sub_lt
      ((exp_logNear _ hz0).trans (exp_logNear _ hz0).symm)
      (hnorm.trans (by linarith [Real.two_le_pi]))

/-- **Continuation of a function of the cusp variable along a lifted path.** Let `G` be
holomorphic on the upper half-plane and `λ` continuous with negative real part. Along
`t ↦ exp (L t)`, the functions `q ↦ G (logNear (L t) q / (2πi))` form an analytic continuation. -/
theorem isAnalyticContinuationAlong_comp_logNear {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {L : I → ℂ} (hL : Continuous L)
    (hre : ∀ t, (L t).re < 0) :
    IsAnalyticContinuationAlong (fun t q ↦ G (logNear (L t) q / (2 * Real.pi * Complex.I)))
      (fun t ↦ Complex.exp (L t)) univ := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv := (isAnalyticContinuationAlong_logNear hL).analyticAt_comp
    (Φ := fun w ↦ w / (2 * Real.pi * Complex.I)) fun t _ ↦ analyticAt_id.div analyticAt_const h2
  refine hdiv.analyticAt_comp fun t _ ↦ hG _ ?_
  change 0 < (logNear (L t) (Complex.exp (L t)) / (2 * Real.pi * Complex.I)).im
  rw [logNear_exp, im_div_two_pi_I]
  exact div_pos (by linarith [hre t]) (by positivity)

/-- **Winding number of a loop in the punctured plane.** A loop `γ` at `r > 0` avoiding `0` has a
continuous logarithm `ℓ` with `ℓ 0 = log r` and `ℓ 1 = log r + 2πin` for an integer `n`. -/
theorem exists_lift_of_loop {r : ℝ} (hr : 0 < r) {γ : I → ℂ} (hγ : Continuous γ)
    (h0 : γ 0 = r) (h1 : γ 1 = r) (hγ0 : ∀ t, γ t ≠ 0) :
    ∃ (n : ℤ) (ℓ : I → ℂ), Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t) = γ t) ∧
      ℓ 0 = Real.log r ∧ ℓ 1 = Real.log r + 2 * Real.pi * Complex.I * n := by
  let γ' : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t ↦ ⟨γ t, hγ0 t⟩, hγ.subtype_mk _⟩
  have hexpr : Complex.exp (Real.log r) = r := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  obtain ⟨Γ, hΓ, hΓ0⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ' (Real.log r)
    (Subtype.ext (by simp [γ', h0, hexpr]))
  have hexp : ∀ t, Complex.exp (Γ t) = γ t := fun t ↦
    congrArg Subtype.val (congrFun hΓ t)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((hexp 1).trans (h1.trans (hexpr.symm.trans (by rw [← hΓ0]))))
  refine ⟨n, Γ, Γ.continuous, hexp, hΓ0, ?_⟩
  rw [hn, hΓ0]
  ring

/-- **Homotopy to the standard circle.** Let `γ` be a loop at `r > 0` in the punctured unit disc,
with continuous logarithm `ℓ` from `log r` to `log r + 2πin`. Then
`h (s, t) = exp ((1 - s) ℓ t + s (log r + 2πint))` is a homotopy from `γ` to
`t ↦ circleMap 0 r (2πnt)`. It fixes `r` at both ends, stays in the punctured unit disc, and each
row is `exp` of a continuous function with negative real part. -/
theorem exists_homotopy_circleMap_of_loop {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {γ : I → ℂ}
    {n : ℤ} {ℓ : I → ℂ} (hℓ : Continuous ℓ) (hexp : ∀ t, Complex.exp (ℓ t) = γ t)
    (hγ1 : ∀ t, ‖γ t‖ < 1) (hℓ0 : ℓ 0 = Real.log r)
    (hℓ1 : ℓ 1 = Real.log r + 2 * Real.pi * Complex.I * n) :
    ∃ Λ : I × I → ℂ, Continuous Λ ∧ (∀ x, (Λ x).re < 0) ∧
      (∀ t, Complex.exp (Λ (0, t)) = γ t) ∧
      (∀ t, Complex.exp (Λ (1, t)) = circleMap 0 r (2 * Real.pi * n * t)) ∧
      (∀ s, Λ (s, 0) = Real.log r) ∧
      ∀ s, Λ (s, 1) = Real.log r + 2 * Real.pi * Complex.I * n := by
  have hre : ∀ t, (ℓ t).re < 0 := fun t ↦ by
    have h := hγ1 t
    rw [← hexp t, Complex.norm_exp] at h
    by_contra hh
    linarith [Real.one_le_exp (not_lt.mp hh)]
  have hlogr : Real.log r < 0 := Real.log_neg hr hr1
  refine ⟨fun x ↦ (1 - (x.1 : ℂ)) * ℓ x.2 +
      (x.1 : ℂ) * (Real.log r + 2 * Real.pi * Complex.I * n * (x.2 : ℂ)), by fun_prop,
    fun x ↦ ?_, fun t ↦ by simp [hexp], fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hs0 : (0 : ℝ) ≤ x.1 := unitInterval.nonneg x.1
    have hs1 : (x.1 : ℝ) ≤ 1 := unitInterval.le_one x.1
    have hform : ((1 - (x.1 : ℂ)) * ℓ x.2 +
        (x.1 : ℂ) * (Real.log r + 2 * Real.pi * Complex.I * n * (x.2 : ℂ))).re =
        (1 - x.1) * (ℓ x.2).re + x.1 * Real.log r := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hform]
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]; simpa using hre x.2
    · nlinarith [hre x.2, mul_neg_of_pos_of_neg h hlogr]
  · simp only [Set.Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul]
    rw [circleMap_zero, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    congr 2
    push_cast
    ring
  · simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, add_zero, hℓ0]
    ring
  · simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, hℓ1]
    ring

/-- **Monodromy along an arbitrary loop around the cusp.** Let `G` be holomorphic on the upper
half-plane, `0 < r < 1`, and `γ` a loop in the punctured unit disc with a continuous logarithm `ℓ`
from `log r` to `log r + 2πin` (so `γ` is based at `r` and winds `n` times around `0`; such `ℓ`
and `n` exist by `TauCeti.exists_lift_of_loop`). Every analytic continuation along `γ` that starts
at the germ of `q ↦ G (log q / (2πi))` at `r` ends at the germ of `q ↦ G (log q / (2πi) + n)`. -/
theorem IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_of_loop [CompleteSpace E]
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) {n : ℤ} {ℓ : I → ℂ} (hℓ : Continuous ℓ)
    (hexp : ∀ t, Complex.exp (ℓ t) = γ t) (hℓ0 : ℓ 0 = Real.log r)
    (hℓ1 : ℓ 1 = Real.log r + 2 * Real.pi * Complex.I * n) {g : I → ℂ → E}
    (hg : IsAnalyticContinuationAlong g γ univ)
    (hg0 : g 0 =ᶠ[𝓝 (r : ℂ)] (fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I)))) :
    g 1 =ᶠ[𝓝 (r : ℂ)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
  have hexpr : Complex.exp (Real.log r) = r := by rw [← Complex.ofReal_exp, Real.exp_log hr]
  have h0 : γ 0 = r := by rw [← hexp, hℓ0, hexpr]
  have h1 : γ 1 = r := by
    rw [← hexp, hℓ1, Complex.exp_add, hexpr,
      show 2 * Real.pi * Complex.I * n = n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨Λ, hΛ, hΛre, hΛ0, hΛ1, hΛs0, hΛs1⟩ :=
    exists_homotopy_circleMap_of_loop hr hr1 hℓ hexp hγ1 hℓ0 hℓ1
  have hrow : ∀ s : I, Continuous fun t : I ↦ Λ (s, t) := fun s ↦ by fun_prop
  set f : I → I → ℂ → E := fun s t q ↦ G (logNear (Λ (s, t)) q / (2 * Real.pi * Complex.I))
  have hf : ∀ s, IsAnalyticContinuationAlong (f s) (fun t ↦ Complex.exp (Λ (s, t))) univ :=
    fun s ↦ isAnalyticContinuationAlong_comp_logNear hG (hrow s) fun t ↦ hΛre (s, t)
  have hend : ∀ s, Complex.exp (Λ (s, 1)) = r := fun s ↦ by
    rw [hΛs1, Complex.exp_add, hexpr,
      show 2 * Real.pi * Complex.I * n = n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hstartfun : ∀ s, f s 0 = f 0 0 := fun s ↦ by simp only [f, hΛs0]
  -- The germ at the start of every row is the principal one.
  have hgerm : ∀ s, f s 0 =ᶠ[𝓝 (r : ℂ)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I)) :=
    fun s ↦ by
      filter_upwards [eventually_ne_nhds (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)] with q hq
      simp only [f, hΛs0, logNear_log_ofReal hr hq]
  -- Monodromy across the homotopy.
  have hstart : IsAnalyticContinuationAlong (fun s ↦ f s 0)
      (fun s ↦ Complex.exp (Λ (s, 0))) univ := by
    have hc := IsAnalyticContinuationAlong.const (F := f 0 0)
      (γ := fun s : I ↦ Complex.exp (Λ (s, 0))) (s := univ)
      (by simp only [hΛs0]; exact continuousOn_const)
      fun s _ ↦ by simpa [hΛs0] using (hf 0).analyticAt 0 (mem_univ 0)
    exact hc.congr fun s _ ↦ by rw [hstartfun s]
  have hmono := monodromy_theorem_of_free_homotopy
    (h := fun x ↦ Complex.exp (Λ x)) (by fun_prop) hf hstart
  have hconst : IsAnalyticContinuationAlong (fun _ : I ↦ f 0 1)
      (fun s ↦ Complex.exp (Λ (s, 1))) univ :=
    .const (by simp only [hend]; exact continuousOn_const)
      fun s _ ↦ by simpa [hend] using (hf 0).analyticAt 1 (mem_univ 1)
  have h01 : f 1 1 =ᶠ[𝓝 (r : ℂ)] f 0 1 := by
    simpa [hend] using hmono.eventuallyEq hconst isPreconnected_univ (mem_univ 0) (mem_univ 1) .rfl
  -- Along `γ` itself, and along the standard circle.
  have hγrow : IsAnalyticContinuationAlong (f 0) γ univ :=
    (hf 0).congr_path fun t _ ↦ (hΛ0 t).symm
  have hg1 : g 1 =ᶠ[𝓝 (r : ℂ)] f 0 1 := by
    have := hg.eventuallyEq hγrow isPreconnected_univ (mem_univ 0) (mem_univ 1)
      (by rw [h0]; exact hg0.trans (hgerm 0).symm)
    rwa [h1] at this
  have hcircle : IsAnalyticContinuationAlong (f 1)
      (fun t ↦ circleMap 0 r (2 * Real.pi * n * t)) univ :=
    (hf 1).congr_path fun t _ ↦ (hΛ1 t).symm
  exact hg1.trans (h01.symm.trans (hcircle.eventuallyEq_comp_log_add_intCast hG hr hr1
    (by simpa using hgerm 1)))

end TauCeti
