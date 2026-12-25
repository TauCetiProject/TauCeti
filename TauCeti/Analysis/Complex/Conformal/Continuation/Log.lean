/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import TauCeti.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Analytic continuation of based logarithms and of the principal log around circles

Continuing the principal complex logarithm `Complex.log` around the circle
`t ↦ circleMap 0 r (2 * π * n * t)` of positive radius `r > 0`, which winds `n ∈ ℤ` times around
the origin (counterclockwise for `n > 0`), yields an analytic continuation whose terminal germ at
`r` is shifted by `2 * π * I * n`.

Along any path `exp ∘ L` with `L` continuous, the local branches `Complex.logBranch (L t)`
form a continuation. The circle theorem is obtained from this general lifted-path result;
no second proof of local germ constancy is needed. The circle witness retains its exact endpoint
values, including its unconstrained value at the origin.

* `TauCeti.isAnalyticContinuationAlong_logBranch`: continuation along any continuous exponential
  lift.
* `TauCeti.exists_isAnalyticContinuationAlong_log_circleMap`: continuation of the principal
  logarithm around a circle with every integer winding number.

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

/-- **The local logarithms form a continuation.** Along `t ↦ exp (L t)` with `L` continuous, the
functions `q ↦ L t + log (q / exp (L t))` form an analytic continuation. -/
theorem isAnalyticContinuationAlong_logBranch {L : I → ℂ} (hL : Continuous L) :
    IsAnalyticContinuationAlong (fun t q ↦ Complex.logBranch (L t) q)
      (fun t ↦ Complex.exp (L t)) univ := by
  have hslit (t : I) : Complex.exp (L t) / Complex.exp (L t) ∈ Complex.slitPlane := by
    simpa only [div_self (Complex.exp_ne_zero _)] using Complex.one_mem_slitPlane
  have hcpt : ∀ t : I, ContinuousAt (fun p : I × ℂ ↦ Complex.logBranch (L p.1) p.2)
      (t, Complex.exp (L t)) := fun t ↦ by
    have hc : ContinuousAt (fun p : I × ℂ ↦ p.2 / Complex.exp (L p.1)) (t, Complex.exp (L t)) :=
      (continuous_snd.div (Complex.continuous_exp.comp (hL.comp continuous_fst))
        fun p ↦ Complex.exp_ne_zero _).continuousAt
    simpa only [Complex.logBranch_def, Pi.add_def, Function.comp_def] using
      ((hL.comp continuous_fst).continuousAt).add (hc.clog (hslit t))
  refine ⟨(Complex.continuous_exp.comp hL).continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · exact Complex.analyticAt_logBranch (hslit t)
  · have hcont2 : ContinuousAt (fun p : I × ℂ ↦ Complex.logBranch (L t) p.2)
        (t, Complex.exp (L t)) :=
      by simpa only [Complex.logBranch_def, Pi.add_def, Function.comp_def] using
        continuousAt_const.add (((continuous_snd.div_const _).continuousAt).clog (hslit t))
    have hlt : ∀ᶠ p : I × ℂ in 𝓝 (t, Complex.exp (L t)),
        ‖Complex.logBranch (L p.1) p.2 - Complex.logBranch (L t) p.2‖ < 1 := by
      have := Metric.tendsto_nhds.mp ((hcpt t).sub hcont2) 1 zero_lt_one
      simpa using this
    have hmem : {p : I × ℂ |
        ‖Complex.logBranch (L p.1) p.2 - Complex.logBranch (L t) p.2‖ < 1 ∧ p.2 ≠ 0} ∈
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
      ((Complex.exp_logBranch _ hz0).trans (Complex.exp_logBranch _ hz0).symm)
      (hnorm.trans (by linarith [Real.two_le_pi]))

/-- The rotation family is the based branch off zero. -/
private theorem logCircleCont_eq_logBranch (r : ℝ) (n : ℤ) (t : I)
    {z : ℂ} (hz : z ≠ 0) :
    logCircleCont n t z =
      Complex.logBranch (Real.log r + 2 * Real.pi * Complex.I * n * (t : ℂ)) z := by
  let θ : ℂ := 2 * Real.pi * Complex.I * n * (t : ℂ)
  have hr' : (Real.exp (Real.log r) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos (Real.log r)).ne'
  have hrel : z * Complex.exp (-θ) =
      (Real.exp (Real.log r) : ℂ) * (z / Complex.exp (Real.log r + θ)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_neg]
    field_simp [hr', Complex.exp_ne_zero]
  -- Unfold the private rotation formula using the public branch characteristic formula.
  change Complex.log (z * Complex.exp (-θ)) + θ =
    (Real.log r + θ) + Complex.log (z / Complex.exp (Real.log r + θ))
  rw [hrel, Complex.log_ofReal_mul (Real.exp_pos (Real.log r))
    (div_ne_zero hz (Complex.exp_ne_zero _)), Real.log_exp]
  ring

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
  let L : I → ℂ := fun t ↦ Real.log r + 2 * Real.pi * Complex.I * n * (t : ℂ)
  have hL : Continuous L := by fun_prop
  have hpath : ∀ t, Complex.exp (L t) = circleMap 0 r (2 * Real.pi * n * t) := fun t ↦ by
    dsimp only [L]
    rw [circleMap_zero, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    congr 2
    push_cast
    ring
  have hf := (isAnalyticContinuationAlong_logBranch hL).congr_path
    (γ' := fun t ↦ circleMap 0 r (2 * Real.pi * n * t)) fun t _ ↦ (hpath t).symm
  refine ⟨logCircleCont n, hf.congr (fun t _ ↦ ?_), logCircleCont_zero n,
    logCircleCont_one n, fun t z hz ↦ exp_logCircleCont n t hz⟩
  filter_upwards [eventually_ne_nhds (circleMap_ne_center hr.ne')] with z hz
  exact logCircleCont_eq_logBranch r n t hz

end TauCeti
