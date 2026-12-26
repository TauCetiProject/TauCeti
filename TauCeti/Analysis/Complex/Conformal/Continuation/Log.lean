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
form a continuation. The circle theorem is the special case of a linear lift.
The endpoint formulas hold for every `z`, including `z = 0`; the identity `exp (f t z) = z`
is asserted only for `z ≠ 0`.

* `TauCeti.IsAnalyticContinuationAlong.ne_zero_of_log`: a path carrying a continuation
  of the logarithm avoids zero.
* `TauCeti.isAnalyticContinuationAlong_logBranch`: continuation along any continuous exponential
  lift.
* `TauCeti.exists_isAnalyticContinuationAlong_log_circleMap`: continuation of the principal
  logarithm around a circle with every integer winding number.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 8 §1.
* J. B. Conway, *Functions of One Complex Variable I* (GTM 11), Ch. IX §2.
* F. Diamond and J. Shurman, *A First Course in Modular Forms* (2005), §1.1, p. 3,
  for local logarithms of the punctured-disc coordinate.
-/

public section

namespace TauCeti

open Filter Metric Set Topology unitInterval

/-- A path carrying an analytic continuation of the principal logarithm avoids zero
throughout the connected set of parameters. -/
theorem IsAnalyticContinuationAlong.ne_zero_of_log {X : Type*} [TopologicalSpace X]
    {s : Set X} {c : X → ℂ} {f : X → ℂ → ℂ} {a b : X}
    (hf : IsAnalyticContinuationAlong f c s) (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s)
    (h : f a =ᶠ[𝓝 (c a)] Complex.log) : c b ≠ 0 := by
  have he : IsAnalyticContinuationAlong (fun t z ↦ Complex.exp (f t z)) c s :=
    hf.analyticAt_comp fun _ _ ↦ analyticAt_id.cexp
  have hi : IsAnalyticContinuationAlong (fun _ ↦ id) c s :=
    .const hf.continuousOn fun _ _ ↦ analyticAt_id
  have h₀ : (fun z ↦ Complex.exp (f a z)) =ᶠ[𝓝 (c a)] id := by
    apply ((he.analyticAt a ha).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_id).mp
    have hn := (eventually_cofinite_ne (0 : ℂ)).filter_mono (nhdsNE_le_cofinite (c a))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, hn] with z hz hnz
    rw [hz, Complex.exp_log hnz, id_eq]
  exact (he.eq_of_eventuallyEq hi hs ha hb h₀).symm.trans_ne (Complex.exp_ne_zero _)

/-- **The local logarithms form a continuation.** Along `t ↦ exp (L t)` with `L` continuous, the
functions `q ↦ L t + log (q / exp (L t))` form an analytic continuation. -/
theorem isAnalyticContinuationAlong_logBranch {X : Type*} [TopologicalSpace X]
    {L : X → ℂ} (hL : Continuous L) :
    IsAnalyticContinuationAlong (fun t q ↦ Complex.logBranch (L t) q)
      (fun t ↦ Complex.exp (L t)) univ := by
  have hslit (t : X) : Complex.exp (L t) / Complex.exp (L t) ∈ Complex.slitPlane := by
    simpa only [div_self (Complex.exp_ne_zero _)] using Complex.one_mem_slitPlane
  have hcpt : ∀ t : X, ContinuousAt (fun p : X × ℂ ↦ Complex.logBranch (L p.1) p.2)
      (t, Complex.exp (L t)) := fun t ↦ by
    have hc : ContinuousAt (fun p : X × ℂ ↦ p.2 / Complex.exp (L p.1)) (t, Complex.exp (L t)) :=
      (continuous_snd.div (Complex.continuous_exp.comp (hL.comp continuous_fst))
        fun p ↦ Complex.exp_ne_zero _).continuousAt
    simpa only [Complex.logBranch_def, Pi.add_def, Function.comp_def] using
      ((hL.comp continuous_fst).continuousAt).add (hc.clog (hslit t))
  refine ⟨(Complex.continuous_exp.comp hL).continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · exact Complex.analyticAt_logBranch (hslit t)
  · have hcont2 : ContinuousAt (fun p : X × ℂ ↦ Complex.logBranch (L t) p.2)
        (t, Complex.exp (L t)) :=
      by simpa only [Complex.logBranch_def, Pi.add_def, Function.comp_def] using
        continuousAt_const.add (((continuous_snd.div_const _).continuousAt).clog (hslit t))
    have hlt : ∀ᶠ p : X × ℂ in 𝓝 (t, Complex.exp (L t)),
        ‖Complex.logBranch (L p.1) p.2 - Complex.logBranch (L t) p.2‖ < 1 := by
      have := Metric.tendsto_nhds.mp ((hcpt t).sub hcont2) 1 zero_lt_one
      simpa using this
    have hmem : {p : X × ℂ |
        ‖Complex.logBranch (L p.1) p.2 - Complex.logBranch (L t) p.2‖ < 1 ∧ p.2 ≠ 0} ∈
        𝓝 t ×ˢ 𝓝 (Complex.exp (L t)) := by
      rw [← nhds_prod_eq]
      exact hlt.and (continuous_snd.continuousAt.eventually
        (eventually_ne_nhds (Complex.exp_ne_zero _)))
    obtain ⟨V, hV, W', hW', hVW'⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW'
    have hcont_c : Continuous fun t : X ↦ Complex.exp (L t) := Complex.continuous_exp.comp hL
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hV
      (hcont_c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hε))))]
      with u ⟨huV, huW⟩
    filter_upwards [isOpen_ball.mem_nhds huW] with z hzW
    obtain ⟨hnorm, hz0⟩ := hVW' (mk_mem_prod huV (hεW hzW))
    exact Complex.eq_of_exp_eq_of_norm_sub_lt
      ((Complex.exp_logBranch _ hz0).trans (Complex.exp_logBranch _ hz0).symm)
      (hnorm.trans (by linarith [Real.two_le_pi]))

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
  refine ⟨fun t ↦ Complex.logBranch (2 * Real.pi * Complex.I * n * (t : ℂ)),
    hf.congr (fun t _ ↦ ?_), ?_, ?_, fun t z hz ↦ Complex.exp_logBranch _ hz⟩
  · filter_upwards [eventually_ne_nhds (circleMap_ne_center hr.ne')] with z hz
    exact (Complex.logBranch_ofReal_add (Real.log r)
      (2 * Real.pi * Complex.I * n * (t : ℂ)) hz).symm
  · ext z
    simp [Complex.logBranch_def]
  · intro z
    simpa [Complex.logBranch_def, mul_assoc, mul_comm, mul_left_comm] using
      Complex.logBranch_add_int_mul_two_pi_mul_I 0 z n

end TauCeti
