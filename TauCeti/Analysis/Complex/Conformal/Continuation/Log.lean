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

/-!
# Analytic continuation of based logarithms and of the principal log around circles

Continuing the principal complex logarithm `Complex.log` around the circle
`t ↦ circleMap 0 r (2 * π * n * t)` of positive radius `r > 0`, which winds `n ∈ ℤ` times around
the origin (counterclockwise for `n > 0`), yields an analytic continuation whose terminal germ at
`r` is shifted by `2 * π * I * n`.

Along any path `exp ∘ L` with `L` continuous on a parameter set `s`, the local branches
`Complex.logBranch (L t)` form a continuation over `s`. The circle theorem is the special case
of a linear lift.
The endpoint formulas hold for every `z`, including `z = 0`; the identity `exp (f t z) = z`
is asserted only for `z ≠ 0`.

* `TauCeti.IsAnalyticContinuationAlong.ne_zero_of_log`: a path carrying a continuation
  of the logarithm avoids zero.
* `TauCeti.isAnalyticContinuationAlong_logBranch`: continuation over any parameter set on which
  the exponential lift is continuous.
* `TauCeti.exists_isAnalyticContinuationAlong_log_circleMap`: continuation of the principal
  logarithm around a circle with every integer winding number; every carried function is a
  logarithm off the origin.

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

/-- The based branches form a continuation along `exp` itself, over all base points. -/
private theorem isAnalyticContinuationAlong_logBranch_exp :
    IsAnalyticContinuationAlong (fun a q ↦ Complex.logBranch a q) Complex.exp univ := by
  have hslit (a : ℂ) : Complex.exp a / Complex.exp a ∈ Complex.slitPlane := by
    simpa only [div_self (Complex.exp_ne_zero _)] using Complex.one_mem_slitPlane
  refine ⟨Complex.continuous_exp.continuousOn, fun a _ ↦ Complex.analyticAt_logBranch (hslit a),
    fun a _ ↦ ?_⟩
  let U := {v : ℂ | v / Complex.exp a ∈ Complex.slitPlane}
  have hU : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_id.div_const (Complex.exp a))
  have hLc : ContinuousOn (Complex.logBranch a) U := fun _ hv ↦
    (Complex.analyticAt_logBranch hv).continuousAt.continuousWithinAt
  have hEq : EqOn (Complex.exp ∘ Complex.logBranch a) id U := fun _ hv ↦
    Complex.exp_logBranch a (fun h ↦ Complex.slitPlane_ne_zero hv (by simp [h]))
  have hnear : ∀ᶠ u in 𝓝 a, Complex.exp u ∈ U :=
    Complex.continuous_exp.continuousAt.eventually (hU.mem_nhds (hslit a))
  have hcont : ContinuousAt (fun u : ℂ ↦ |(u - a).im|) a :=
    (continuous_abs.comp Complex.continuous_im).continuousAt.comp
      (continuousAt_id.sub continuousAt_const)
  have hstrip : ∀ᶠ u in 𝓝 a, |(u - a).im| < Real.pi :=
    hcont (Iio_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [(hnear.and hstrip).filter_mono nhdsWithin_le_nhds] with u hu
  have he := Complex.eventuallyEq_logBranch_comp hU hLc hEq hu.1
  rw [Complex.logBranch_exp (abs_lt.mp hu.2).1 (abs_lt.mp hu.2).2.le] at he
  exact he.symm

/-- **The local logarithms form a continuation.** Along `t ↦ exp (L t)` with `L` continuous on
`s`, the based branches `Complex.logBranch (L t)`, that is `q ↦ L t + log (q / exp (L t))`, form
an analytic continuation over `s`. -/
theorem isAnalyticContinuationAlong_logBranch {X : Type*} [TopologicalSpace X]
    {L : X → ℂ} {s : Set X} (hL : ContinuousOn L s) :
    IsAnalyticContinuationAlong (fun t q ↦ Complex.logBranch (L t) q)
      (fun t ↦ Complex.exp (L t)) s :=
  isAnalyticContinuationAlong_logBranch_exp.reparam hL (mapsTo_univ _ _)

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
  have hf := (isAnalyticContinuationAlong_logBranch (s := univ) hL.continuousOn).congr_path
    (γ' := fun t ↦ circleMap 0 r (2 * Real.pi * n * t)) fun t _ ↦ (hpath t).symm
  refine ⟨fun t ↦ Complex.logBranch (2 * Real.pi * Complex.I * n * (t : ℂ)),
    hf.congr (fun t _ ↦ ?_), ?_, ?_, fun t z hz ↦ Complex.exp_logBranch _ hz⟩
  · filter_upwards [eventually_ne_nhds (circleMap_ne_center hr.ne')] with z hz
    exact (Complex.logBranch_ofReal_add (Real.log r)
      (2 * Real.pi * Complex.I * n * (t : ℂ)) hz).symm
  · ext z
    simp
  · intro z
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      Complex.logBranch_add_int_mul_two_pi_mul_I 0 z n

end TauCeti
