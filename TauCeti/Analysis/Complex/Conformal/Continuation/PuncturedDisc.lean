/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
public import TauCeti.Analysis.Complex.CoveringMap
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Cusp-coordinate continuation along arbitrary loops

For a holomorphic function `G` on the upper half-plane, a loop in the punctured unit disc whose
continuous logarithm has displacement `2πin` carries the germ of `G (log q / (2πi))` to the germ
of `G (log q / (2πi) + n)`. Existence is stated as well as uniqueness. The continuation follows
from the based branches along the supplied lift and existing path uniqueness; neither a homotopy
reduction nor completeness of the target normed space is needed.

`Complex.exists_continuous_exp_eq_of_loop` supplies the logarithm lift for any continuous
nonvanishing loop at any complex base point. Positive winding is counterclockwise and gives
positive translation.

For ModularFormsPartII §7.14, at width two put `G(u) = (2u)^j h(2u)`. The coordinate
`q = exp(πiτ)` then gives `τ ↦ τ + 2n`; for a 2-periodic `h` the terminal germ is
`(τ + 2n)^j h(τ)`. The target's local coordinate `x = λ/16 = q + O(q²)` has the same local
winding number. This supplies the local polynomial-shift step, not the full global monodromy
representation or the minimal differential operator.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), Remark 7.2.3, p. 688, for the positive-weight monodromy application.
* D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of Modular Forms*
  (2008), §5.4, Proposition 21 and Proof 1, pp. 61–62, for the solution functions `τ^j h(τ)`.
* F. Diamond and J. Shurman, *A First Course in Modular Forms* (2005), §§1.1–1.2, pp. 3 and 16,
  for the coordinate `exp(2πiτ/h)` and its local logarithms.

The continuation framework and its original textbook references are in
`TauCeti.Analysis.Complex.Conformal.Continuation.Basic`; this file consumes its path uniqueness.
-/

public section

namespace TauCeti

open Filter Metric Set Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Continuation of a function of the cusp variable along a lifted path.** Let `G` be
holomorphic on the upper half-plane and `L` continuous with negative real part. Along
`t ↦ exp (L t)`, the functions `q ↦ G (Complex.logBranch (L t) q / (2πi))` form an analytic
continuation. -/
theorem isAnalyticContinuationAlong_comp_logBranch {G : ℂ → E}
    (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {L : I → ℂ} (hL : Continuous L)
    (hre : ∀ t, (L t).re < 0) :
    IsAnalyticContinuationAlong
      (fun t q ↦ G (Complex.logBranch (L t) q / (2 * Real.pi * Complex.I)))
      (fun t ↦ Complex.exp (L t)) univ := by
  have hdiv := (isAnalyticContinuationAlong_logBranch hL).analyticAt_comp
    (Φ := fun w ↦ w / (2 * Real.pi * Complex.I))
    fun t _ ↦ analyticAt_id.div analyticAt_const Complex.two_pi_I_ne_zero
  refine hdiv.analyticAt_comp fun t _ ↦ hG _ ?_
  have hpos : 0 < (Complex.logBranch (L t) (Complex.exp (L t)) /
      (2 * Real.pi * Complex.I)).im := by
    rw [Complex.logBranch_exp_self]
    exact Complex.im_div_two_pi_I_pos (hre t)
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
  have hre : ∀ t, (ℓ t).re < 0 := fun t ↦ by
    have h := hγ1 t
    rw [← hexp t, Complex.norm_exp] at h
    by_contra hh
    linarith [Real.one_le_exp (not_lt.mp hh)]
  have hf := (isAnalyticContinuationAlong_comp_logBranch hG hℓ hre).congr_path
    (γ' := γ) fun t _ ↦ (hexp t).symm
  refine ⟨_, hf, rfl, ?_⟩
  funext q
  rw [hℓ1, Complex.logBranch_add_int_mul_two_pi_mul_I,
    add_div, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]

/-- **Uniqueness along an arbitrary cusp loop.** Every continuation with the principal initial
germ ends at the integer translate determined by its continuous logarithm lift. -/
theorem IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_intCast_of_loop
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im}) {r : ℝ} (hr : 0 < r)
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) {n : ℤ} {ℓ : I → ℂ} (hℓ : Continuous ℓ)
    (hexp : ∀ t, Complex.exp (ℓ t) = γ t) (hℓ0 : ℓ 0 = Real.log r)
    (hℓ1 : ℓ 1 = Real.log r + 2 * Real.pi * Complex.I * n) {g : I → ℂ → E}
    (hg : IsAnalyticContinuationAlong g γ univ)
    (hg0 : g 0 =ᶠ[𝓝 (r : ℂ)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I))) :
    g 1 =ᶠ[𝓝 (r : ℂ)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
  have hend : ℓ 1 = ℓ 0 + n * (2 * Real.pi * Complex.I) := by
    rw [hℓ1, hℓ0]
    ring
  obtain ⟨f, hf, hf0, hf1⟩ :=
    exists_isAnalyticContinuationAlong_comp_logBranch_of_loop hG hγ1 hℓ hexp hend
  have hprincipal : Complex.logBranch (ℓ 0) =ᶠ[𝓝 (r : ℂ)] Complex.log := by
    filter_upwards [eventually_ne_nhds (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)] with q hq
    rw [hℓ0, Complex.logBranch_ofReal (Real.log r) hq]
  have hf0' : f 0 =ᶠ[𝓝 (r : ℂ)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I)) := by
    rw [hf0]
    filter_upwards [hprincipal] with q hq
    rw [hq]
  have hf1' : f 1 =ᶠ[𝓝 (r : ℂ)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
    rw [hf1]
    filter_upwards [hprincipal] with q hq
    rw [hq]
  have hexpr : Complex.exp (Real.log r) = r := by rw [← Complex.ofReal_exp, Real.exp_log hr]
  have h0 : γ 0 = r := by rw [← hexp, hℓ0, hexpr]
  have h1 : γ 1 = r := by
    rw [← hexp, hℓ1, Complex.exp_add, hexpr,
      mul_comm (2 * Real.pi * Complex.I) (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := hg.eventuallyEq hf isPreconnected_univ (mem_univ 0) (mem_univ 1)
    (by rw [h0]; exact hg0.trans hf0'.symm)
  rw [h1] at h
  exact h.trans hf1'

end TauCeti
