/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Cusp-coordinate continuation along arbitrary loops

For a holomorphic function `G` on the upper half-plane, a loop in the punctured unit disc whose
continuous logarithm has displacement `2πin` carries the germ of
`G (Complex.logBranch (ℓ 0) q / (2πi))` to its translate by `n` in the argument of `G`.
With a base point in the slit plane, the initial and terminal germs can be written with the
principal logarithm, for any lift with the given displacement.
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
  have hre : ∀ t, (ℓ t).re < 0 := fun t ↦ by
    have h := hγ1 t
    rw [← hexp t, Complex.norm_exp] at h
    by_contra hh
    linarith [Real.one_le_exp (not_lt.mp hh)]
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

/-- **Uniqueness at a slit-plane base point.** When the loop starts in `Complex.slitPlane`, the
initial and terminal germs in the cusp loop theorem can be written using the principal
logarithm; the lift `ℓ` enters only through its displacement `2πin`. -/
theorem IsAnalyticContinuationAlong.eventuallyEq_comp_log_add_intCast_of_loop
    {G : ℂ → E} (hG : AnalyticOnNhd ℂ G {z | 0 < z.im})
    {γ : I → ℂ} (hγ1 : ∀ t, ‖γ t‖ < 1) (h0 : γ 0 ∈ Complex.slitPlane) {n : ℤ} {ℓ : I → ℂ}
    (hℓ : Continuous ℓ) (hexp : ∀ t, Complex.exp (ℓ t) = γ t)
    (hℓ1 : ℓ 1 = ℓ 0 + n * (2 * Real.pi * Complex.I))
    {g : I → ℂ → E} (hg : IsAnalyticContinuationAlong g γ univ)
    (hg0 : g 0 =ᶠ[𝓝 (γ 0)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I))) :
    g 1 =ᶠ[𝓝 (γ 0)] fun q ↦ G (Complex.log q / (2 * Real.pi * Complex.I) + n) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((hexp 0).trans (Complex.exp_log (Complex.slitPlane_ne_zero h0)).symm)
  let ℓ' : I → ℂ := fun t ↦ ℓ t - k * (2 * Real.pi * Complex.I)
  have hexp' (t : I) : Complex.exp (ℓ' t) = γ t := by
    simp only [ℓ', Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hexp]
  have hℓ1' : ℓ' 1 = ℓ' 0 + n * (2 * Real.pi * Complex.I) := by
    simp only [ℓ', hℓ1]
    ring
  have hprincipal : Complex.logBranch (ℓ' 0) =ᶠ[𝓝 (γ 0)] Complex.log := by
    have h : ℓ' 0 = Complex.log (γ 0) := by simp only [ℓ', hk, add_sub_cancel_right]
    rw [h]
    exact Complex.logBranch_log_eventuallyEq h0
  have hg0' : g 0 =ᶠ[𝓝 (γ 0)] fun q ↦
      G (Complex.logBranch (ℓ' 0) q / (2 * Real.pi * Complex.I)) := by
    filter_upwards [hg0, hprincipal] with q hq hq'
    rw [hq, hq']
  have hℓ' : Continuous ℓ' := hℓ.sub continuous_const
  filter_upwards [hg.eventuallyEq_comp_logBranch_add_intCast_of_loop hG hγ1 hℓ' hexp' hℓ1' hg0',
    hprincipal] with q hq hq'
  rw [hq, hq']

end TauCeti
