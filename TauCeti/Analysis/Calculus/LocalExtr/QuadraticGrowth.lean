/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.TangentCone.ProperSpace

/-!
# Quadratic growth from a second-order condition on the tangent cone

A function `f` has *quadratic growth* on a set `s` at `x` when `f x + σ ‖y - x‖ ^ 2 ≤ f y` for
some `σ > 0` and all `y ∈ s` near `x`; in particular `x` is then a strict local minimizer of `f`
on `s`. This file proves the second-order sufficient condition for quadratic growth in a proper
real normed space, in the form used for constrained minimization: the second-order information
comes from an auxiliary function `L` that minorizes the increments of `f` on `s`,
`L y - L x ≤ f y - f x`, and is `C²` and stationary at `x`. If the Hessian of `L` at `x` is
positive on every nonzero direction `d` of the tangent cone `posTangentConeAt s x` along which
`f` does not increase to first order, `fderiv ℝ f x d ≤ 0`, then `f` has quadratic growth on `s`
at `x`.

For a nonlinear program, `s` is the feasible set and `L` is the Lagrangian
`f + ∑ i, μ i • g i + ∑ j, ν j • h j` of a Karush–Kuhn–Tucker multiplier `(μ, ν)`: it is at most
`f` on the feasible set, agrees with `f` at `x` by complementary slackness, and is stationary at
`x`. Taking `L = f` gives the second-order sufficient condition at a point where `f` is `C²`
with `fderiv ℝ f x = 0`, with positivity required on every nonzero tangent direction of `s`.

The proof is by contradiction. Points `y ∈ s` violating the growth estimate for every `σ > 0`
accumulate at `x` along a direction `d` of the tangent cone
(`TauCeti.exists_mem_posTangentConeAt_tendsto_inv_norm_smul_sub`). The first-order expansion of
`f` gives `fderiv ℝ f x d ≤ 0`, and the second-order expansion of `L`
(`ContDiffAt.isLittleO_sub_taylor_two`) gives `fderiv ℝ (fderiv ℝ L) x d d ≤ 0`,
contradicting the hypothesis. No differentiability of `f` is needed: where `f` is not
differentiable, `fderiv ℝ f x = 0` and the hypothesis asks for positivity on all of the tangent
cone.

## Main statements

* `TauCeti.exists_quadratic_growth_of_fderiv_fderiv_pos`: the second-order sufficient condition
  for quadratic growth on a set.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Definition 2.11 and Proposition 2.12.
* A. Nemirovski, *Optimization II: Numerical Methods for Nonlinear Continuous Optimization*,
  Theorem 8.2.7.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- If `f` does not have quadratic growth on `s` at `x`, there is a nontrivial filter converging
to `x` through `s \ {x}` along which the increment `f y - f x` is eventually at most
`ε * ‖y - x‖ ^ 2`, for every `ε > 0`. -/
private theorem exists_neBot_forall_eventually_sub_le_of_not_quadratic_growth {s : Set E}
    {f : E → ℝ} {x : E} (h : ¬∃ σ > 0, ∀ᶠ y in 𝓝[s] x, f x + σ * ‖y - x‖ ^ 2 ≤ f y) :
    ∃ l : Filter E, l.NeBot ∧ l ≤ 𝓝[s \ {x}] x ∧
      ∀ ε > 0, ∀ᶠ y in l, f y - f x ≤ ε * ‖y - x‖ ^ 2 := by
  push Not at h
  set B : ℕ → Set E := fun n ↦ {y | f y < f x + ((n : ℝ) + 1)⁻¹ * ‖y - x‖ ^ 2}
  have hanti : Antitone fun n ↦ 𝓝[s] x ⊓ 𝓟 (B n) := fun m n hmn ↦ by
    refine inf_le_inf_left _ (principal_mono.2 fun y (hy : _ < _) ↦ ?_)
    refine hy.trans_le ?_
    gcongr
  have hne : (⨅ n, 𝓝[s] x ⊓ 𝓟 (B n)).NeBot :=
    iInf_neBot_of_directed hanti.directed_ge fun n ↦ frequently_iff_neBot.1 (h _ (by positivity))
  refine ⟨_, hne, ?_, fun ε hε ↦ ?_⟩
  · -- The point `x` itself violates no growth estimate, so it is not in `B 0`.
    refine tendsto_id'.1 (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (iInf_le _ 0).trans (inf_le_left.trans nhdsWithin_le_nhds)
    · refine mem_iInf_of_mem 0 (mem_inf_of_inter self_mem_nhdsWithin (mem_principal_self _) ?_)
      rintro y ⟨hys, hyB : _ < _⟩
      refine ⟨hys, fun (hyx : y = x) ↦ ?_⟩
      simp [hyx] at hyB
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iInf_of_mem n (mem_inf_of_right fun y (hy : _ < _) ↦ ?_)
    rw [one_div] at hn
    rw [mem_ofPred_eq]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg ‖y - x‖)]

/-- **Second-order sufficient condition for quadratic growth on a set.** In a proper real normed
space, let `L` be `C²` at `x`, stationary at `x`, and with increments at most those of `f` on `s`
near `x`. If the Hessian of `L` at `x` is
positive on every nonzero direction `d` of the tangent cone of `s` at `x` with
`fderiv ℝ f x d ≤ 0`, then `f` has quadratic growth on `s` at `x`: there is `σ > 0` with
`f x + σ * ‖y - x‖ ^ 2 ≤ f y` for all `y ∈ s` near `x`. -/
theorem exists_quadratic_growth_of_fderiv_fderiv_pos [ProperSpace E] {s : Set E} {f L : E → ℝ}
    {x : E} (hL : ContDiffAt ℝ 2 L x) (hLx : fderiv ℝ L x = 0)
    (hLf : ∀ᶠ y in 𝓝[s] x, L y - L x ≤ f y - f x)
    (hpos : ∀ d ∈ posTangentConeAt s x, d ≠ 0 → fderiv ℝ f x d ≤ 0 →
      0 < fderiv ℝ (fderiv ℝ L) x d d) :
    ∃ σ > 0, ∀ᶠ y in 𝓝[s] x, f x + σ * ‖y - x‖ ^ 2 ≤ f y := by
  by_contra hcon
  obtain ⟨l, hne, hl, hfl⟩ := exists_neBot_forall_eventually_sub_le_of_not_quadratic_growth hcon
  obtain ⟨d, hd, hd1, l', hl', hne', hu⟩ := exists_mem_posTangentConeAt_tendsto_inv_norm_smul_sub hl
  have hlx : l' ≤ 𝓝 x := hl'.trans (hl.trans nhdsWithin_le_nhds)
  have hpos' : ∀ᶠ y in l', 0 < ‖y - x‖ := (hl'.trans hl) <|
    mem_of_superset self_mem_nhdsWithin fun y hy ↦ norm_pos_iff.2 (sub_ne_zero.2 hy.2)
  -- The derivative of `f` is nonpositive in the direction `d`.
  have hfd : fderiv ℝ f x d ≤ 0 := by
    by_cases hf : DifferentiableAt ℝ f x
    swap
    · simp [fderiv_zero_of_not_differentiableAt hf]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine le_of_tendsto (((fderiv ℝ f x).continuous.tendsto d).comp hu) ?_
    filter_upwards [hl' (hfl (ε / 2) (half_pos hε)), hpos',
      hlx (hf.hasFDerivAt.isLittleO.bound (half_pos hε)),
      hlx (Metric.closedBall_mem_nhds x one_pos)] with y hyf hy0 hyR hy1
    rw [Metric.mem_closedBall, dist_eq_norm] at hy1
    rw [Real.norm_eq_abs] at hyR
    have hR := (abs_le.1 hyR).1
    simp only [Function.comp_apply, map_smul, smul_eq_mul, zero_add]
    rw [inv_mul_le_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left hy1 (le_of_lt (half_pos hε)), sq_nonneg ‖y - x‖]
  -- The Hessian of `L` is nonpositive at `d`, from the second-order expansion of `L`.
  have hLd : fderiv ℝ (fderiv ℝ L) x d d ≤ 0 := by
    have hT := hL.isLittleO_sub_taylor_two
    set H := fderiv ℝ (fderiv ℝ L) x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hH : Tendsto (fun y ↦ H (‖y - x‖⁻¹ • (y - x)) (‖y - x‖⁻¹ • (y - x))) l' (𝓝 (H d d)) :=
      (H.continuous₂.tendsto (d, d)).comp (hu.prodMk_nhds hu)
    refine le_of_tendsto hH ?_
    filter_upwards [hl' (hfl (ε / 4) (by positivity)), hpos', hlx (hT.bound (by positivity :
      0 < ε / 4)), hl' (hl (nhdsWithin_mono _ sdiff_subset hLf))] with y hyf hy0 hyT hyL
    rw [hLx, Real.norm_eq_abs, norm_pow, norm_norm] at hyT
    have hT' := (abs_le.1 hyT).1
    simp only [zero_apply, sub_zero, smul_eq_mul, map_smul, smul_apply, zero_add] at hT' ⊢
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  exact absurd (hpos d hd (by rintro rfl; simp at hd1) hfd) (not_lt.2 hLd)

end TauCeti
