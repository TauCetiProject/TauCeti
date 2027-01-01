/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential bounds from a bound on the derivative

If the right derivative of `f` on `[a, b)` has norm at most `M e^{α(t - a)}`, then
`‖f t - f a‖ ≤ gronwallBound 0 α M (t - a)` on `[a, b]`, which is `(M / α) (e^{α(t - a)} - 1)` for
`α ≠ 0` and `M (t - a)` for `α = 0`; for `α > 0` and `M ≥ 0` this gives
`‖f t‖ ≤ (‖f a‖ + M / α) e^{α(t - a)}`. Iterating this, an exponential bound of positive
rate on the `n`th derivative of a `C^n` function on `[a, ∞)` gives exponential bounds of the
same rate on all lower derivatives. This is the form in which a Laplace integral of an
iterated derivative is shown to converge in the asymptotics of Laplace integrals by
integration by parts (`TauCeti.Analysis.LaplaceTransform.IntegrationByParts`).

## Main results

* `TauCeti.norm_sub_le_gronwallBound_of_norm_deriv_right_le`: the bound for the increment of
  `f` from the bound for `f'`.
* `TauCeti.norm_le_mul_exp_of_hasDerivWithinAt`: the resulting bound for `f`, for `α > 0`.
* `TauCeti.norm_sub_le_div_of_norm_deriv_right_le_exp_neg`: a curve with exponentially decaying
  velocity stays at bounded distance from its starting point.
* `ContDiffOn.exists_norm_iteratedDerivWithin_le_mul_exp`: the bound for the lower derivatives
  of a `C^n` function.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>):
`Asymptotics.norm_le_mul_exp_of_hasDerivWithinAt` in
`DLMFMathlib/Analysis/Asymptotics/ExponentialGrowth.lean` and the private
`laplace_derivatives_exp_bound` in `DLMF/AsymptoticApproximations/Integrals/Parts.lean`. Here the
increment bound is derived from Mathlib's fencing theorem
`image_norm_le_of_norm_deriv_right_le_deriv_boundary`.
-/

public section

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TauCeti

/-- If `f` is continuous on `[a, b]`, has right derivative `f' x` at every `x ∈ [a, b)`, and
`‖f' x‖ ≤ M e^{α(x - a)}` there, then `‖f x - f a‖ ≤ gronwallBound 0 α M (x - a)` for every
`x ∈ [a, b]`. The bound is `(M / α) (e^{α(x - a)} - 1)` for `α ≠ 0` and `M (x - a)` for
`α = 0`. -/
theorem norm_sub_le_gronwallBound_of_norm_deriv_right_le {f f' : ℝ → E} {a b α M : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hb : ∀ x ∈ Ico a b, ‖f' x‖ ≤ M * Real.exp (α * (x - a))) :
    ∀ x ∈ Icc a b, ‖f x - f a‖ ≤ gronwallBound 0 α M (x - a) := by
  -- the bound `B x = gronwallBound 0 α M (x - a)` vanishes at `a` and has derivative
  -- `α B x + M = M e^{α(x - a)}`
  have hB (x : ℝ) : HasDerivAt (fun y ↦ gronwallBound 0 α M (y - a))
      (M * Real.exp (α * (x - a))) x := by
    convert hasDerivAt_gronwallBound_shift 0 α M x a using 1
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    · rw [gronwallBound_of_K_ne_0 hα]
      field_simp
      ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (hf.sub continuousOn_const)
    (fun x hx ↦ (hf' x hx).sub_const (f a)) (by simp [gronwallBound_x0]) hB hb

/-- If `f` is continuous on `[a, t]`, has right derivative `f' u` at every `u ∈ [a, t)`, and
`‖f' u‖ ≤ M e^{α(u - a)}` there with `α > 0` and `M ≥ 0`, then
`‖f t‖ ≤ (‖f a‖ + M / α) e^{α(t - a)}`. -/
theorem norm_le_mul_exp_of_hasDerivWithinAt {f f' : ℝ → E} {a α M t : ℝ} (hα : 0 < α)
    (hM : 0 ≤ M) (ht : a ≤ t) (hf : ContinuousOn f (Icc a t))
    (hf' : ∀ u ∈ Ico a t, HasDerivWithinAt f (f' u) (Ici u) u)
    (hb : ∀ u ∈ Ico a t, ‖f' u‖ ≤ M * Real.exp (α * (u - a))) :
    ‖f t‖ ≤ (‖f a‖ + M / α) * Real.exp (α * (t - a)) := by
  have h := norm_sub_le_gronwallBound_of_norm_deriv_right_le hf hf' hb t ⟨ht, le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 hα.ne', zero_mul, zero_add] at h
  have he : 1 ≤ Real.exp (α * (t - a)) := Real.one_le_exp (by nlinarith)
  have hMα : 0 ≤ M / α := div_nonneg hM hα.le
  calc ‖f t‖ ≤ ‖f a‖ + ‖f t - f a‖ := norm_le_norm_add_norm_sub' (f t) (f a)
    _ ≤ (‖f a‖ + M / α) * Real.exp (α * (t - a)) := by nlinarith [norm_nonneg (f a)]

/-- A curve on `[a, ∞)` whose velocity decays exponentially stays at bounded distance from its
starting point: if `f` has right derivative `f' x` at every `x ≥ a`, with
`‖f' x‖ ≤ C e^{-γ(x - a)}` and `γ > 0`, then `‖f x - f a‖ ≤ C / γ` for every `x ≥ a`. -/
theorem norm_sub_le_div_of_norm_deriv_right_le_exp_neg {f f' : ℝ → E} {a C γ : ℝ} (hγ : 0 < γ)
    (hf : ContinuousOn f (Ici a)) (hf' : ∀ x ∈ Ici a, HasDerivWithinAt f (f' x) (Ici x) x)
    (hb : ∀ x ∈ Ici a, ‖f' x‖ ≤ C * Real.exp (-(γ * (x - a)))) {x : ℝ} (hx : a ≤ x) :
    ‖f x - f a‖ ≤ C / γ := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb a self_mem_Ici)
  refine (norm_sub_le_gronwallBound_of_norm_deriv_right_le (α := -γ)
    (hf.mono Icc_subset_Ici_self) (fun y hy ↦ hf' y hy.1)
    (fun y hy ↦ by simpa only [neg_mul] using hb y hy.1) x (right_mem_Icc.2 hx)).trans ?_
  simp only [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hγ.ne'), zero_mul, zero_add, div_neg]
  rw [neg_mul, ← mul_neg]
  exact mul_le_of_le_one_right (div_nonneg hC hγ.le)
    (by linarith [Real.exp_pos (-γ * (x - a))])

end TauCeti

/-- Let `f` be `C^n` on `[a, ∞)` and let its `n`th derivative within `[a, ∞)` have norm at most
`M e^{α(t - a)}` there, with `α > 0`. Then for every `k ≤ n` the `k`th derivative has norm at
most `C e^{α(t - a)}` on `[a, ∞)` for some constant `C`. -/
theorem ContDiffOn.exists_norm_iteratedDerivWithin_le_mul_exp {f : ℝ → E} {a α M : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Ici a)) (hα : 0 < α)
    (hb : ∀ t ∈ Ici a, ‖iteratedDerivWithin n f (Ici a) t‖ ≤ M * Real.exp (α * (t - a)))
    {k : ℕ} (hk : k ≤ n) :
    ∃ C, ∀ t ∈ Ici a, ‖iteratedDerivWithin k f (Ici a) t‖ ≤ C * Real.exp (α * (t - a)) := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨M, hb⟩
  | of_succ k hk ih =>
    obtain ⟨C, hC⟩ := ih
    have hC₀ : 0 ≤ C := by
      simpa using (norm_nonneg _).trans (hC a self_mem_Ici)
    have hd := hf.differentiableOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Ici a)
    refine ⟨‖iteratedDerivWithin k f (Ici a) a‖ + C / α, fun t (ht : a ≤ t) ↦
      TauCeti.norm_le_mul_exp_of_hasDerivWithinAt hα hC₀ ht
        (hd.continuousOn.mono Icc_subset_Ici_self) (fun u hu ↦ ?_) fun u hu ↦ hC u hu.1⟩
    rw [iteratedDerivWithin_succ]
    exact ((hd u hu.1).hasDerivWithinAt).mono (Ici_subset_Ici.2 hu.1)
