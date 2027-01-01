/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialRK2
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The global error of the second-order exponential Runge–Kutta method

For the semilinear equation `x' = A(t) x + b(t) F(t, x)` with evolution family `U` and real weight
`b`, this file bounds the global error of the second-order exponential Runge–Kutta method
`TauCeti.ExponentialIntegrators.expRK2Step` on an arbitrary mesh with steps at most `hmax`. The
bound is of order `hmax ^ 2`, and its constants depend on the growth bound `(M, ω)` of `U` and not
on the size of its generator.

## Main results

* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_oneStepSeq_expRK2Increment_le`: under
  a growth bound `(M, ω)` with `ω ≥ 0` and an integrable weight bounded by `B`, if
  `F` is `L`-Lipschitz in the state, and `g r = F r (x r)` is `M₂`-Lipschitz along the mild
  solution `x` with an `M₃`-Lipschitz derivative, then on every mesh from `a` with steps in
  `[0, hmax]` the global error at `t_n` is at most
  `e^((ω + C) (t_n - a)) (M ‖e₀‖ + D hmax² (t_n - a))`, where `e₀` is the initial error,
  `C = B M L (1 + M e^(ω hmax) (1 + B hmax L)) / 2` and
  `D = B M (M₃ / 12 + L B M M₂ e^(ω hmax) / 4)`.

For `U t s = 1` and `b = 1` these constants are `C = L (1 + hmax L / 2)` and
`D = M₃ / 12 + L M₂ / 4`, those of Heun's method.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, Theorem 2.17 for the second order of the method of Example 2.18, the family (2.39) with
  `c₂ = 1`. There the linear part is a constant generator of an analytic semigroup, and the
  constant of the bound is not specified. Here a growth bound of the evolution family replaces the
  parabolic assumptions, the steps vary, and the constants are explicit.
-/

public section

open Set MeasureTheory
open scoped NNReal

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E}

namespace IsMildSolutionOn

variable {x g' : ℝ → E} {a c M ω B hmax : ℝ} {L M₂ M₃ : ℝ≥0}

/-- **The global error of the second-order exponential Runge–Kutta method.** Let `U` be an
evolution family with growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with
`|b| ≤ B` on `[a, c]`, and let `F r` be `L`-Lipschitz for `r ∈ [a, c]`. Let `x` be a mild solution
on `[a, c]` along which `g r = F r (x r)` is `M₂`-Lipschitz and has a derivative `g' r` within
`[a, c]` at every `r ∈ [a, c]`, with `g'` `M₃`-Lipschitz on `[a, c]`. On every mesh with first node
`a`, steps `0 ≤ h k ≤ hmax` for `k < N` and last node `t_N ≤ c`, the method started at `y₀`
satisfies, for `n ≤ N`,
`‖x t_n - Y n‖ ≤ exp ((ω + C) (t_n - a)) (M ‖x a - y₀‖ + D hmax² (t_n - a))`, where
`C = B M L (1 + M e^(ω hmax) (1 + B hmax L)) / 2` and
`D = B M (M₃ / 12 + L B M M₂ e^(ω hmax) / 4)`.
The constants depend on the growth bound of `U` and not on the size of its generator. -/
theorem norm_sub_oneStepSeq_expRK2Increment_le
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    (y₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - oneStepSeq (expRK2Increment U b F) a h y₀ n‖ ≤
      Real.exp ((ω + B * M * L * (1 + M * Real.exp (ω * hmax) * (1 + B * hmax * L)) / 2) *
          (meshNode a h n - a)) *
        (M * ‖x a - y₀‖ + B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4) *
          hmax ^ 2 * (meshNode a h n - a)) := by
  rcases n.eq_zero_or_pos with rfl | hpos
  · simpa [hU.apply_self_apply] using hgb.norm_apply_le (le_refl a) (x a - y₀)
  have hh0 : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  have hmem : ∀ k ≤ N, meshNode a h k ∈ Icc a c := fun k hk ↦ meshNode_mem_Icc hh0 hN hk
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (hmem n hn))
  have hM := hgb.nonneg
  have hhmax : 0 ≤ hmax := (hh 0 (hpos.trans_le hn)).1.trans (hh 0 (hpos.trans_le hn)).2
  have key := hU.norm_le_exp_mul_of_norm_apply_sub_le hgb hω
    ((monotoneOn_meshNode (t₀ := a) hh0).mono (Iic_subset_Iic.2 hn))
    (e := fun k ↦ x (meshNode a h k) - oneStepSeq (expRK2Increment U b F) a h y₀ k)
    (K := B * M * L * (1 + M * Real.exp (ω * hmax) * (1 + B * hmax * L)) / 2)
    (D := B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4) * hmax ^ 2)
    (by positivity) (by positivity) fun k m hkm hmn ↦ by
      have hkN : k < N := hkm.trans_le (hmn.trans hn)
      have hmk := hmem (k + 1) hkN
      have hkT := monotoneOn_meshNode (t₀ := a) hh0 (mem_Iic.2 hkN) (mem_Iic.2 (hmn.trans hn)) hkm
      rw [meshNode_succ] at hmk hkT
      rw [hU.oneStepSeq_expRK2Increment_succ, meshNode_succ, add_sub_cancel_left]
      exact norm_apply_sub_expRK2Step_sub_le hU hgb hω hx hb hB hg hg' hM₃ (hmem k hkN.le).1
        (hh k hkN).1 (hh k hkN).2 hmk.2 hkT ((hF _ (hmem k hkN.le)).norm_sub_le _ _) (hF _ hmk)
  simpa only [meshNode_zero, oneStepSeq_zero] using key

/-- For `U t s = 1` and `b = 1` the method is Heun's method, and the bound has the constants
`L (1 + hmax L / 2)` and `M₃ / 12 + L M₂ / 4` of Heun's method. -/
example (hx : IsMildSolutionOn (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F x a c)
    (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c) (y₀ : E) :
    ‖x (meshNode a h N) - oneStepSeq (ButcherTableau.heun.increment F) a h y₀ N‖ ≤
      Real.exp (L * (1 + hmax * L / 2) * (meshNode a h N - a)) *
        (‖x a - y₀‖ + (M₃ / 12 + L * M₂ / 4) * hmax ^ 2 * (meshNode a h N - a)) := by
  have := hx.completeSpace
  have key := hx.norm_sub_oneStepSeq_expRK2Increment_le isEvolutionFamily_one hasGrowthBound_one
    le_rfl intervalIntegrable_const (B := 1) (by simp) hF hg hg' hM₃ hh hN y₀ le_rfl
  rw [oneStepSeq_expRK2Increment_one] at key
  refine key.trans_eq ?_
  simp only [zero_mul, Real.exp_zero]
  ring_nf

/-- For `x' = A(t) x + t²` on `ℝ`, started at the exact value at time `0`, the error at the last
node is at most `hmax² t_N / 6` for every evolution family with growth bound `(1, 0)`, for
instance for `A = -K` with any `K ≥ 0`: the stiffness `K` does not enter. -/
example {U : ℝ → ℝ → ℝ →L[ℝ] ℝ} {x : ℝ → ℝ} (hU : IsEvolutionFamily U)
    (hgb : HasGrowthBound U 1 0) (hx : IsMildSolutionOn U (fun _ ↦ 1) (fun t _ ↦ t ^ 2) x 0 c)
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode 0 h N ≤ c) :
    ‖x (meshNode 0 h N) -
        oneStepSeq (expRK2Increment U (fun _ ↦ 1) fun t _ ↦ t ^ 2) 0 h (x 0) N‖ ≤
      hmax ^ 2 * meshNode 0 h N / 6 := by
  obtain ⟨M₂, hg⟩ := (contDiff_id.pow 2 : ContDiff ℝ 1 fun r : ℝ ↦ r ^ 2).contDiffOn
    |>.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 c) isCompact_Icc
  have hM₃ : LipschitzOnWith 2 (fun r : ℝ ↦ 2 * r) (Icc 0 c) :=
    (LipschitzWith.of_dist_le_mul fun r s ↦ by simp).lipschitzOnWith
  refine (hx.norm_sub_oneStepSeq_expRK2Increment_le hU hgb le_rfl intervalIntegrable_const
    (B := 1) (by simp) (L := 0) (fun _ _ ↦ LipschitzWith.const _) hg
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt) hM₃ hh hN (x 0)
    le_rfl).trans_eq ?_
  simp only [sub_self, norm_zero, NNReal.coe_zero, NNReal.coe_ofNat, sub_zero, mul_zero, zero_mul,
    zero_div, add_zero, Real.exp_zero]
  ring

end IsMildSolutionOn

end TauCeti.ExponentialIntegrators
