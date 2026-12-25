/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialRK2
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Global error of the second-order exponential Runge–Kutta method

This file proves the global second-order convergence bound for the exponential Runge–Kutta method
defined in `TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialRK2`.

For a mild solution `x` on `[a, c]` of the semilinear equation with evolution family `U`, integrable
weight `b` bounded by `B`, and nonlinearity `F` that is `L`-Lipschitz in the state on `[a, c]`,
assume that `U` satisfies the growth bound `(M, ω)` with `ω ≥ 0` and that `g r = F r (x r)` is
`M₂`-Lipschitz on `[a, c]` with a derivative `g'` within `[a, c]` that is `M₃`-Lipschitz on
`[a, c]`. On every mesh starting at `a` with steps `0 ≤ h k ≤ hmax` for `k < N` and last node
`t_N ≤ c`, the error at node `t_n` (`n ≤ N`) satisfies

`‖x t_n - oneStepSeq (expRK2Increment U b F) a h y₀ n‖ ≤`
`  exp ((ω + C) (t_n - a)) * (M * ‖x a - y₀‖ + D * hmax² * (t_n - a))`

with explicit constants

* `C = B M L (1 + M exp (ω hmax) (1 + B hmax L)) / 2`,
* `D = B M (M₃ / 12 + L B M M₂ exp (ω hmax) / 4)`,

depending on `U` only through its growth bound `(M, ω)` and never through the norm of a generator.

## Main results

* `TauCeti.ExponentialIntegrators.IsEvolutionFamily.expEulerStep_sub` and
  `TauCeti.ExponentialIntegrators.IsEvolutionFamily.norm_expEulerStep_sub_le`: difference identity
  and Lipschitz stability bound `M exp (ω h) (1 + B h L)` for the exponential Euler predictor step.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_oneStepSeq_expRK2Increment_le`: global
  `O(hmax²)` error bound for the second-order exponential Runge–Kutta method on variable meshes.
* `TauCeti.ExponentialIntegrators.IsMildSolutionOn.norm_sub_oneStepSeq_heun_le`:
  specialization to `U = 1`, `b = 1` recovering Heun's constants `L (1 + hmax L / 2)` and
  `M₃ / 12 + L M₂ / 4`.

## References

* M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010),
  209–286, Theorem 2.17 and Example 2.18, family (2.39) with `c₂ = 1`.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped NNReal

noncomputable section

namespace TauCeti.ExponentialIntegrators

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E}

/-! ### Stability of the exponential Euler predictor -/

/-- The difference between two exponential Euler steps from states `w` and `u` over `[t, t + h]`
is the propagated initial difference plus the variation-of-constants integral of `F t w - F t u`. -/
theorem IsEvolutionFamily.expEulerStep_sub (hU : IsEvolutionFamily U) {t h : ℝ}
    (hb : IntervalIntegrable b volume t (t + h)) (hh : 0 ≤ h) (w u : E) :
    expEulerStep U b F t w h - expEulerStep U b F t u h =
      U (t + h) t (w - u) + ∫ r in t..t + h, b r • U (t + h) r (F t w - F t u) := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  simp_rw [map_sub, smul_sub]
  rw [integral_sub (hU.intervalIntegrable_smul_apply_const hb hth (F t w))
      (hU.intervalIntegrable_smul_apply_const hb hth (F t u)), expEulerStep_def, expEulerStep_def]
  abel

/-- **Lipschitz stability of the exponential Euler step.** Under a growth bound `(M, ω)` with
`ω ≥ 0`, an integrable weight bounded by `B` on `[t, t + h]`, and `F t` `L`-Lipschitz, one
exponential Euler step of length `h ≥ 0` amplifies state differences by at most
`M exp (ω h) (1 + B h L)`. -/
theorem IsEvolutionFamily.norm_expEulerStep_sub_le {M ω B : ℝ} {L : ℝ≥0}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω) {t h : ℝ}
    (hb : IntervalIntegrable b volume t (t + h)) (hB : ∀ r ∈ Icc t (t + h), |b r| ≤ B)
    (hF : LipschitzWith L (F t)) (hh : 0 ≤ h) (w u : E) :
    ‖expEulerStep U b F t w h - expEulerStep U b F t u h‖ ≤
      M * Real.exp (ω * h) * (1 + B * h * L) * ‖w - u‖ := by
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  rw [hU.expEulerStep_sub hb hh w u]
  have h₁ : ‖U (t + h) t (w - u)‖ ≤ M * Real.exp (ω * h) * ‖w - u‖ := by
    simpa only [add_sub_cancel_left] using hgb.norm_apply_le hth (w - u)
  have h₂ : ‖∫ r in t..t + h, b r • U (t + h) r (F t w - F t u)‖ ≤
      B * M * Real.exp (ω * h) * (h * (L * ‖w - u‖)) := by
    refine (hgb.norm_integral_smul_apply_le hω hth le_rfl hB
      (fun _ _ ↦ hF.norm_sub_le w u) intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-! ### Global error of the second-order exponential Runge–Kutta method -/

namespace IsMildSolutionOn

variable {x : ℝ → E} {a c t h : ℝ}

/-- The variation-of-constants integrand in the one-step error identity `sub_expRK2Step_eq` is
interval integrable on every step `[t, t + h] ⊆ [a, c]`. -/
private theorem intervalIntegrable_expRK2_integrand (hU : IsEvolutionFamily U)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c) (hat : a ≤ t)
    (hh : 0 ≤ h) (hc : t + h ≤ c) (u : E) :
    IntervalIntegrable (fun r ↦ b r • U (t + h) r (F r (x r) - F t u -
      ((r - t) / h) • (F (t + h) (expEulerStep U b F t u h) - F t u))) volume t (t + h) := by
  have hdiv : IntervalIntegrable (fun r ↦ b r • U (t + h) r
      (((r - t) / h) • (F (t + h) (expEulerStep U b F t u h) - F t u))) volume t (t + h) := by
    simpa only [map_smul, smul_smul] using hU.intervalIntegrable_smul_apply_frozen
      (b := fun r ↦ b r * ((r - t) / h)) (hb.mul_continuousOn (by fun_prop)) hat hh hc _
  simpa only [map_sub, smul_sub] using
    (hx.intervalIntegrable_smul_apply_sub hU hb hat hh hc u).sub hdiv

/-- Pointwise norm bound on the vector inside the one-step error integral of the second-order
exponential Runge–Kutta method, decomposed into interpolation residual, predictor defect, start
state difference, and predictor state difference. -/
private theorem norm_expRK2_integrand_le {L M₃ : ℝ≥0} {g' : ℝ → E}
    (hFt : LipschitzWith L (F t)) (hFth : LipschitzWith L (F (t + h)))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c)) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c)
    (u : E) {r : ℝ} (hr : r ∈ Icc t (t + h)) :
    ‖F r (x r) - F t u - ((r - t) / h) • (F (t + h) (expEulerStep U b F t u h) - F t u)‖ ≤
      M₃ * (r - t) * (t + h - r) / 2 +
        (r - t) / h * (L * ‖x (t + h) - expEulerStep U b F t (x t) h‖) +
        (1 - (r - t) / h) * (L * ‖x t - u‖) +
        (r - t) / h * (L * ‖expEulerStep U b F t (x t) h - expEulerStep U b F t u h‖) := by
  rcases hr with ⟨hrt, hrth⟩
  have hq0 : 0 ≤ (r - t) / h := div_nonneg (sub_nonneg.2 hrt) hh
  have hq1 : 0 ≤ 1 - (r - t) / h := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) hh)
  have hinterp := norm_sub_sub_div_smul_sub_le_of_lipschitzOnWith hg' hM₃ hat
    (sub_nonneg.2 hrt) (by linarith : r - t ≤ h) hc
  rw [add_sub_cancel] at hinterp
  set vx := expEulerStep U b F t (x t) h
  set vu := expEulerStep U b F t u h
  have heq : F r (x r) - F t u - ((r - t) / h) • (F (t + h) vu - F t u) =
      (F r (x r) - F t (x t) - ((r - t) / h) • (F (t + h) (x (t + h)) - F t (x t))) +
        ((r - t) / h) • (F (t + h) (x (t + h)) - F (t + h) vx) +
        (1 - (r - t) / h) • (F t (x t) - F t u) +
        ((r - t) / h) • (F (t + h) vx - F (t + h) vu) := by
    module
  rw [heq]
  have hb₂ : ‖((r - t) / h) • (F (t + h) (x (t + h)) - F (t + h) vx)‖ ≤
      (r - t) / h * (L * ‖x (t + h) - vx‖) := by
    rw [norm_smul, Real.norm_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left (hFth.norm_sub_le _ _) hq0
  have hb₃ : ‖(1 - (r - t) / h) • (F t (x t) - F t u)‖ ≤ (1 - (r - t) / h) * (L * ‖x t - u‖) := by
    rw [norm_smul, Real.norm_of_nonneg hq1]
    exact mul_le_mul_of_nonneg_left (hFt.norm_sub_le _ _) hq1
  have hb₄ : ‖((r - t) / h) • (F (t + h) vx - F (t + h) vu)‖ ≤
      (r - t) / h * (L * ‖vx - vu‖) := by
    rw [norm_smul, Real.norm_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left (hFth.norm_sub_le _ _) hq0
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hinterp.trans_eq (by ring)) hb₂)) hb₃)) hb₄)

/-- Closed-form integral of the scalar majorant on a positive step `[t, t + h]`. -/
private theorem integral_expRK2_majorant {m d₁ d₂ d₃ : ℝ} (hh : h ≠ 0) :
    ∫ r in t..t + h,
      (m * (r - t) * (t + h - r) / 2 +
        (r - t) / h * d₁ + (1 - (r - t) / h) * d₂ + (r - t) / h * d₃) =
      m * h ^ 3 / 12 + (d₁ + d₂ + d₃) * h / 2 := by
  have hpoly : ∀ r, m * (r - t) * (t + h - r) / 2 +
      (r - t) / h * d₁ + (1 - (r - t) / h) * d₂ + (r - t) / h * d₃ =
      m / 2 * ((r - t) * (t + h - r)) + ((d₁ + d₃ - d₂) / h * (r - t) + d₂) :=
    fun r ↦ by ring
  simp_rw [hpoly]
  rw [integral_add
      ((by fun_prop : Continuous fun r : ℝ ↦ m / 2 * ((r - t) * (t + h - r))).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous fun r : ℝ ↦
        (d₁ + d₃ - d₂) / h * (r - t) + d₂).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sub_mul_sub, integral_mul_sub_add,
    add_sub_cancel_left]
  field_simp [hh]
  ring

/-- Propagated local error of one second-order exponential Runge–Kutta step from an arbitrary
state `u`, mapped forward to a later time `T ≥ t + h`. -/
private theorem norm_apply_sub_expRK2Step_sub_le {M ω B T : ℝ} {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hFt : LipschitzWith L (F t))
    (hFth : LipschitzWith L (F (t + h))) (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c)) (hat : a ≤ t) (hh : 0 ≤ h) (hc : t + h ≤ c)
    (htT : t + h ≤ T) (u : E) :
    ‖U T (t + h) (x (t + h) - expRK2Step U b F t u h - U (t + h) t (x t - u))‖ ≤
      Real.exp (ω * (T - t)) *
        (B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * h) / 4) * h ^ 3 +
          B * M * L * (1 + M * Real.exp (ω * h) * (1 + B * h * L)) / 2 * ‖x t - u‖ * h) := by
  have := hx.completeSpace
  rcases hh.eq_or_lt with rfl | hpos
  · simp [hU.expRK2Step_zero, hU.apply_self_apply]
  have hth : t ≤ t + h := le_add_of_nonneg_right hh
  have hIcc : Icc t (t + h) ⊆ Icc a c := Icc_subset_Icc hat hc
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t (hIcc ⟨le_rfl, hth⟩))
  have hM := hgb.nonneg
  have hb_step : IntervalIntegrable b volume t (t + h) :=
    hb.mono_set (by rw [uIcc_of_le (hat.trans (hth.trans hc)), uIcc_of_le hth]; exact hIcc)
  have hdef : ‖x (t + h) - expEulerStep U b F t (x t) h‖ ≤
      B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2 := by
    rw [← hU.oneStepDefect_expEulerIncrement]
    exact hx.norm_oneStepDefect_expEulerIncrement_le hU hgb hω hb hB hg hat hh hc
  have hdiff : ‖expEulerStep U b F t (x t) h - expEulerStep U b F t u h‖ ≤
      M * Real.exp (ω * h) * (1 + B * h * L) * ‖x t - u‖ :=
    hU.norm_expEulerStep_sub_le hgb hω hb_step (fun r hr ↦ hB r (hIcc hr)) hFt hh (x t) u
  rw [hx.sub_expRK2Step_eq hU hb hat hh hc u, add_sub_cancel_left,
    hU.apply_integral_smul_apply hth htT (intervalIntegrable_expRK2_integrand hU hx hb hat hh hc u)]
  refine (hgb.norm_integral_smul_apply_le hω hth htT (fun r hr ↦ hB r (hIcc hr))
    (fun r hr ↦ norm_expRK2_integrand_le hFt hFth hg' hM₃ hat hh hc u hr)
    ((by fun_prop : Continuous fun r : ℝ ↦ _).intervalIntegrable _ _)).trans ?_
  rw [integral_expRK2_majorant hpos.ne']
  calc B * M * Real.exp (ω * (T - t)) * (M₃ * h ^ 3 / 12 +
        (L * ‖x (t + h) - expEulerStep U b F t (x t) h‖ + L * ‖x t - u‖ +
          L * ‖expEulerStep U b F t (x t) h - expEulerStep U b F t u h‖) * h / 2)
      ≤ B * M * Real.exp (ω * (T - t)) * (M₃ * h ^ 3 / 12 +
          (L * (B * M * M₂ * Real.exp (ω * h) * h ^ 2 / 2) + L * ‖x t - u‖ +
            L * (M * Real.exp (ω * h) * (1 + B * h * L) * ‖x t - u‖)) * h / 2) := by gcongr
    _ = _ := by ring

/-- Unrolled global error bound along the mesh before absorbing the exponential weight `ω`. -/
private theorem norm_sub_le_sum {M ω B : ℝ} {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k) (hN : meshNode a h N ≤ c) {Y : ℕ → E}
    (hY : ∀ k < N, Y (k + 1) = expRK2Step U b F (meshNode a h k) (Y k) (h k))
    {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - Y n‖ ≤
      M * Real.exp (ω * (meshNode a h n - a)) * ‖x a - Y 0‖ +
        ∑ k ∈ Finset.range n, Real.exp (ω * (meshNode a h n - meshNode a h k)) *
          (B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * h k) / 4) * h k ^ 3 +
            B * M * L * (1 + M * Real.exp (ω * h k) * (1 + B * h k * L)) / 2 *
              ‖x (meshNode a h k) - Y k‖ * h k) := by
  have hmem : ∀ k ≤ N, meshNode a h k ∈ Icc a c := fun k hk ↦ meshNode_mem_Icc hh hN hk
  rw [hU.eq_apply_add_sum ((monotoneOn_meshNode hh).mono (Iic_subset_Iic.2 hn))
    (fun k ↦ x (meshNode a h k) - Y k), meshNode_zero]
  refine (norm_add_le _ _).trans (add_le_add (hgb.norm_apply_le (hmem n hn).left _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)))
  have hkn : k < n := Finset.mem_range.1 hk
  have hkN : k < N := hkn.trans_le hn
  have hmem_k := hmem k hkN.le
  have hmem_succ := hmem (k + 1) hkN
  have hck : meshNode a h k + h k ≤ c := by simpa only [meshNode_succ] using hmem_succ.right
  have htn : meshNode a h k + h k ≤ meshNode a h n := by
    simpa only [meshNode_succ] using monotoneOn_meshNode hh (mem_Iic.2 hkN) (mem_Iic.2 hn) hkn
  have hFsucc : LipschitzWith L (F (meshNode a h k + h k)) := by
    simpa only [meshNode_succ] using hF _ hmem_succ
  rw [hY k hkN, meshNode_succ]
  exact norm_apply_sub_expRK2Step_sub_le hU hgb hω hx hb hB (hF _ hmem_k) hFsucc hg hg' hM₃
    hmem_k.left (hh k hkN) hck htn (Y k)

/-- Bounding one weighted summand of the unrolled error by its maximum-step counterpart. -/
private theorem exp_neg_mul_step_term_le {M ω B hmax hj tj tk a e : ℝ} {L M₂ M₃ : ℝ≥0}
    (hM : 0 ≤ M) (hω : 0 ≤ ω) (hB : 0 ≤ B) (hj0 : 0 ≤ hj) (hjmax : hj ≤ hmax)
    (hatj : a ≤ tj) (he : 0 ≤ e) :
    Real.exp (-(ω * (tk - a))) * (Real.exp (ω * (tk - tj)) *
      (B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hj) / 4) * hj ^ 3 +
        B * M * L * (1 + M * Real.exp (ω * hj) * (1 + B * hj * L)) / 2 * e * hj)) ≤
      B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4) * hmax ^ 2 * hj +
        B * M * L * (1 + M * Real.exp (ω * hmax) * (1 + B * hmax * L)) / 2 *
          (hj * (Real.exp (-(ω * (tj - a))) * e)) := by
  have hexp : Real.exp (-(ω * (tk - a))) * Real.exp (ω * (tk - tj)) =
      Real.exp (-(ω * (tj - a))) := by
    rw [← Real.exp_add]; ring_nf
  have hexp1 : Real.exp (-(ω * (tj - a))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω (sub_nonneg.2 hatj)))
  have hcube : hj ^ 3 ≤ hmax ^ 2 * hj := by
    rw [show hj ^ 3 = hj ^ 2 * hj by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj0 hjmax 2) hj0
  calc Real.exp (-(ω * (tk - a))) * (Real.exp (ω * (tk - tj)) *
        (B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hj) / 4) * hj ^ 3 +
          B * M * L * (1 + M * Real.exp (ω * hj) * (1 + B * hj * L)) / 2 * e * hj))
      = Real.exp (-(ω * (tj - a))) *
          (B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hj) / 4) * hj ^ 3) +
        B * M * L * (1 + M * Real.exp (ω * hj) * (1 + B * hj * L)) / 2 *
          (hj * (Real.exp (-(ω * (tj - a))) * e)) := by
        rw [← mul_assoc, hexp]; ring
    _ ≤ 1 * (B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4) * (hmax ^ 2 * hj)) +
        B * M * L * (1 + M * Real.exp (ω * hmax) * (1 + B * hmax * L)) / 2 *
          (hj * (Real.exp (-(ω * (tj - a))) * e)) := by gcongr
    _ = _ := by ring

/-- Weighted errors `η k = exp (-ω (t_k - a)) ‖x t_k - Y k‖` satisfy a discrete Grönwall sum
inequality with maximum-step constants `C` and `D`. -/
private theorem exp_neg_mul_norm_sub_le {M ω B hmax : ℝ} {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
    (hU : IsEvolutionFamily U) (hgb : HasGrowthBound U M ω) (hω : 0 ≤ ω)
    (hx : IsMildSolutionOn U b F x a c) (hb : IntervalIntegrable b volume a c)
    (hB : ∀ r ∈ Icc a c, |b r| ≤ B) (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    {Y : ℕ → E} (hY : ∀ k < N, Y (k + 1) = expRK2Step U b F (meshNode a h k) (Y k) (h k))
    {k : ℕ} (hk : k ≤ N) :
    Real.exp (-(ω * (meshNode a h k - a))) * ‖x (meshNode a h k) - Y k‖ ≤
      M * ‖x a - Y 0‖ +
        ∑ j ∈ Finset.range k,
          B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4) * hmax ^ 2 * h j +
        B * M * L * (1 + M * Real.exp (ω * hmax) * (1 + B * hmax * L)) / 2 *
          ∑ j ∈ Finset.range k,
            h j * (Real.exp (-(ω * (meshNode a h j - a))) * ‖x (meshNode a h j) - Y j‖) := by
  have hh0 : ∀ j < N, 0 ≤ h j := fun j hj ↦ (hh j hj).left
  have hB0 : 0 ≤ B := (abs_nonneg _).trans
    (hB a ⟨le_rfl, (self_le_meshNode hh0 le_rfl).trans hN⟩)
  refine (mul_le_mul_of_nonneg_left
    (norm_sub_le_sum hU hgb hω hx hb hB hF hg hg' hM₃ hh0 hN hY hk)
    (Real.exp_pos _).le).trans ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  gcongr ?_ + ∑ j ∈ Finset.range k, ?_ with j hj
  · exact le_of_eq (by rw [Real.exp_neg]; field_simp)
  · have hjN : j < N := (Finset.mem_range.1 hj).trans_le hk
    exact exp_neg_mul_step_term_le hgb.nonneg hω hB0 (hh j hjN).left (hh j hjN).right
      (self_le_meshNode hh0 hjN.le) (norm_nonneg _)

/-- **The global error of the second-order exponential Runge–Kutta method.** Let `U` be an
evolution family with growth bound `(M, ω)`, `ω ≥ 0`, let the weight `b` be integrable with
`|b| ≤ B` on `[a, c]`, let `F r` be `L`-Lipschitz for `r ∈ [a, c]`, and let `x` be a mild solution
on `[a, c]` along which `g r = F r (x r)` is `M₂`-Lipschitz and has an `M₃`-Lipschitz derivative
`g'` within `[a, c]`. On every mesh with first node `a`, steps `0 ≤ h k ≤ hmax` for `k < N` and
last node `t_N ≤ c`, the iterates started at `y₀` satisfy, for `n ≤ N`,
`‖x t_n - Y n‖ ≤ exp ((ω + C) (t_n - a)) * (M ‖x a - y₀‖ + D hmax² (t_n - a))`, where
`C = B M L (1 + M exp (ω hmax) (1 + B hmax L)) / 2` and
`D = B M (M₃ / 12 + L B M M₂ exp (ω hmax) / 4)`. -/
theorem norm_sub_oneStepSeq_expRK2Increment_le {M ω B hmax : ℝ} {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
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
        (M * ‖x a - y₀‖ +
          B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4) * hmax ^ 2 *
            (meshNode a h n - a)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [meshNode_zero, oneStepSeq_zero, sub_self, mul_zero, Real.exp_zero, one_mul, add_zero]
    simpa only [hU.apply_self_apply, sub_self, mul_zero, Real.exp_zero, mul_one] using
      hgb.norm_apply_le (le_refl a) (x a - y₀)
  set Y := oneStepSeq (expRK2Increment U b F) a h y₀
  have hY : ∀ k < N, Y (k + 1) = expRK2Step U b F (meshNode a h k) (Y k) (h k) :=
    fun k _ ↦ hU.oneStepSeq_expRK2Increment_succ a h y₀ k
  have hh0 : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).left
  have hhmax : 0 ≤ hmax := (hh 0 (hn_pos.trans_le hn)).left.trans (hh 0 (hn_pos.trans_le hn)).right
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, (self_le_meshNode hh0 le_rfl).trans hN⟩)
  have hM := hgb.nonneg
  set C := B * M * L * (1 + M * Real.exp (ω * hmax) * (1 + B * hmax * L)) / 2
  set D := B * M * (M₃ / 12 + L * B * M * M₂ * Real.exp (ω * hmax) / 4)
  have hD : ∀ j < N, 0 ≤ D * hmax ^ 2 * h j := fun j hj ↦ mul_nonneg (by positivity) (hh0 j hj)
  have hgron := le_mul_exp_of_le_add_mul_sum
    (η := fun k ↦ Real.exp (-(ω * (meshNode a h k - a))) * ‖x (meshNode a h k) - Y k‖)
    (C := M * ‖x a - y₀‖ + ∑ j ∈ Finset.range n, D * hmax ^ 2 * h j)
    (add_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦
      hD j ((Finset.mem_range.1 hj).trans_le hn)))
    (by positivity : 0 ≤ C) (fun k hk ↦ hh0 k (hk.trans_le hn)) fun k hk ↦ by
      refine (exp_neg_mul_norm_sub_le hU hgb hω hx hb hB hF hg hg' hM₃ hh hN hY
        (hk.trans hn)).trans ?_
      rw [show Y 0 = y₀ from oneStepSeq_zero _ a h y₀]
      exact add_le_add_left (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 hk) fun j hj _ ↦ hD j ((Finset.mem_range.1 hj).trans_le hn))
        _) _
  rw [← Finset.mul_sum, ← meshNode_sub_self a h n, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hgron
  exact hgron.trans_eq (by rw [add_mul ω, Real.exp_add]; ring)

/-- For the trivial family `U t s = 1` and weight `b = 1`, the global error bound specializes via
`oneStepSeq_expRK2Increment_one` to Heun's method with stability constant `L (1 + hmax L / 2)`
and defect constant `M₃ / 12 + L M₂ / 4`. -/
theorem norm_sub_oneStepSeq_heun_le {hmax : ℝ} {L M₂ M₃ : ℝ≥0} {g' : ℝ → E}
    (hx : IsMildSolutionOn (fun _ _ ↦ (1 : E →L[ℝ] E)) (fun _ ↦ 1) F x a c)
    (hF : ∀ r ∈ Icc a c, LipschitzWith L (F r))
    (hg : LipschitzOnWith M₂ (fun r ↦ F r (x r)) (Icc a c))
    (hg' : ∀ r ∈ Icc a c, HasDerivWithinAt (fun r ↦ F r (x r)) (g' r) (Icc a c) r)
    (hM₃ : LipschitzOnWith M₃ g' (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    (y₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - oneStepSeq (ButcherTableau.heun.increment F) a h y₀ n‖ ≤
      Real.exp (L * (1 + hmax * L / 2) * (meshNode a h n - a)) *
        (‖x a - y₀‖ + (M₃ / 12 + L * M₂ / 4) * hmax ^ 2 * (meshNode a h n - a)) := by
  have := hx.completeSpace
  have hbound := hx.norm_sub_oneStepSeq_expRK2Increment_le (B := 1) isEvolutionFamily_one
    hasGrowthBound_one le_rfl intervalIntegrable_const (fun _ _ ↦ by norm_num) hF hg hg' hM₃ hh hN
    y₀ hn
  rw [oneStepSeq_expRK2Increment_one] at hbound
  refine hbound.trans_eq ?_
  simp only [zero_mul, Real.exp_zero, one_mul, mul_one, zero_add]
  congr 1
  congr 1
  ring

end IsMildSolutionOn

end Main

/-! ### Sharpness and necessity of hypotheses -/

section Examples

-- Sharpness of the leading constant `M₃ / 12`: for `U = 1`, `b = 1`, `F t _ = t²`,
-- `x t = t³ / 3` on `[0, 1]` with one step `h = 1` and `y₀ = 0`, both the error and the bound
-- equal `1 / 6` (with `M = 1, ω = 0, B = 1, L = 0, M₂ = 2, M₃ = 2`).
example :
    let F : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let x : ℝ → ℝ := fun t ↦ t ^ 3 / 3
    ‖x (meshNode 0 (fun _ ↦ 1) 1) -
        oneStepSeq (expRK2Increment (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ)) (fun _ ↦ 1) F) 0
          (fun _ ↦ 1) 0 1‖ =
      Real.exp ((0 + 1 * 1 * ((0 : ℝ≥0) : ℝ) *
          (1 + 1 * Real.exp (0 * 1) * (1 + 1 * 1 * ((0 : ℝ≥0) : ℝ))) / 2) *
          (meshNode 0 (fun _ ↦ 1) 1 - 0)) *
        (1 * ‖x 0 - 0‖ +
          1 * 1 * (((2 : ℝ≥0) : ℝ) / 12 +
            ((0 : ℝ≥0) : ℝ) * 1 * 1 * ((2 : ℝ≥0) : ℝ) * Real.exp (0 * 1) / 4) * 1 ^ 2 *
            (meshNode 0 (fun _ ↦ 1) 1 - 0)) := by
  simp only [meshNode_const, Nat.cast_one, one_mul, zero_add,
    isEvolutionFamily_one.oneStepSeq_expRK2Increment_succ, oneStepSeq_zero, meshNode_zero,
    expRK2Step_one]
  norm_num

/-- The decaying scalar family `U t s = exp (-10 (t - s)) • 1` is an evolution family with
negative-rate growth bound `(1, -10)` and mild solution
`x t = ∫ r in 0..t, exp (-10 (t - r)) r²` for `b = 1` and `F t _ = t²` on `[0, 1]`. -/
private theorem neg_omega_family_mild_solution :
    let U : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ Real.exp (-10 * (t - s)) • (1 : ℝ →L[ℝ] ℝ)
    let x : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, Real.exp (-10 * (t - r)) * r ^ 2
    IsEvolutionFamily U ∧ HasGrowthBound U 1 (-10) ∧
      IsMildSolutionOn U (fun _ ↦ 1) (fun t _ ↦ t ^ 2) x 0 1 := by
  intro U x
  have hU_apply : ∀ t s v, U t s v = Real.exp (-10 * (t - s)) * v := fun t s v ↦ by
    simp [U]
  have hU : IsEvolutionFamily U :=
    { apply_self := fun t ↦ by simp [U]
      comp := fun s r t _ _ ↦ by
        ext
        simp only [ContinuousLinearMap.comp_apply, hU_apply, mul_one, ← Real.exp_add]
        congr 1; ring
      continuousOn := fun v ↦ by
        simpa only [hU_apply] using (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Real.exp (-10 * (p.fst - p.snd)) * v).continuousOn }
  have hgb : HasGrowthBound U 1 (-10) := hasGrowthBound_iff.2 fun s t _ ↦ by
    simp only [U, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one, one_mul,
      le_rfl]
  have hx : IsMildSolutionOn U (fun _ ↦ 1) (fun t _ ↦ t ^ 2) x 0 1 := by
    refine isMildSolutionOn_iff.2 ⟨inferInstance, fun s t _ _ _ ↦ ?_⟩
    have hc : ∀ u, Continuous fun r : ℝ ↦ Real.exp (-10 * (u - r)) * r ^ 2 := fun _ ↦ by fun_prop
    refine ⟨by simpa only [one_smul, hU_apply] using (hc t).intervalIntegrable s t, ?_⟩
    simp only [x, one_smul, hU_apply]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals ((hc t).intervalIntegrable 0 s)
        ((hc t).intervalIntegrable s t)]
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ⟨hU, hgb, hx⟩

/-- Quantitative lower bound for the negative-rate counterexample integral:
`exp (-10) / 6 < ∫ r in 0..1, exp (-10 (1 - r)) * (r * (1 - r))`. -/
private theorem exp_neg_ten_quad_integral_gt :
    Real.exp (-10) / 6 < ∫ r in (0 : ℝ)..1, Real.exp (-10 * (1 - r)) * (r * (1 - r)) := by
  have hint_pos : 9 / 4000 * Real.exp (-1) ≤
      ∫ r in (0 : ℝ)..1, Real.exp (-10 * (1 - r)) * (r * (1 - r)) := by
    have hlow : ∀ r ∈ Icc (9 / 10 : ℝ) (19 / 20),
        Real.exp (-1) * (9 / 200) ≤ Real.exp (-10 * (1 - r)) * (r * (1 - r)) := fun r hr ↦
      mul_le_mul (Real.exp_le_exp.2 (by linarith [hr.left])) (by nlinarith [hr.left, hr.right])
        (by norm_num) (Real.exp_pos _).le
    calc 9 / 4000 * Real.exp (-1)
        = ∫ _ in (9 / 10 : ℝ)..(19 / 20), Real.exp (-1) * (9 / 200) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ r in (9 / 10 : ℝ)..(19 / 20), Real.exp (-10 * (1 - r)) * (r * (1 - r)) :=
            intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
              ((by fun_prop : Continuous fun r : ℝ ↦ _).intervalIntegrable _ _) hlow
      _ ≤ ∫ r in (0 : ℝ)..1, Real.exp (-10 * (1 - r)) * (r * (1 - r)) :=
            intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
                mul_nonneg (Real.exp_pos _).le (mul_nonneg hr.left.le (sub_nonneg.2 hr.right)))
              ((by fun_prop : Continuous fun r : ℝ ↦ _).intervalIntegrable _ _)
  have hexp9 : (512 : ℝ) ≤ Real.exp 9 := by
    have hpow := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
      (2 : ℝ) ≤ Real.exp 1) 9
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    exact hpow
  have hstrict : Real.exp (-10) / 6 < 9 / 4000 * Real.exp (-1) := by
    rw [show Real.exp (-1) = Real.exp (-10) * Real.exp 9 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_pos (-10)]
  exact hstrict.trans_le hint_pos

-- Necessity of `0 ≤ ω`: for the decaying scalar family `U t s = exp (-10 (t - s)) • 1`
-- (growth bound `(1, -10)`), `b = 1`, `F t _ = t²`, and `x t = ∫₀ᵗ exp (-10 (t - r)) r² dr` on
-- `[0, 1]`, all hypotheses except `0 ≤ ω` hold (`M = 1, B = 1, L = 0, M₂ = 2, M₃ = 2`), yet at
-- `n = 1` with `h = 1`, `hmax = 1`, `y₀ = 0`, the error strictly exceeds the bound with `ω = -10`.
example :
    let U : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ Real.exp (-10 * (t - s)) • (1 : ℝ →L[ℝ] ℝ)
    let F : ℝ → ℝ → ℝ := fun t _ ↦ t ^ 2
    let x : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, Real.exp (-10 * (t - r)) * r ^ 2
    Real.exp ((-10 + 1 * 1 * ((0 : ℝ≥0) : ℝ) *
        (1 + 1 * Real.exp (-10 * 1) * (1 + 1 * 1 * ((0 : ℝ≥0) : ℝ))) / 2) *
        (meshNode 0 (fun _ ↦ 1) 1 - 0)) *
      (1 * ‖x 0 - 0‖ +
        1 * 1 * (((2 : ℝ≥0) : ℝ) / 12 +
          ((0 : ℝ≥0) : ℝ) * 1 * 1 * ((2 : ℝ≥0) : ℝ) * Real.exp (-10 * 1) / 4) * 1 ^ 2 *
          (meshNode 0 (fun _ ↦ 1) 1 - 0)) <
    ‖x (meshNode 0 (fun _ ↦ 1) 1) -
      oneStepSeq (expRK2Increment U (fun _ ↦ 1) F) 0 (fun _ ↦ 1) 0 1‖ := by
  intro U F x
  obtain ⟨hU, _, hx⟩ := neg_omega_family_mild_solution
  have hsub := hx.sub_expRK2Step_eq hU intervalIntegrable_const le_rfl zero_le_one (by norm_num)
    (0 : ℝ)
  have hsub' : x 1 - expRK2Step U (fun _ ↦ 1) F 0 0 1 =
      -(∫ r in (0 : ℝ)..1, Real.exp (-10 * (1 - r)) * (r * (1 - r))) := by
    rw [← intervalIntegral.integral_neg]
    rw [zero_add, integral_same, sub_self, map_zero, zero_add] at hsub
    refine hsub.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
    simp
    ring
  have hlt := exp_neg_ten_quad_integral_gt
  have hpos : 0 ≤ ∫ r in (0 : ℝ)..1, Real.exp (-10 * (1 - r)) * (r * (1 - r)) :=
    (div_pos (Real.exp_pos (-10)) (by norm_num)).le.trans hlt.le
  rw [meshNode_const, Nat.cast_one, one_mul, zero_add, hU.oneStepSeq_expRK2Increment_succ,
    oneStepSeq_zero, meshNode_zero, hsub', norm_neg, Real.norm_of_nonneg hpos]
  refine lt_of_le_of_lt ?_ hlt
  simp only [sub_zero, x, integral_same, norm_zero]
  norm_num
  linarith

-- Necessity of the state Lipschitz hypothesis `hF`: for `U = 1`, `b = 1`, `F t u = 2 u` and the
-- mild solution `x = 0` (`M₂ = M₃ = 0`), with `y₀ = 1` and `h = 1` the error is `5`, violating
-- the bound with `L = 0` (`1`).
example :
    let F : ℝ → ℝ → ℝ := fun _ u ↦ 2 * u
    Real.exp ((0 + 1 * 1 * ((0 : ℝ≥0) : ℝ) *
        (1 + 1 * Real.exp (0 * 1) * (1 + 1 * 1 * ((0 : ℝ≥0) : ℝ))) / 2) *
        (meshNode 0 (fun _ ↦ 1) 1 - 0)) *
      (1 * ‖(0 : ℝ) - 1‖ +
        1 * 1 * (((0 : ℝ≥0) : ℝ) / 12 +
          ((0 : ℝ≥0) : ℝ) * 1 * 1 * ((0 : ℝ≥0) : ℝ) * Real.exp (0 * 1) / 4) * 1 ^ 2 *
          (meshNode 0 (fun _ ↦ 1) 1 - 0)) <
    ‖(0 : ℝ) -
      oneStepSeq (expRK2Increment (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ)) (fun _ ↦ 1) F) 0
        (fun _ ↦ 1) 1 1‖ := by
  simp only [meshNode_const, Nat.cast_one, one_mul, zero_add,
    isEvolutionFamily_one.oneStepSeq_expRK2Increment_succ, oneStepSeq_zero, meshNode_zero,
    expRK2Step_one]
  norm_num

-- Necessity of the trajectory Lipschitz constant `M₂`: for `U = 1`, `b = 1`,
-- `F t u = u + t - t² / 2` (`L = 1`) and `x t = t² / 2`, we have `g r = F r (x r) = r` so
-- `g' r = 1` (`M₃ = 0`), yet at `y₀ = 0`, `h = 1` the error is `1 / 4`, violating the bound with
-- `M₂ = 0` (`0`).
example :
    let F : ℝ → ℝ → ℝ := fun t u ↦ u + t - t ^ 2 / 2
    let x : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    Real.exp ((0 + 1 * 1 * ((1 : ℝ≥0) : ℝ) *
        (1 + 1 * Real.exp (0 * 1) * (1 + 1 * 1 * ((1 : ℝ≥0) : ℝ))) / 2) *
        (meshNode 0 (fun _ ↦ 1) 1 - 0)) *
      (1 * ‖x 0 - 0‖ +
        1 * 1 * (((0 : ℝ≥0) : ℝ) / 12 +
          ((1 : ℝ≥0) : ℝ) * 1 * 1 * ((0 : ℝ≥0) : ℝ) * Real.exp (0 * 1) / 4) * 1 ^ 2 *
          (meshNode 0 (fun _ ↦ 1) 1 - 0)) <
    ‖x (meshNode 0 (fun _ ↦ 1) 1) -
      oneStepSeq (expRK2Increment (fun _ _ ↦ (1 : ℝ →L[ℝ] ℝ)) (fun _ ↦ 1) F) 0
        (fun _ ↦ 1) 0 1‖ := by
  simp only [meshNode_const, Nat.cast_one, one_mul, zero_add,
    isEvolutionFamily_one.oneStepSeq_expRK2Increment_succ, oneStepSeq_zero, meshNode_zero,
    expRK2Step_one]
  norm_num

end Examples

end TauCeti.ExponentialIntegrators
