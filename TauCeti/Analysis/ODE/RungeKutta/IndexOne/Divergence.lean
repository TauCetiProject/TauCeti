/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.ODE.RungeKutta.IndexOne.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Divergence of the direct approach for `|R(∞)| > 1`

A Runge–Kutta method with `|R(∞)| > 1` does not converge in the algebraic component when it is
applied by the direct approach to a differential-algebraic equation of index one. This file shows it
on the problem `y' = 1`, `0 = z - e^y` with `y 0 = 0`, `z 0 = 1`, whose solution is `y t = t`,
`z t = e^t`.

On this problem the stage equations have exactly one solution, and for `∑ i, b i = 1` the
`y`-component is exact. The `z`-component satisfies the recursion `daeTestZ`, and its error obeys
`e (n + 1) = R(∞) e n + e^(n h) d(h)`, with the one-step defect
`d(h) = ∑ i, (bᵀ A⁻¹) i e^(h (A 𝟙) i) + R(∞) - e^h`. Hence
`e n (e^h - R(∞)) = d(h) (e^(n h) - R(∞)^n)`. The defect is an analytic function of `h`. Unless it
is identically zero, in which case the method is exact on this problem, it is at least a multiple of
a power of `h` near `0`, and the factor `R(∞)^n` dominates this power.

## Main definitions

* `TauCeti.ButcherTableau.daeTestZ`: the `z`-values of the direct approach on the test problem.
* `TauCeti.ButcherTableau.daeTestDefect`: the one-step defect `d(h)`.

## Main results

* `TauCeti.ButcherTableau.isDAEStage_daeTest_iff`: the stages on the test problem.
* `TauCeti.ButcherTableau.daeTestZ_sub_exp_mul`: the formula for the error.
* `TauCeti.ButcherTableau.tendsto_daeTestZ_of_one_lt`: if `|R(∞)| > 1` and the defect is not
  identically zero, then for every `t ≠ 0` the error at `t` after `N` steps of size `t / N` tends to
  infinity.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorem VI.1.1 (d), p. 380.
-/

public section

open Matrix Filter Topology Asymptotics

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The `z`-values of the direct approach with step `h` for `y' = 1`, `0 = z - e^y`, starting at
`y = 0`, `z = 1`. The `n`-th step starts at `y = n h`, which is the value of the method if
`∑ i, b i = 1`, and its stages are `Z i = exp (n h + h ∑ j, A i j)`. -/
noncomputable def daeTestZ (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => T.daeStepZ (daeTestZ h n) fun i ↦ Real.exp (n * h + h * ∑ j, T.A i j)

/-- The initial value of `daeTestZ`. -/
@[simp]
theorem daeTestZ_zero (h : ℝ) : T.daeTestZ h 0 = 1 := by
  rw [daeTestZ]

/-- The recursion of `daeTestZ`: one step of the direct approach. -/
theorem daeTestZ_succ (h : ℝ) (n : ℕ) : T.daeTestZ h (n + 1) =
    T.daeStepZ (T.daeTestZ h n) fun i ↦ Real.exp (n * h + h * ∑ j, T.A i j) := by
  rw [daeTestZ]

/-- The one-step defect `d(h) = ∑ i, (bᵀ A⁻¹) i e^(h (A 𝟙) i) + R(∞) - e^h` of the direct approach
for `y' = 1`, `0 = z - e^y`: the error of the first step. -/
noncomputable def daeTestDefect (h : ℝ) : ℝ :=
  ∑ i, (T.b ᵥ* T.A⁻¹) i * Real.exp (h * ∑ j, T.A i j) + T.stabilityAtInfinity - Real.exp h

/-- The defining formula of `daeTestDefect`. -/
theorem daeTestDefect_def (h : ℝ) : T.daeTestDefect h =
    ∑ i, (T.b ᵥ* T.A⁻¹) i * Real.exp (h * ∑ j, T.A i j) + T.stabilityAtInfinity - Real.exp h :=
  (rfl)

/-- The defect vanishes at step `0`. -/
@[simp]
theorem daeTestDefect_zero : T.daeTestDefect 0 = 0 := by
  simp [daeTestDefect_def, sum_vecMul_inv_add_stabilityAtInfinity]

/-- **The stages on the test problem.** For `y' = 1`, `0 = z - e^y` the stage equations of the
direct approach have exactly one solution, `Y i = y + h ∑ j, A i j` and `Z i = exp (Y i)`. -/
theorem isDAEStage_daeTest_iff {h y : ℝ} {Y Z : Fin s → ℝ} :
    T.IsDAEStage (fun _ ↦ (1 : ℝ)) (fun w : ℝ × ℝ ↦ w.2 - Real.exp w.1) h y Y Z ↔
      (Y = fun i ↦ y + h * ∑ j, T.A i j) ∧ Z = fun i ↦ Real.exp (y + h * ∑ j, T.A i j) := by
  simp only [isDAEStage_iff, smul_eq_mul, mul_one, sub_eq_zero, forall_and, funext_iff]
  refine and_congr_right fun hY ↦ ?_
  simp only [hY]

/-- For `y' = 1` the `y`-component of a method with `∑ i, b i = 1` is exact. -/
theorem daeStepY_one {F : Type*} (hb : ∑ i, T.b i = 1) (h y : ℝ) (Y : Fin s → ℝ)
    (Z : Fin s → F) : T.daeStepY (fun _ ↦ (1 : ℝ)) h y Y Z = y + h := by
  simp [daeStepY_def, hb]

/-- The recursion for the error on the test problem: `e (n + 1) = R(∞) e n + e^(n h) d(h)`. -/
theorem daeTestZ_succ_sub_exp (h : ℝ) (n : ℕ) :
    T.daeTestZ h (n + 1) - Real.exp ((n + 1 : ℕ) * h) =
      T.stabilityAtInfinity * (T.daeTestZ h n - Real.exp (n * h)) +
        Real.exp (n * h) * T.daeTestDefect h := by
  have hsum : ∑ i, (T.b ᵥ* T.A⁻¹) i * Real.exp (n * h + h * ∑ j, T.A i j) =
      Real.exp (n * h) * ∑ i, (T.b ᵥ* T.A⁻¹) i * Real.exp (h * ∑ j, T.A i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.exp_add]
    ring
  have hexp : Real.exp ((n + 1 : ℕ) * h) = Real.exp (n * h) * Real.exp h := by
    rw [← Real.exp_add]
    push_cast
    ring_nf
  simp only [daeTestZ_succ, daeStepZ_def, smul_eq_mul]
  rw [hsum, hexp, daeTestDefect_def]
  ring

/-- **The error on the test problem**, multiplied by `e^h - R(∞)`, is
`d(h) (e^(n h) - R(∞)^n)`. -/
theorem daeTestZ_sub_exp_mul (h : ℝ) (n : ℕ) :
    (T.daeTestZ h n - Real.exp (n * h)) * (Real.exp h - T.stabilityAtInfinity) =
      T.daeTestDefect h * (Real.exp (n * h) - T.stabilityAtInfinity ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : Real.exp ((n + 1 : ℕ) * h) = Real.exp (n * h) * Real.exp h := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [daeTestZ_succ_sub_exp, hexp, pow_succ]
    linear_combination T.stabilityAtInfinity * ih

/-- If the defect vanishes at the step `h`, the direct approach with step `h` is exact on the test
problem. -/
theorem daeTestZ_eq_exp {h : ℝ} (hd : T.daeTestDefect h = 0) (n : ℕ) :
    T.daeTestZ h n = Real.exp (n * h) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [hd, ih, sub_eq_zero] using T.daeTestZ_succ_sub_exp h n

variable {T}

/-- If the defect is not identically zero, then near `0` it is at least a multiple of a power of
`h`, because it is analytic. -/
private theorem exists_pow_isBigO_daeTestDefect (hd : ∃ h, T.daeTestDefect h ≠ 0) :
    ∃ v : ℕ, (fun h : ℝ ↦ h ^ v) =O[𝓝 0] T.daeTestDefect := by
  have han : AnalyticOnNhd ℝ T.daeTestDefect Set.univ := fun x _ ↦ by
    have h : T.daeTestDefect = fun h ↦ ∑ i, (T.b ᵥ* T.A⁻¹) i * Real.exp (h * ∑ j, T.A i j) +
        T.stabilityAtInfinity - Real.exp h := funext T.daeTestDefect_def
    rw [h]
    fun_prop
  obtain ⟨a, ha⟩ := hd
  have h0 : analyticOrderAt T.daeTestDefect 0 ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ a)
      (Set.mem_univ 0) (by simp [(han a (Set.mem_univ a)).analyticOrderAt_eq_zero.2 ha])
  refine ⟨analyticOrderNatAt T.daeTestDefect 0, ?_⟩
  simpa using ((han 0 (Set.mem_univ 0)).isTheta_pow_sub h0).2

/-- **Divergence of the direct approach for `|R(∞)| > 1`.** On the problem `y' = 1`,
`0 = z - e^y`, if the one-step defect `d(h)` is not zero for all `h`, then the error of the
`z`-component at `t ≠ 0`, computed with `N` steps of size `t / N`, tends to infinity with `N`.
The matrix `A` is then invertible, since for a singular `A` the number `stabilityAtInfinity` is
`1`. -/
theorem tendsto_daeTestZ_of_one_lt (hR : 1 < |T.stabilityAtInfinity|)
    (hd : ∃ h, T.daeTestDefect h ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun N : ℕ ↦ |T.daeTestZ (t / N) N - Real.exp t|) atTop atTop := by
  set R := T.stabilityAtInfinity with hRdef
  obtain ⟨v, hv⟩ := exists_pow_isBigO_daeTestDefect hd
  obtain ⟨c, hc, hcd⟩ := hv.exists_pos
  have hlim : Tendsto (fun N : ℕ ↦ t / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  -- `|R|^N` grows faster than `N^v`.
  have hgrow : Tendsto (fun N : ℕ ↦ |R| ^ N / (N : ℝ) ^ v - Real.exp t) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    have h : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ v / |R| ^ N) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_const_div_const_pow_of_one_lt v hR, by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have : (0 : ℝ) < N := by exact_mod_cast hN
        exact Set.mem_Ioi.2 (by positivity)⟩
    simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_nhdsGT_zero
  set K := Real.exp 1 + |R|
  have hK : 0 < K := by positivity
  refine tendsto_atTop_mono' _ ?_ (hgrow.const_mul_atTop (by positivity : 0 < |t| ^ v / (c * K)))
  filter_upwards [hlim.eventually hcd.bound, hlim.eventually (gt_mem_nhds one_pos),
    eventually_ge_atTop 1] with N hdN hN1 hN
  have hN0 : (1 : ℝ) ≤ (N : ℝ) ^ v := one_le_pow₀ (by exact_mod_cast hN)
  have hNt : N * (t / N) = t := mul_div_cancel₀ _ (by positivity)
  have herr := congrArg abs (T.daeTestZ_sub_exp_mul (t / N) N)
  rw [hNt, ← hRdef, abs_mul, abs_mul] at herr
  have hfac : |Real.exp (t / N) - R| ≤ K := (abs_sub _ _).trans <| by
    rw [Real.abs_exp]
    exact add_le_add_left (Real.exp_le_exp.2 hN1.le) _
  have hpow : |R| ^ N - Real.exp t ≤ |Real.exp t - R ^ N| := by
    rw [abs_sub_comm, ← abs_pow, ← Real.abs_exp t]
    exact (abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [Real.abs_exp])
  rw [norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_pow] at hdN
  calc |t| ^ v / (c * K) * (|R| ^ N / (N : ℝ) ^ v - Real.exp t)
      ≤ |t| ^ v / (c * K) * ((|R| ^ N - Real.exp t) / (N : ℝ) ^ v) := by
        rw [sub_div]
        gcongr
        exact div_le_self (Real.exp_pos t).le hN0
    _ = |t| ^ v / (N : ℝ) ^ v * (|R| ^ N - Real.exp t) / (c * K) := by ring
    _ ≤ |t| ^ v / (N : ℝ) ^ v * |Real.exp t - R ^ N| / (c * K) := by gcongr
    _ ≤ c * |T.daeTestDefect (t / N)| * |Real.exp t - R ^ N| / (c * K) := by gcongr
    _ = |T.daeTestZ (t / N) N - Real.exp t| * |Real.exp (t / N) - R| / K := by
        rw [herr]
        field_simp
    _ ≤ |T.daeTestZ (t / N) N - Real.exp t| * K / K := by gcongr
    _ = |T.daeTestZ (t / N) N - Real.exp t| := mul_div_cancel_right₀ _ hK.ne'

end ButcherTableau

end TauCeti
