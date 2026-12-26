/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.Adaptive.Completion
public import TauCeti.Analysis.ODE.Adaptive.Residual
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heun–Euler indicator bounds and Euler/Heun residual certificates

This file connects `TauCeti.heunEulerPair`, `TauCeti.indicatorRun_completion`, and
`TauCeti.meshwise_reconstruction_error_le`.

At any trial `(t, u)` with `h ≥ 0`, if `f (t + h)` is `L`-Lipschitz in state and
`‖f (t + h) u - f t u‖ ≤ Mt * h`, then `‖Δ‖ ≤ (Mt + L * ‖f t u‖) * h ^ 2 / 2` (exact for
`f (t, u) = u`, `Mt = 0`, `L = 1`). A uniform bound `Mt + L * ‖f t u‖ ≤ Cf` over reachable states
gives finite completion of the clipped I-controller without a restarted exact solution.

For residual certification, we construct continuous reconstructions and certified residual envelopes
for explicit Euler (`U τ = u + (τ - t) • f t u`, envelope `(Mt + L * ‖f t u‖) * h`) and Heun
(`U τ = u + (τ - t) • k1 + ((τ - t) ^ 2 / (2 * h)) • (k2 - k1)`, envelope
`L * h * ‖k2 - k1‖ / 2 + Mr * h ^ 2 / 8`), using a Banach-space Green-kernel representation of the
linear-interpolation remainder and a `C²` second-derivative discharge
`Mr = M2 * (1 + ‖k1‖ + Kstage * h) ^ 2 + M1 * Kstage`.

## References

* E. Süli, *B6.1 Numerical Solution of Differential Equations I*, Oxford, 2022, Section 5.
* H. Ranocha and J. Giesselmann, arXiv:2307.12677v3, 2024, Section 2.1.
-/

public section

open Set MeasureTheory
open scoped NNReal

namespace TauCeti

/-! ### Uniform Heun–Euler indicator bound and controller completion -/

section HeunEulerAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The higher output of `heunEulerPair` is `u + (h / 2) • (k1 + k2)`. -/
theorem heunEulerPair_highOutput (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.highOutput f t u h = u + (h / 2) • (f t u + f (t + h) (u + h • f t u)) := by
  simp only [EmbeddedPair.highOutput_eq, heunEulerPair_supplier, ButcherTableau.heun_increment,
    smul_smul]; ring_nf

/-- The signed difference of `heunEulerPair` is `(h / 2) • (k2 - k1)`. -/
theorem heunEulerPair_diff (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h =
      (h / 2) • (f (t + h) (u + h • f t u) - f t u) := by
  rw [heunEulerPair_highOutput_sub_lowOutput]; simp

end HeunEulerAlgebra

section HeunEulerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {S : Set E} {t h Mt : ℝ} {L : ℝ≥0} {u : E}

/-- Local bound on `k2 - k1` for `h ≥ 0`: `‖k2 - k1‖ ≤ (Mt + L * ‖f t u‖) * h`. -/
theorem norm_heun_stage_sub_le_of_mem (hh : 0 ≤ h) (hf : LipschitzOnWith L (f (t + h)) S)
    (hu : u ∈ S) (hu' : u + h • f t u ∈ S) (ht : ‖f (t + h) u - f t u‖ ≤ Mt * h) :
    ‖f (t + h) (u + h • f t u) - f t u‖ ≤ (Mt + (L : ℝ) * ‖f t u‖) * h := by
  have hlip := hf.dist_le_mul (u + h • f t u) hu' u hu
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh] at hlip
  have htri : ‖f (t + h) (u + h • f t u) - f t u‖ ≤
      ‖f (t + h) (u + h • f t u) - f (t + h) u‖ + ‖f (t + h) u - f t u‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (f (t + h) (u + h • f t u) - f (t + h) u) (f (t + h) u - f t u)
  linarith

/-- Global version of `TauCeti.norm_heun_stage_sub_le_of_mem`. -/
theorem norm_heun_stage_sub_le (hh : 0 ≤ h) (hf : LipschitzWith L (f (t + h)))
    (ht : ‖f (t + h) u - f t u‖ ≤ Mt * h) :
    ‖f (t + h) (u + h • f t u) - f t u‖ ≤ (Mt + (L : ℝ) * ‖f t u‖) * h :=
  norm_heun_stage_sub_le_of_mem hh hf.lipschitzOnWith (mem_univ _) (mem_univ _) ht

/-- Local bound on `Δ = ΨH - ΨL` for `h ≥ 0`: `‖Δ‖ ≤ (Mt + L * ‖f t u‖) * h ^ 2 / 2`. -/
theorem norm_heunEulerPair_diff_le_of_mem (u : E) (hh : 0 ≤ h)
    (hf : LipschitzOnWith L (f (t + h)) S) (hu : u ∈ S) (hu' : u + h • f t u ∈ S)
    (ht : ‖f (t + h) u - f t u‖ ≤ Mt * h) :
    ‖heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h‖ ≤
      (Mt + (L : ℝ) * ‖f t u‖) * h ^ 2 / 2 := by
  rw [heunEulerPair_diff, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / 2)]
  have := mul_le_mul_of_nonneg_left (norm_heun_stage_sub_le_of_mem hh hf hu hu' ht)
    (by positivity : 0 ≤ h / 2); linarith

/-- Global version of `TauCeti.norm_heunEulerPair_diff_le_of_mem`. -/
theorem norm_heunEulerPair_diff_le (u : E) (hh : 0 ≤ h) (hf : LipschitzWith L (f (t + h)))
    (ht : ‖f (t + h) u - f t u‖ ≤ Mt * h) :
    ‖heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h‖ ≤
      (Mt + (L : ℝ) * ‖f t u‖) * h ^ 2 / 2 :=
  norm_heunEulerPair_diff_le_of_mem u hh hf.lipschitzOnWith (mem_univ _) (mem_univ _) ht

/-- Sharpness check: equality holds for `f (t, u) = u`, `Mt = 0`, `L = 1`, and `h ≥ 0`. -/
theorem norm_heunEulerPair_diff_id (t : ℝ) (u : E) (hh : 0 ≤ h) :
    ‖heunEulerPair.highOutput (fun _ v ↦ v) t u h -
        heunEulerPair.lowOutput (fun _ v ↦ v) t u h‖ =
      (0 + ((1 : ℝ≥0) : ℝ) * ‖u‖) * h ^ 2 / 2 := by
  rw [heunEulerPair_diff, add_sub_cancel_left, smul_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ h / 2 * h)]
  push_cast; ring

/-- The norm-scaled Heun–Euler error indicator `‖ΨH - ΨL‖ / tol`. -/
noncomputable def heunEulerIndicator (f : ℝ → E → E) (tol : ℝ) (t : ℝ) (u : E) (h : ℝ) : ℝ :=
  ‖heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h‖ / tol

theorem heunEulerIndicator_nonneg (f : ℝ → E → E) {tol : ℝ} (htol : 0 ≤ tol) (t : ℝ) (u : E)
    (h : ℝ) : 0 ≤ heunEulerIndicator f tol t u h :=
  div_nonneg (norm_nonneg _) htol

/-- The adaptive run of an I-controller with indicator exponent `r = 2`. -/
noncomputable abbrev indicatorRunTwo (Φ : ℝ → E → ℝ → E) (w : ℝ → E → ℝ → ℝ)
    (σ gmin gmax θ T Hmax : ℝ) (s₀ : AdaptiveState E) : ℕ → AdaptiveState E :=
  adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀

/-- The embedded Heun–Euler I-controller run advancing with Heun's method. -/
noncomputable abbrev heunEulerRun (f : ℝ → E → E) (tol σ gmin gmax θ T Hmax : ℝ)
    (s₀ : AdaptiveState E) : ℕ → AdaptiveState E :=
  indicatorRunTwo (ButcherTableau.heun.increment f) (heunEulerIndicator f tol) σ gmin gmax θ T Hmax
    s₀

private theorem rpow_inv_two_sq_div_eq_mul_sqrt {σ Cf tol : ℝ} (hσ : 0 < σ) (hCf : 0 < Cf)
    (htol : 0 < tol) :
    (σ ^ 2 / (Cf / (2 * tol))) ^ ((2 : ℕ) : ℝ)⁻¹ = σ * Real.sqrt (2 * tol / Cf) := by
  have hdiv : σ ^ 2 / (Cf / (2 * tol)) = σ ^ 2 * (2 * tol / Cf) := by field_simp
  have hsq : (σ ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ = σ := by
    simpa using Real.pow_rpow_inv_natCast hσ.le (show (2 : ℕ) ≠ 0 by decide)
  rw [hdiv, Real.mul_rpow (by positivity) (by positivity), hsq, Real.sqrt_eq_rpow]; norm_num

variable {Φ : ℝ → E → ℝ → E} {w : ℝ → E → ℝ → ℝ}
  {θ T Hmax σ gmin gmax tol Cf : ℝ} {s₀ : AdaptiveState E} {n : ℕ}

/-- Finite completion of an adaptive I-controller with `0 ≤ w ≤ ‖Δ‖ / tol` for `heunEulerPair`
under `Mt + L * ‖f t u‖ ≤ Cf` (`Cf > 0`) on reached states before `T`. -/
theorem heunEuler_indicatorRun_completion_of_le (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hgmin : 0 < gmin) (hg : gmin ≤ gmax) (hgmax : 1 ≤ gmax) (htol : 0 < tol) (hCf : 0 < Cf)
    (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hw₀ : ∀ k h, let s := indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → 0 ≤ w s.time s.value h)
    (hwΔ : ∀ k h, let s := indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time →
        w s.time s.value h ≤ heunEulerIndicator f tol s.time s.value h)
    (hf : ∀ k h, let s := indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → LipschitzWith L (f (s.time + h)))
    (ht : ∀ k h, let s := indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → ‖f (s.time + h) s.value - f s.time s.value‖ ≤ Mt * h)
    (hbound : ∀ k, let s := indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ k
      s.time < T → Mt + (L : ℝ) * ‖f s.time s.value‖ ≤ Cf)
    (hn : ⌈(T - s₀.time) / min s₀.proposal
      (min (θ * Real.sqrt (2 * tol / Cf)) (gmin * (σ * Real.sqrt (2 * tol / Cf))))⌉₊ ≤ n) :
    (indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ n).time = T := by
  refine indicatorRun_completion (Cw := Cf / (2 * tol)) (r := 2) hθ hθ1 hσ hgmin hg hgmax
    (by decide) (by positivity) h₀ hp₀ hH₀ hw₀ (fun k h hh hhH hhT ↦ ?_) ?_
  · set s := indicatorRunTwo Φ w σ gmin gmax θ T Hmax s₀ k
    have hΔ := norm_heunEulerPair_diff_le s.value hh.le (hf k h hh hhH hhT) (ht k h hh hhH hhT)
    have hst : (Mt + (L : ℝ) * ‖f s.time s.value‖) * h ^ 2 / 2 ≤ Cf * h ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right (hbound k (by linarith)) (by positivity : 0 ≤ h ^ 2 / 2)
      linarith
    exact (hwΔ k h hh hhH hhT).trans <| (div_le_div_of_nonneg_right (hΔ.trans hst) htol.le).trans
      (by ring_nf; rfl)
  · have hsqrt : (1 / (Cf / (2 * tol))) ^ ((2 : ℕ) : ℝ)⁻¹ = Real.sqrt (2 * tol / Cf) := by
      rw [one_div_div, Real.sqrt_eq_rpow]; norm_num
    rwa [hsqrt, rpow_inv_two_sq_div_eq_mul_sqrt hσ hCf htol]

/-- Concrete completion theorem for the embedded Heun–Euler I-controller (`Cf > 0`). -/
theorem heunEuler_indicatorRun_completion (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hgmin : 0 < gmin) (hg : gmin ≤ gmax) (hgmax : 1 ≤ gmax) (htol : 0 < tol) (hCf : 0 < Cf)
    (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hf : ∀ k h, let s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → LipschitzWith L (f (s.time + h)))
    (ht : ∀ k h, let s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → ‖f (s.time + h) s.value - f s.time s.value‖ ≤ Mt * h)
    (hbound : ∀ k, let s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
      s.time < T → Mt + (L : ℝ) * ‖f s.time s.value‖ ≤ Cf)
    (hn : ⌈(T - s₀.time) / min s₀.proposal
      (min (θ * Real.sqrt (2 * tol / Cf)) (gmin * (σ * Real.sqrt (2 * tol / Cf))))⌉₊ ≤ n) :
    (heunEulerRun f tol σ gmin gmax θ T Hmax s₀ n).time = T :=
  heunEuler_indicatorRun_completion_of_le hθ hθ1 hσ hgmin hg hgmax htol hCf h₀ hp₀ hH₀
    (fun _ _ _ _ _ ↦ heunEulerIndicator_nonneg f htol.le _ _ _) (fun _ _ _ _ _ ↦ le_rfl)
    hf ht hbound hn

/-- Vanishing-bound case (`Cf ≤ 0`) of `TauCeti.heunEuler_indicatorRun_completion`. -/
theorem heunEuler_indicatorRun_completion_of_le_zero (hθ : 0 < θ) (hθ1 : θ < 1)
    (hgmax : 1 ≤ gmax) (htol : 0 < tol) (hCf : Cf ≤ 0) (h₀ : s₀.time ≤ T)
    (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hf : ∀ k h, let s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → LipschitzWith L (f (s.time + h)))
    (ht : ∀ k h, let s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
      0 < h → h ≤ Hmax → h ≤ T - s.time → ‖f (s.time + h) s.value - f s.time s.value‖ ≤ Mt * h)
    (hbound : ∀ k, let s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
      s.time < T → Mt + (L : ℝ) * ‖f s.time s.value‖ ≤ Cf)
    (hn : ⌈(T - s₀.time) / s₀.proposal⌉₊ ≤ n) :
    (heunEulerRun f tol σ gmin gmax θ T Hmax s₀ n).time = T := by
  refine indicatorRun_completion_of_eq_zero hθ hθ1 hgmax h₀ hp₀ hH₀ (fun k h hh hhH hhT ↦ ?_) hn
  set s := heunEulerRun f tol σ gmin gmax θ T Hmax s₀ k
  have hΔ := norm_heunEulerPair_diff_le s.value hh.le (hf k h hh hhH hhT) (ht k h hh hhH hhT)
  have hnp : (Mt + (L : ℝ) * ‖f s.time s.value‖) * h ^ 2 / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ((hbound k (by linarith)).trans
      hCf) (by positivity)) (by norm_num)
  exact le_antisymm (div_nonpos_of_nonpos_of_nonneg (hΔ.trans hnp) htol.le)
    (heunEulerIndicator_nonneg f htol.le _ _ _)

end HeunEulerBound

/-! ### Green-kernel linear-interpolation remainder bound -/

section LinearInterpGreen

/-- The Dirichlet Green kernel on `[a, b]` for linear interpolation. -/
noncomputable def linearInterpGreenKernel (a b x y : ℝ) : ℝ :=
  if y ≤ x then (b - x) * (y - a) / (b - a) else (x - a) * (b - y) / (b - a)

theorem linearInterpGreenKernel_of_le {a b x y : ℝ} (hyx : y ≤ x) :
    linearInterpGreenKernel a b x y = (b - x) * (y - a) / (b - a) := by
  simp [linearInterpGreenKernel, hyx]

theorem linearInterpGreenKernel_of_ge {a b x y : ℝ} (hxy : x ≤ y) :
    linearInterpGreenKernel a b x y = (x - a) * (b - y) / (b - a) := by
  unfold linearInterpGreenKernel; split_ifs with h
  · rw [le_antisymm h hxy]; ring
  · rfl

theorem linearInterpGreenKernel_nonneg {a b x y : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : 0 ≤ linearInterpGreenKernel a b x y := by
  unfold linearInterpGreenKernel; split_ifs
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.right) (sub_nonneg.mpr hy.left))
      (sub_pos.mpr hab).le
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.left) (sub_nonneg.mpr hy.right))
      (sub_pos.mpr hab).le

theorem continuous_linearInterpGreenKernel (a b x : ℝ) :
    Continuous (linearInterpGreenKernel a b x) := by
  unfold linearInterpGreenKernel
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun y hy ↦ by rw [hy]; ring

private theorem integral_id_sub_const (c u v : ℝ) :
    ∫ y in u..v, (y - c) = ((v - c) ^ 2 - (u - c) ^ 2) / 2 := by
  have hd : ∀ y ∈ uIcc u v, HasDerivAt (fun z ↦ (z - c) ^ 2 / 2) (y - c) y := fun y _ ↦
    ((((hasDerivAt_id' y).sub_const c).fun_pow 2).div_const 2).congr_deriv (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id'.sub continuous_const).intervalIntegrable _ _)]; ring

/-- The integral of `linearInterpGreenKernel a b x` over `[a, b]` equals `(x - a) * (b - x) / 2`. -/
theorem integral_linearInterpGreenKernel {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ∫ y in a..b, linearInterpGreenKernel a b x y = (x - a) * (b - x) / 2 := by
  obtain ⟨hax, hxb⟩ := hx
  have hcont := continuous_linearInterpGreenKernel a b x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a x) (hcont.intervalIntegrable x b)]
  have hleft : ∫ y in a..x, linearInterpGreenKernel a b x y =
      ((b - x) / (b - a)) * ∫ y in a..x, (y - a) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hax] at hy; rw [linearInterpGreenKernel_of_le hy.right]; ring
  have hright : ∫ y in x..b, linearInterpGreenKernel a b x y =
      -((x - a) / (b - a)) * ∫ y in x..b, (y - b) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hxb] at hy; rw [linearInterpGreenKernel_of_ge hy.left]; ring
  rw [hleft, hright, integral_id_sub_const, integral_id_sub_const]
  field_simp [(sub_pos.mpr hab).ne']; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r r' r'' : ℝ → E} {a b x M : ℝ}

private theorem integral_sub_left_smul_eq (hx : x ∈ Icc a b) (hr : ContinuousOn r (Icc a b))
    (hr' : ContinuousOn r' (Icc a b)) (hderiv : ∀ y ∈ Ioo a b, HasDerivWithinAt r (r' y) (Ioi y) y)
    (hderiv' : ∀ y ∈ Ioo a b, HasDerivWithinAt r' (r'' y) (Ioi y) y)
    (hr'' : IntervalIntegrable r'' volume a b) :
    ∫ y in a..x, (y - a) • r'' y = (x - a) • r' x - r x + r a := by
  obtain ⟨hax, hxb⟩ := hx
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hxb
  have hcont : ContinuousOn (fun y ↦ (y - a) • r' y - r y) (Icc a x) :=
    ((continuousOn_id.sub continuousOn_const).smul (hr'.mono hsub)).sub (hr.mono hsub)
  have hd : ∀ y ∈ Ioo a x, HasDerivWithinAt (fun z ↦ (z - a) • r' z - r z) ((y - a) • r'' y)
      (Ioi y) y := fun y hy ↦ by
    have hyab : y ∈ Ioo a b := ⟨hy.left, hy.right.trans_le hxb⟩
    exact (((((hasDerivWithinAt_id y (Ioi y)).sub_const a).smul (hderiv' y hyab)).sub
      (hderiv y hyab)).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by simp [one_smul])
  have hint : IntervalIntegrable (fun y ↦ (y - a) • r'' y) volume a x :=
    (hr''.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hax hxb))).continuousOn_smul
      (continuous_id.sub continuous_const).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hax hcont hd hint]
  simp only [sub_self, zero_smul, zero_sub, sub_neg_eq_add]

private theorem integral_sub_right_smul_eq (hx : x ∈ Icc a b) (hr : ContinuousOn r (Icc a b))
    (hr' : ContinuousOn r' (Icc a b)) (hderiv : ∀ y ∈ Ioo a b, HasDerivWithinAt r (r' y) (Ioi y) y)
    (hderiv' : ∀ y ∈ Ioo a b, HasDerivWithinAt r' (r'' y) (Ioi y) y)
    (hr'' : IntervalIntegrable r'' volume a b) :
    ∫ y in x..b, (b - y) • r'' y = r b - (b - x) • r' x - r x := by
  obtain ⟨hax, hxb⟩ := hx
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hax
  have hcont : ContinuousOn (fun y ↦ (b - y) • r' y + r y) (Icc x b) :=
    ((continuousOn_const.sub continuousOn_id).smul (hr'.mono hsub)).add (hr.mono hsub)
  have hd : ∀ y ∈ Ioo x b, HasDerivWithinAt (fun z ↦ (b - z) • r' z + r z) ((b - y) • r'' y)
      (Ioi y) y := fun y hy ↦ by
    have hyab : y ∈ Ioo a b := ⟨hax.trans_lt hy.left, hy.right⟩
    exact (((((hasDerivWithinAt_id y (Ioi y)).const_sub b).smul (hderiv' y hyab)).add
      (hderiv y hyab)).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by simp)
  have hint : IntervalIntegrable (fun y ↦ (b - y) • r'' y) volume x b :=
    (hr''.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hax hxb))).continuousOn_smul
      (continuous_const.sub continuous_id).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxb hcont hd hint]
  simp only [sub_self, zero_smul, zero_add]; abel

/-- **Green-kernel representation of the linear-interpolation remainder** in a real Banach space. -/
theorem sub_linearInterp_eq_neg_integral_greenKernel (hab : a < b) (hx : x ∈ Icc a b)
    (hr : ContinuousOn r (Icc a b)) (hr' : ContinuousOn r' (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, HasDerivWithinAt r (r' y) (Ioi y) y)
    (hderiv' : ∀ y ∈ Ioo a b, HasDerivWithinAt r' (r'' y) (Ioi y) y)
    (hr'' : IntervalIntegrable r'' volume a b) :
    r x - (((b - x) / (b - a)) • r a + ((x - a) / (b - a)) • r b) =
      -(∫ y in a..b, linearInterpGreenKernel a b x y • r'' y) := by
  obtain ⟨hax, hxb⟩ := hx
  have hG := continuous_linearInterpGreenKernel a b x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hr''.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hax hxb))).continuousOn_smul
      hG.continuousOn)
    ((hr''.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hax hxb))).continuousOn_smul
      hG.continuousOn)]
  have hleft : ∫ y in a..x, linearInterpGreenKernel a b x y • r'' y =
      ((b - x) / (b - a)) • ((x - a) • r' x - r x + r a) := by
    rw [← integral_sub_left_smul_eq ⟨hax, hxb⟩ hr hr' hderiv hderiv' hr'',
      ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hax] at hy; rw [linearInterpGreenKernel_of_le hy.right, smul_smul]
      congr 1; ring
  have hright : ∫ y in x..b, linearInterpGreenKernel a b x y • r'' y =
      ((x - a) / (b - a)) • (r b - (b - x) • r' x - r x) := by
    rw [← integral_sub_right_smul_eq ⟨hax, hxb⟩ hr hr' hderiv hderiv' hr'',
      ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le hxb] at hy; rw [linearInterpGreenKernel_of_ge hy.left, smul_smul]
      congr 1; ring
  rw [hleft, hright, smul_add, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul]
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [(sub_pos.mpr hab).ne']; ring
  have hcancel : (b - x) / (b - a) * (x - a) = (x - a) / (b - a) * (b - x) := by ring
  rw [hcancel]; conv_lhs => rw [← one_smul ℝ (r x), ← hsum, add_smul]
  abel

/-- **Vector-valued linear-interpolation remainder bound** on `[a, b]`. -/
theorem norm_sub_linearInterp_le (hab : a < b) (hx : x ∈ Icc a b) (hr : ContinuousOn r (Icc a b))
    (hr' : ContinuousOn r' (Icc a b)) (hderiv : ∀ y ∈ Ioo a b, HasDerivWithinAt r (r' y) (Ioi y) y)
    (hderiv' : ∀ y ∈ Ioo a b, HasDerivWithinAt r' (r'' y) (Ioi y) y)
    (hr'' : IntervalIntegrable r'' volume a b) (hM : ∀ y ∈ Icc a b, ‖r'' y‖ ≤ M) :
    ‖r x - (((b - x) / (b - a)) • r a + ((x - a) / (b - a)) • r b)‖ ≤
      M * (x - a) * (b - x) / 2 := by
  rw [sub_linearInterp_eq_neg_integral_greenKernel hab hx hr hr' hderiv hderiv' hr'', norm_neg]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun y ↦ linearInterpGreenKernel a b x y • r'' y) hab.le
    (Filter.Eventually.of_forall fun y hy ↦ by
      have hGnn := linearInterpGreenKernel_nonneg hab hx ⟨hy.left.le, hy.right⟩
      rw [norm_smul, Real.norm_of_nonneg hGnn, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM y ⟨hy.left.le, hy.right⟩) hGnn)
    (((continuous_linearInterpGreenKernel a b x).intervalIntegrable (μ := volume) a b).const_mul M)
  rw [intervalIntegral.integral_const_mul, integral_linearInterpGreenKernel hab hx] at hle; linarith

/-- When `r a = 0`, `‖r x‖ ≤ ((x - a) / (b - a)) * ‖r b‖ + (M / 2) * (x - a) * (b - x)`. -/
theorem norm_le_of_eq_zero_left (hab : a < b) (hx : x ∈ Icc a b) (hra : r a = 0)
    (hr : ContinuousOn r (Icc a b)) (hr' : ContinuousOn r' (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, HasDerivWithinAt r (r' y) (Ioi y) y)
    (hderiv' : ∀ y ∈ Ioo a b, HasDerivWithinAt r' (r'' y) (Ioi y) y)
    (hr'' : IntervalIntegrable r'' volume a b) (hM : ∀ y ∈ Icc a b, ‖r'' y‖ ≤ M) :
    ‖r x‖ ≤ ((x - a) / (b - a)) * ‖r b‖ + (M / 2) * (x - a) * (b - x) := by
  have hrem := norm_sub_linearInterp_le hab hx hr hr' hderiv hderiv' hr'' hM
  rw [hra, smul_zero, zero_add] at hrem
  have htri : ‖r x‖ ≤ ‖r x - ((x - a) / (b - a)) • r b‖ + ‖((x - a) / (b - a)) • r b‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (r x - ((x - a) / (b - a)) • r b) (((x - a) / (b - a)) • r b)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx.left) (sub_pos.mpr hab).le)]
    at htri
  linarith

/-- Uniform envelope when `r a = 0`: `‖r x‖ ≤ ‖r b‖ + M * (b - a) ^ 2 / 8` on `[a, b]`. -/
theorem norm_le_of_eq_zero_left_uniform (hab : a < b) (hx : x ∈ Icc a b) (hra : r a = 0)
    (hr : ContinuousOn r (Icc a b)) (hr' : ContinuousOn r' (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, HasDerivWithinAt r (r' y) (Ioi y) y)
    (hderiv' : ∀ y ∈ Ioo a b, HasDerivWithinAt r' (r'' y) (Ioi y) y)
    (hr'' : IntervalIntegrable r'' volume a b) (hM : ∀ y ∈ Icc a b, ‖r'' y‖ ≤ M) :
    ‖r x‖ ≤ ‖r b‖ + M * (b - a) ^ 2 / 8 := by
  have hM0 : 0 ≤ M := (norm_nonneg (r'' a)).trans (hM a ⟨le_rfl, hab.le⟩)
  have hfrac : (x - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.right])
  have hprod : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((b - a) / 2 - (x - a))]
  have h1 := norm_le_of_eq_zero_left hab hx hra hr hr' hderiv hderiv' hr'' hM
  have h2 : ((x - a) / (b - a)) * ‖r b‖ ≤ 1 * ‖r b‖ := by gcongr
  have h3 : (M / 2) * ((x - a) * (b - x)) ≤ (M / 2) * ((b - a) ^ 2 / 4) := by gcongr
  linarith

end LinearInterpGreen

/-! ### Euler continuous reconstruction and residual certificate -/

section EulerCertificate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine continuous reconstruction of one explicit Euler step: `τ ↦ u + (τ - t) • f t u`. -/
def eulerReconstruction (f : ℝ → E → E) (t : ℝ) (u : E) (τ : ℝ) : E :=
  u + (τ - t) • f t u

@[simp]
theorem eulerReconstruction_left (f : ℝ → E → E) (t : ℝ) (u : E) :
    eulerReconstruction f t u t = u := by simp [eulerReconstruction]

@[simp]
theorem eulerReconstruction_right (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    eulerReconstruction f t u (t + h) = u + h • explicitEuler.increment f t u h := by
  simp [eulerReconstruction]

theorem continuous_eulerReconstruction (f : ℝ → E → E) (t : ℝ) (u : E) :
    Continuous (eulerReconstruction f t u) := by unfold eulerReconstruction; fun_prop

theorem hasDerivAt_eulerReconstruction (f : ℝ → E → E) (t : ℝ) (u : E) (τ : ℝ) :
    HasDerivAt (eulerReconstruction f t u) (f t u) τ := by
  unfold eulerReconstruction
  simpa using (((hasDerivAt_id τ).sub_const t).smul_const (f t u)).const_add u

variable {f : ℝ → E → E} {t τ h Mt : ℝ} {L : ℝ≥0} {u : E}

/-- Pointwise local residual bound for Euler at `τ ≥ t`. -/
theorem norm_eulerReconstruction_residual_le_of_mem {S : Set E} (htτ : t ≤ τ)
    (hf : LipschitzOnWith L (f τ) S) (hu : u ∈ S) (hU : eulerReconstruction f t u τ ∈ S)
    (ht : ‖f τ u - f t u‖ ≤ Mt * (τ - t)) :
    ‖f t u - f τ (eulerReconstruction f t u τ)‖ ≤ (Mt + (L : ℝ) * ‖f t u‖) * (τ - t) := by
  have hsub := norm_heun_stage_sub_le_of_mem (f := f) (S := S) (t := t) (h := τ - t) (Mt := Mt)
    (L := L) (u := u) (sub_nonneg.mpr htτ) (by simpa only [add_sub_cancel] using hf) hu
    (by simpa only [eulerReconstruction] using hU) (by simpa only [add_sub_cancel] using ht)
  rw [norm_sub_rev]; simpa only [add_sub_cancel, eulerReconstruction] using hsub

/-- Global version of `TauCeti.norm_eulerReconstruction_residual_le_of_mem`. -/
theorem norm_eulerReconstruction_residual_le (htτ : t ≤ τ) (hf : LipschitzWith L (f τ))
    (ht : ‖f τ u - f t u‖ ≤ Mt * (τ - t)) :
    ‖f t u - f τ (eulerReconstruction f t u τ)‖ ≤ (Mt + (L : ℝ) * ‖f t u‖) * (τ - t) :=
  norm_eulerReconstruction_residual_le_of_mem htτ hf.lipschitzOnWith (mem_univ _) (mem_univ _) ht

/-- Uniform local residual envelope `(Mt + L * ‖f t u‖) * h` for Euler on `[t, t + h]`. -/
theorem norm_eulerReconstruction_residual_le_envelope_of_mem {S : ℝ → Set E} (hh : 0 ≤ h)
    (hf : ∀ τ ∈ Icc t (t + h), LipschitzOnWith L (f τ) (S τ))
    (hu : ∀ τ ∈ Icc t (t + h), u ∈ S τ)
    (hU : ∀ τ ∈ Icc t (t + h), eulerReconstruction f t u τ ∈ S τ)
    (ht : ∀ τ ∈ Icc t (t + h), ‖f τ u - f t u‖ ≤ Mt * (τ - t)) :
    ∀ τ ∈ Icc t (t + h), ‖f t u - f τ (eulerReconstruction f t u τ)‖ ≤
      (Mt + (L : ℝ) * ‖f t u‖) * h := fun τ hτ ↦ by
  rcases hh.eq_or_lt with rfl | hpos
  · simp [le_antisymm (by simpa using hτ.right) hτ.left, eulerReconstruction]
  · have htop := ht (t + h) ⟨by linarith, le_rfl⟩; rw [add_sub_cancel_left] at htop
    have hMt : 0 ≤ Mt := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans htop) hpos
    exact (norm_eulerReconstruction_residual_le_of_mem hτ.left (hf τ hτ) (hu τ hτ) (hU τ hτ)
      (ht τ hτ)).trans (mul_le_mul_of_nonneg_left (by linarith [hτ.right]) (by positivity))

/-- Global version of `TauCeti.norm_eulerReconstruction_residual_le_envelope_of_mem`. -/
theorem norm_eulerReconstruction_residual_le_envelope (hh : 0 ≤ h)
    (hf : ∀ τ ∈ Icc t (t + h), LipschitzWith L (f τ))
    (ht : ∀ τ ∈ Icc t (t + h), ‖f τ u - f t u‖ ≤ Mt * (τ - t)) :
    ∀ τ ∈ Icc t (t + h), ‖f t u - f τ (eulerReconstruction f t u τ)‖ ≤
      (Mt + (L : ℝ) * ‖f t u‖) * h :=
  norm_eulerReconstruction_residual_le_envelope_of_mem (S := fun _ ↦ univ) hh
    (fun τ hτ ↦ (hf τ hτ).lipschitzOnWith) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) ht

/-- Meshwise residual certificate for piecewise Euler reconstructions along `oneStepSeq`. -/
theorem eulerReconstruction_meshwise_error_le {y : ℝ → E} {a δ : ℝ} {h Mt : ℕ → ℝ} {N : ℕ}
    (y₀ : E) (hh : ∀ n < N, 0 ≤ h n) (hf : ∀ τ ∈ Icc a (meshNode a h N), LipschitzWith L (f τ))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ τ ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f τ (y τ)) (Ici τ) τ)
    (ht : ∀ n < N, ∀ τ ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖f τ (oneStepSeq (explicitEuler.increment f) a h y₀ n) -
          f (meshNode a h n) (oneStepSeq (explicitEuler.increment f) a h y₀ n)‖ ≤
        Mt n * (τ - meshNode a h n)) (hinit : ‖y a - y₀‖ ≤ δ) :
    let Y := oneStepSeq (explicitEuler.increment f) a h y₀
    let ε := fun n ↦ (Mt n + (L : ℝ) * ‖f (meshNode a h n) (Y n)‖) * h n
    ∀ n < N, ∀ τ ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y τ - eulerReconstruction f (meshNode a h n) (Y n) τ‖ ≤
        gronwallBound (residualBudget δ L h ε n) L (ε n) (τ - meshNode a h n) := by
  intro Y ε
  refine meshwise_reconstruction_error_le hh (fun τ hτ ↦ hf τ ⟨hτ.left, hτ.right.le⟩) hy hy'
    (fun n _ ↦ (continuous_eulerReconstruction f _ _).continuousOn)
    (fun n _ τ _ ↦ (hasDerivAt_eulerReconstruction f _ _ τ).hasDerivWithinAt)
    (fun n hn τ hτ ↦ norm_eulerReconstruction_residual_le_envelope (hh n hn)
      (fun s hs ↦ hf s (by
        rw [← meshNode_succ] at hs
        exact Icc_subset_Icc (self_le_meshNode hh hn.le) (meshNode_le_meshNode_of_le hh hn) hs))
      (by simpa only [meshNode_succ] using ht n hn) τ
      (by rw [← meshNode_succ]; exact ⟨hτ.left, hτ.right.le⟩))
    (fun n _ ↦ by
      rw [eulerReconstruction_left, meshNode_succ, eulerReconstruction_right]
      dsimp only [Y]; rw [oneStepSeq_succ])
    (by simpa [Y] using hinit)

end EulerCertificate

/-! ### Heun continuous reconstruction and residual certificate -/

section HeunReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quadratic continuous reconstruction of one Heun step. -/
noncomputable def heunReconstruction (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : E :=
  u + (τ - t) • f t u + ((τ - t) ^ 2 / (2 * h)) • (f (t + h) (u + h • f t u) - f t u)

/-- Derivative of `TauCeti.heunReconstruction` for `h ≠ 0`. -/
noncomputable def heunReconstructionDeriv (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : E :=
  f t u + ((τ - t) / h) • (f (t + h) (u + h • f t u) - f t u)

/-- ODE residual `U' τ - f τ (U τ)` of the Heun continuous reconstruction. -/
noncomputable def heunResidual (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : E :=
  heunReconstructionDeriv f t u h τ - f τ (heunReconstruction f t u h τ)

@[simp]
theorem heunReconstruction_left (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunReconstruction f t u h t = u := by simp [heunReconstruction]

@[simp]
theorem heunReconstruction_right (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunReconstruction f t u h (t + h) = u + h • ButcherTableau.heun.increment f t u h := by
  by_cases hh : h = 0
  · simp [heunReconstruction, hh]
  · unfold heunReconstruction
    rw [add_sub_cancel_left, ButcherTableau.heun_increment, smul_smul,
      show h ^ 2 / (2 * h) = h / 2 by field_simp, show h * (1 / 2 : ℝ) = h / 2 by ring]
    module

theorem heunReconstruction_right_eq_highOutput (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunReconstruction f t u h (t + h) = heunEulerPair.highOutput f t u h := by
  rw [heunReconstruction_right, EmbeddedPair.highOutput_eq, heunEulerPair_supplier]

theorem continuous_heunReconstruction (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    Continuous (heunReconstruction f t u h) := by unfold heunReconstruction; fun_prop

theorem hasDerivAt_heunReconstruction (f : ℝ → E → E) (t : ℝ) (u : E) {h : ℝ} (hh : h ≠ 0)
    (τ : ℝ) : HasDerivAt (heunReconstruction f t u h) (heunReconstructionDeriv f t u h τ) τ := by
  unfold heunReconstruction heunReconstructionDeriv
  have h1 : HasDerivAt (fun s ↦ u + (s - t) • f t u) (f t u) τ := by
    simpa using (((hasDerivAt_id τ).sub_const t).smul_const (f t u)).const_add u
  have hsq : HasDerivAt (fun s ↦ (s - t) ^ 2) (2 * (τ - t)) τ :=
    (((hasDerivAt_id' τ).sub_const t).fun_pow 2).congr_deriv (by norm_num)
  exact h1.add (((hsq.div_const (2 * h)).congr_deriv (by field_simp)).smul_const _)

theorem hasDerivAt_heunReconstructionDeriv (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) :
    HasDerivAt (heunReconstructionDeriv f t u h)
      ((1 / h) • (f (t + h) (u + h • f t u) - f t u)) τ := by
  unfold heunReconstructionDeriv
  simpa using ((((hasDerivAt_id τ).sub_const t).div_const h).smul_const
    (f (t + h) (u + h • f t u) - f t u)).const_add (f t u)

@[simp]
theorem heunReconstructionDeriv_left (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunReconstructionDeriv f t u h t = f t u := by simp [heunReconstructionDeriv]

theorem heunReconstructionDeriv_right (f : ℝ → E → E) (t : ℝ) (u : E) {h : ℝ} (hh : h ≠ 0) :
    heunReconstructionDeriv f t u h (t + h) = f (t + h) (u + h • f t u) := by
  simp [heunReconstructionDeriv, div_self hh]

@[simp]
theorem heunResidual_left (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    heunResidual f t u h t = 0 := by simp [heunResidual]

variable {f : ℝ → E → E} {S : Set E} {r' r'' : ℝ → E} {t h τ Mr : ℝ} {L : ℝ≥0} {u : E}

/-- Local bound on the Heun residual at `t + h` (`h > 0`): `‖r (t + h)‖ ≤ L * h * ‖k2 - k1‖ / 2`. -/
theorem norm_heunResidual_right_le_of_mem (hh : 0 < h) (hf : LipschitzOnWith L (f (t + h)) S)
    (heuler : u + h • f t u ∈ S) (hheun : heunReconstruction f t u h (t + h) ∈ S) :
    ‖heunResidual f t u h (t + h)‖ ≤ (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 := by
  rw [heunResidual, heunReconstructionDeriv_right f t u hh.ne']
  have hdist := hf.dist_le_mul (u + h • f t u) heuler (heunReconstruction f t u h (t + h)) hheun
  have hdiff : u + h • f t u - heunReconstruction f t u h (t + h) =
      -(h / 2) • (f (t + h) (u + h • f t u) - f t u) := by
    rw [heunReconstruction_right, ButcherTableau.heun_increment, smul_smul,
      show h * (1 / 2 : ℝ) = h / 2 by ring]; module
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ h / 2)] at hdist
  linarith

/-- Global version of `TauCeti.norm_heunResidual_right_le_of_mem`. -/
theorem norm_heunResidual_right_le (hh : 0 < h) (hf : LipschitzWith L (f (t + h))) :
    ‖heunResidual f t u h (t + h)‖ ≤ (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 :=
  norm_heunResidual_right_le_of_mem hh hf.lipschitzOnWith (mem_univ _) (mem_univ _)

/-- Meshwise residual certificate for piecewise Heun reconstructions along `oneStepSeq`. -/
theorem heunReconstruction_meshwise_error_le {y : ℝ → E} {a δ : ℝ} {h ε : ℕ → ℝ} {N : ℕ}
    (y₀ : E) (hh : ∀ n < N, 0 ≤ h n) (hf : ∀ τ ∈ Ico a (meshNode a h N), LipschitzWith L (f τ))
    (hy : ContinuousOn y (Icc a (meshNode a h N)))
    (hy' : ∀ τ ∈ Ico a (meshNode a h N), HasDerivWithinAt y (f τ (y τ)) (Ici τ) τ)
    (hres : ∀ n < N, 0 < h n → ∀ τ ∈ Ico (meshNode a h n) (meshNode a h (n + 1)),
      ‖heunResidual f (meshNode a h n) (oneStepSeq (ButcherTableau.heun.increment f) a h y₀ n)
        (h n) τ‖ ≤ ε n) (hinit : ‖y a - y₀‖ ≤ δ) :
    let Y := oneStepSeq (ButcherTableau.heun.increment f) a h y₀
    ∀ n < N, ∀ τ ∈ Icc (meshNode a h n) (meshNode a h (n + 1)),
      ‖y τ - heunReconstruction f (meshNode a h n) (Y n) (h n) τ‖ ≤
        gronwallBound (residualBudget δ L h ε n) L (ε n) (τ - meshNode a h n) := by
  intro Y
  have hpos : ∀ n τ, τ ∈ Ico (meshNode a h n) (meshNode a h (n + 1)) → 0 < h n := fun n τ hτ ↦ by
    have hlt := hτ.left.trans_lt hτ.right; rw [meshNode_succ] at hlt; linarith
  refine meshwise_reconstruction_error_le
    (U' := fun n ↦ heunReconstructionDeriv f (meshNode a h n) (Y n) (h n)) hh hf hy hy'
    (fun n _ ↦ (continuous_heunReconstruction f _ _ _).continuousOn)
    (fun n _ τ hτ ↦ (hasDerivAt_heunReconstruction f _ _ (hpos n τ hτ).ne' τ).hasDerivWithinAt)
    (fun n hn τ hτ ↦ hres n hn (hpos n τ hτ) τ hτ)
    (fun n _ ↦ by
      rw [heunReconstruction_left, meshNode_succ, heunReconstruction_right]
      dsimp only [Y]; rw [oneStepSeq_succ]) (by simpa [Y] using hinit)

variable [CompleteSpace E]

/-- Pointwise Heun residual bound on `[t, t + h]` from `‖r''‖ ≤ Mr`. -/
theorem norm_heunResidual_le (hh : 0 < h) (hτ : τ ∈ Icc t (t + h))
    (hr : ContinuousOn (heunResidual f t u h) (Icc t (t + h)))
    (hr' : ContinuousOn r' (Icc t (t + h)))
    (hderiv : ∀ s ∈ Ioo t (t + h), HasDerivWithinAt (heunResidual f t u h) (r' s) (Ioi s) s)
    (hderiv' : ∀ s ∈ Ioo t (t + h), HasDerivWithinAt r' (r'' s) (Ioi s) s)
    (hr'' : IntervalIntegrable r'' volume t (t + h)) (hMr : ∀ s ∈ Icc t (t + h), ‖r'' s‖ ≤ Mr) :
    ‖heunResidual f t u h τ‖ ≤
      ((τ - t) / h) * ‖heunResidual f t u h (t + h)‖ + (Mr / 2) * (τ - t) * (t + h - τ) := by
  simpa only [add_sub_cancel_left] using norm_le_of_eq_zero_left (lt_add_of_pos_right t hh) hτ
    (heunResidual_left f t u h) hr hr' hderiv hderiv' hr'' hMr

/-- Local uniform Heun residual envelope: `L * h * ‖k2 - k1‖ / 2 + Mr * h ^ 2 / 8`. -/
theorem norm_heunResidual_le_envelope_of_mem (hh : 0 < h) (hf : LipschitzOnWith L (f (t + h)) S)
    (heuler : u + h • f t u ∈ S) (hheun : heunReconstruction f t u h (t + h) ∈ S)
    (hr : ContinuousOn (heunResidual f t u h) (Icc t (t + h)))
    (hr' : ContinuousOn r' (Icc t (t + h)))
    (hderiv : ∀ s ∈ Ioo t (t + h), HasDerivWithinAt (heunResidual f t u h) (r' s) (Ioi s) s)
    (hderiv' : ∀ s ∈ Ioo t (t + h), HasDerivWithinAt r' (r'' s) (Ioi s) s)
    (hr'' : IntervalIntegrable r'' volume t (t + h)) (hMr : ∀ s ∈ Icc t (t + h), ‖r'' s‖ ≤ Mr) :
    ∀ τ ∈ Icc t (t + h), ‖heunResidual f t u h τ‖ ≤
      (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 + Mr * h ^ 2 / 8 := fun τ hτ ↦ by
  have hunif : ‖heunResidual f t u h τ‖ ≤ ‖heunResidual f t u h (t + h)‖ + Mr * h ^ 2 / 8 := by
    simpa only [add_sub_cancel_left] using norm_le_of_eq_zero_left_uniform
      (lt_add_of_pos_right t hh) hτ (heunResidual_left f t u h) hr hr' hderiv hderiv' hr'' hMr
  exact hunif.trans (add_le_add (norm_heunResidual_right_le_of_mem hh hf heuler hheun) le_rfl)

/-- Global version of `TauCeti.norm_heunResidual_le_envelope_of_mem`. -/
theorem norm_heunResidual_le_envelope (hh : 0 < h) (hf : LipschitzWith L (f (t + h)))
    (hr : ContinuousOn (heunResidual f t u h) (Icc t (t + h)))
    (hr' : ContinuousOn r' (Icc t (t + h)))
    (hderiv : ∀ s ∈ Ioo t (t + h), HasDerivWithinAt (heunResidual f t u h) (r' s) (Ioi s) s)
    (hderiv' : ∀ s ∈ Ioo t (t + h), HasDerivWithinAt r' (r'' s) (Ioi s) s)
    (hr'' : IntervalIntegrable r'' volume t (t + h)) (hMr : ∀ s ∈ Icc t (t + h), ‖r'' s‖ ≤ Mr) :
    ∀ τ ∈ Icc t (t + h), ‖heunResidual f t u h τ‖ ≤
      (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 + Mr * h ^ 2 / 8 :=
  norm_heunResidual_le_envelope_of_mem hh hf.lipschitzOnWith (mem_univ _) (mem_univ _) hr hr'
    hderiv hderiv' hr'' hMr

end HeunReconstruction

/-! ### Discharging the second-derivative bound for `C²` vector fields -/

section HeunC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def heunLift (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : ℝ × E :=
  (τ, heunReconstruction f t u h τ)

private noncomputable def heunLiftDeriv (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : ℝ × E :=
  (1, heunReconstructionDeriv f t u h τ)

private noncomputable def heunResDeriv (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : E :=
  (1 / h) • (f (t + h) (u + h • f t u) - f t u) -
    fderiv ℝ (Function.uncurry f) (heunLift f t u h τ) (heunLiftDeriv f t u h τ)

private noncomputable def heunResSecondDeriv (f : ℝ → E → E) (t : ℝ) (u : E) (h τ : ℝ) : E :=
  -(fderiv ℝ (fderiv ℝ (Function.uncurry f)) (heunLift f t u h τ)
      (heunLiftDeriv f t u h τ) (heunLiftDeriv f t u h τ) +
    fderiv ℝ (Function.uncurry f) (heunLift f t u h τ)
      (0, (1 / h) • (f (t + h) (u + h • f t u) - f t u)))

variable {f : ℝ → E → E} {Ω : Set (ℝ × E)} {S : Set E}
  {t h τ M1 M2 Kstage : ℝ} {L : ℝ≥0} {u : E}

private theorem hasDerivAt_heunResidual_of_contDiffOn (hh : h ≠ 0) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 (Function.uncurry f) Ω) (hγ : heunLift f t u h τ ∈ Ω) :
    HasDerivAt (heunResidual f t u h) (heunResDeriv f t u h τ) τ :=
  (hasDerivAt_heunReconstructionDeriv f t u h τ).sub
    (((hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hγ)).hasFDerivAt.comp_hasDerivAt
      τ ((hasDerivAt_id τ).prodMk (hasDerivAt_heunReconstruction f t u hh τ)))

private theorem hasDerivAt_heunResDeriv_of_contDiffOn (hh : h ≠ 0) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 (Function.uncurry f) Ω) (hγ : heunLift f t u h τ ∈ Ω) :
    HasDerivAt (heunResDeriv f t u h) (heunResSecondDeriv f t u h τ) τ := by
  have hDF := hF.fderiv_of_isOpen hΩ (m := 1) (by norm_num)
  have hlift : HasDerivAt (heunLift f t u h) (heunLiftDeriv f t u h τ) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_heunReconstruction f t u hh τ)
  have hlift' : HasDerivAt (heunLiftDeriv f t u h)
      (0, (1 / h) • (f (t + h) (u + h • f t u) - f t u)) τ :=
    (hasDerivAt_const τ (1 : ℝ)).prodMk (hasDerivAt_heunReconstructionDeriv f t u h τ)
  exact ((((hDF.differentiableOn (by simp)).differentiableAt
    (hΩ.mem_nhds hγ)).hasFDerivAt.comp_hasDerivAt τ hlift).clm_apply hlift').const_sub _

private theorem continuousOn_heunResSecondDeriv_of_contDiffOn (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    (hγ : ∀ τ ∈ Icc t (t + h), heunLift f t u h τ ∈ Ω) :
    ContinuousOn (heunResSecondDeriv f t u h) (Icc t (t + h)) := by
  have hDF := hF.fderiv_of_isOpen hΩ (m := 1) (by norm_num)
  have hLift : ContinuousOn (heunLift f t u h) (Icc t (t + h)) :=
    (continuous_id.prodMk (continuous_heunReconstruction f t u h)).continuousOn
  have hLift' : ContinuousOn (heunLiftDeriv f t u h) (Icc t (t + h)) :=
    (continuous_const.prodMk (by unfold heunReconstructionDeriv; fun_prop)).continuousOn
  exact ((((hDF.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hLift hγ).clm_apply hLift').clm_apply
    hLift' |>.add ((hDF.continuousOn.comp hLift hγ).clm_apply continuousOn_const)).neg

private theorem norm_heunLiftDeriv_le (hh : 0 < h) (hτ : τ ∈ Icc t (t + h))
    (hK : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ Kstage * h) :
    ‖heunLiftDeriv f t u h τ‖ ≤ 1 + ‖f t u‖ + Kstage * h := by
  have hfrac0 : 0 ≤ (τ - t) / h := div_nonneg (sub_nonneg.mpr hτ.left) hh.le
  have hfrac1 : (τ - t) / h ≤ 1 := (div_le_one hh).mpr (by linarith [hτ.right])
  have hU' : ‖heunReconstructionDeriv f t u h τ‖ ≤ ‖f t u‖ + Kstage * h := by
    unfold heunReconstructionDeriv
    have htri := norm_add_le (f t u) (((τ - t) / h) • (f (t + h) (u + h • f t u) - f t u))
    rw [norm_smul, Real.norm_of_nonneg hfrac0] at htri
    have hmul : (τ - t) / h * ‖f (t + h) (u + h • f t u) - f t u‖ ≤ 1 * (Kstage * h) := by gcongr
    linarith
  rw [heunLiftDeriv, Prod.norm_def, norm_one]
  exact max_le (by linarith [norm_nonneg (f t u), (norm_nonneg _).trans hK]) (by linarith [hU'])

private theorem norm_heunResSecondDeriv_le (hh : 0 < h) (hτ : τ ∈ Icc t (t + h))
    (hK : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ Kstage * h)
    (hM1 : ‖fderiv ℝ (Function.uncurry f) (heunLift f t u h τ)‖ ≤ M1)
    (hM2 : ‖iteratedFDeriv ℝ 2 (Function.uncurry f) (heunLift f t u h τ)‖ ≤ M2) :
    ‖heunResSecondDeriv f t u h τ‖ ≤ M2 * (1 + ‖f t u‖ + Kstage * h) ^ 2 + M1 * Kstage := by
  have hD2 : ‖fderiv ℝ (fderiv ℝ (Function.uncurry f)) (heunLift f t u h τ)‖ ≤ M2 := by
    rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hM2_nn : 0 ≤ M2 := (ContinuousLinearMap.opNorm_nonneg _).trans hD2
  have hM1_nn : 0 ≤ M1 := (ContinuousLinearMap.opNorm_nonneg _).trans hM1
  have hvel := norm_heunLiftDeriv_le hh hτ hK
  have hacc : ‖((0 : ℝ), (1 / h) • (f (t + h) (u + h • f t u) - f t u))‖ ≤ Kstage := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / h)]
    exact (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 1 / h)).trans (by field_simp; rfl)
  have hL := (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (heunLift f t u h τ)).le_opNorm
    (heunLiftDeriv f t u h τ)
  have h1 : ‖fderiv ℝ (fderiv ℝ (Function.uncurry f)) (heunLift f t u h τ)
        (heunLiftDeriv f t u h τ) (heunLiftDeriv f t u h τ)‖ ≤
      M2 * (1 + ‖f t u‖ + Kstage * h) ^ 2 := by
    have hstep := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg (heunLiftDeriv f t u h τ)))
    rw [mul_assoc, ← sq] at hstep; exact hstep.trans (by gcongr)
  have h2 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (Function.uncurry f) (heunLift f t u h τ))
    (0, (1 / h) • (f (t + h) (u + h • f t u) - f t u))).trans
    (mul_le_mul hM1 hacc (norm_nonneg _) hM1_nn)
  rw [heunResSecondDeriv, norm_neg]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

variable [CompleteSpace E]

/-- **Certified Heun residual bound for a `C²` vector field (local Lipschitz form).** -/
theorem norm_heunResidual_le_of_contDiffOn_of_mem (hh : 0 < h) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    (hγ : ∀ τ ∈ Icc t (t + h), (τ, heunReconstruction f t u h τ) ∈ Ω)
    (hf : LipschitzOnWith L (f (t + h)) S) (heuler : u + h • f t u ∈ S)
    (hheun : heunReconstruction f t u h (t + h) ∈ S)
    (hK : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ Kstage * h)
    (hM1 : ∀ τ ∈ Icc t (t + h),
      ‖fderiv ℝ (Function.uncurry f) (τ, heunReconstruction f t u h τ)‖ ≤ M1)
    (hM2 : ∀ τ ∈ Icc t (t + h),
      ‖iteratedFDeriv ℝ 2 (Function.uncurry f) (τ, heunReconstruction f t u h τ)‖ ≤ M2) :
    ∀ τ ∈ Icc t (t + h), ‖heunResidual f t u h τ‖ ≤
      (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 +
        (M2 * (1 + ‖f t u‖ + Kstage * h) ^ 2 + M1 * Kstage) * h ^ 2 / 8 := by
  have hd1 := fun s hs ↦ hasDerivAt_heunResidual_of_contDiffOn (f := f) (t := t) (u := u)
    hh.ne' hΩ hF (hγ s hs)
  have hd2 := fun s hs ↦ hasDerivAt_heunResDeriv_of_contDiffOn (f := f) (t := t) (u := u)
    hh.ne' hΩ hF (hγ s hs)
  exact norm_heunResidual_le_envelope_of_mem hh hf heuler hheun
    (fun s hs ↦ (hd1 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd2 s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd1 s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs ↦ (hd2 s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    ((continuousOn_heunResSecondDeriv_of_contDiffOn hΩ hF hγ).intervalIntegrable_of_Icc
      (le_add_of_nonneg_right hh.le))
    (fun s hs ↦ norm_heunResSecondDeriv_le hh hs hK (hM1 s hs) (hM2 s hs))

/-- Global Lipschitz version of `TauCeti.norm_heunResidual_le_of_contDiffOn_of_mem`. -/
theorem norm_heunResidual_le_of_contDiffOn (hh : 0 < h) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    (hγ : ∀ τ ∈ Icc t (t + h), (τ, heunReconstruction f t u h τ) ∈ Ω)
    (hf : LipschitzWith L (f (t + h))) (hK : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ Kstage * h)
    (hM1 : ∀ τ ∈ Icc t (t + h),
      ‖fderiv ℝ (Function.uncurry f) (τ, heunReconstruction f t u h τ)‖ ≤ M1)
    (hM2 : ∀ τ ∈ Icc t (t + h),
      ‖iteratedFDeriv ℝ 2 (Function.uncurry f) (τ, heunReconstruction f t u h τ)‖ ≤ M2) :
    ∀ τ ∈ Icc t (t + h), ‖heunResidual f t u h τ‖ ≤
      (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 +
        (M2 * (1 + ‖f t u‖ + Kstage * h) ^ 2 + M1 * Kstage) * h ^ 2 / 8 :=
  norm_heunResidual_le_of_contDiffOn_of_mem hh hΩ hF hγ hf.lipschitzOnWith (mem_univ _)
    (mem_univ _) hK hM1 hM2

/-- Pure quadratic Heun residual envelope from `TauCeti.norm_heunResidual_le_of_contDiffOn`. -/
theorem norm_heunResidual_le_sq_of_contDiffOn (hh : 0 < h) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 2 (Function.uncurry f) Ω)
    (hγ : ∀ τ ∈ Icc t (t + h), (τ, heunReconstruction f t u h τ) ∈ Ω)
    (hf : LipschitzWith L (f (t + h))) (hK : ‖f (t + h) (u + h • f t u) - f t u‖ ≤ Kstage * h)
    (hM1 : ∀ τ ∈ Icc t (t + h),
      ‖fderiv ℝ (Function.uncurry f) (τ, heunReconstruction f t u h τ)‖ ≤ M1)
    (hM2 : ∀ τ ∈ Icc t (t + h),
      ‖iteratedFDeriv ℝ 2 (Function.uncurry f) (τ, heunReconstruction f t u h τ)‖ ≤ M2) :
    ∀ τ ∈ Icc t (t + h), ‖heunResidual f t u h τ‖ ≤
      ((L : ℝ) * Kstage / 2 + (M2 * (1 + ‖f t u‖ + Kstage * h) ^ 2 + M1 * Kstage) / 8) * h ^ 2 :=
  fun τ hτ ↦ by
    have h1 := norm_heunResidual_le_of_contDiffOn hh hΩ hF hγ hf hK hM1 hM2 τ hτ
    have h2 : (L : ℝ) * h * ‖f (t + h) (u + h • f t u) - f t u‖ / 2 ≤
      (L : ℝ) * h * (Kstage * h) / 2 := by gcongr
    linarith

end HeunC2

/-! ### Exact checks and sharpness examples -/

section Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `f (τ, u) = τ • v`, the Heun reconstruction is exact for `h ≠ 0`. -/
theorem heunReconstruction_time_smul (v : E) (t : ℝ) (u : E) {h : ℝ} (hh : h ≠ 0) (τ : ℝ) :
    heunReconstruction (fun s _ ↦ s • v) t u h τ = u + ((τ ^ 2 - t ^ 2) / 2) • v := by
  unfold heunReconstruction
  have hdiff : (t + h) • v - t • v = h • v := by rw [add_smul, add_sub_cancel_left]
  rw [hdiff, smul_smul, smul_smul, add_assoc, ← add_smul]; congr 2; field_simp; ring

/-- For `f (τ, u) = τ • v`, the Heun residual vanishes identically (`h ≠ 0`). -/
theorem heunResidual_time_smul (v : E) (t : ℝ) (u : E) {h : ℝ} (hh : h ≠ 0) (τ : ℝ) :
    heunResidual (fun s _ ↦ s • v) t u h τ = 0 := by
  unfold heunResidual heunReconstructionDeriv
  have hdiff : (t + h) • v - t • v = h • v := by rw [add_smul, add_sub_cancel_left]
  rw [hdiff, smul_smul, div_mul_cancel₀ _ hh, ← add_smul, add_sub_cancel, sub_self]

/-- For `f (τ, u) = u` starting at `t = 0`, the Heun residual is `-(s ^ 2 / 2) • u` (`h ≠ 0`). -/
theorem heunResidual_id_zero (u : E) {h : ℝ} (hh : h ≠ 0) (s : ℝ) :
    heunResidual (fun _ v ↦ v) 0 u h s = -(s ^ 2 / 2) • u := by
  unfold heunResidual heunReconstructionDeriv heunReconstruction
  simp only [sub_zero, add_sub_cancel_left, smul_smul, div_mul_cancel₀ s hh,
    show s ^ 2 / (2 * h) * h = s ^ 2 / 2 by field_simp]
  module

/-- Scalar check for `f (τ, u) = u`, `t = 0`, `u = 1`: residual `-(s ^ 2 / 2)`, sup `h ^ 2 / 2`. -/
theorem heunResidual_id_real {h : ℝ} (hh : 0 < h) :
    (∀ s, heunResidual (fun _ (v : ℝ) ↦ v) 0 1 h s = -(s ^ 2 / 2)) ∧
      heunResidual (fun _ (v : ℝ) ↦ v) 0 1 h h = -(h ^ 2 / 2) ∧
      (∀ s ∈ Icc 0 h, ‖heunResidual (fun _ (v : ℝ) ↦ v) 0 1 h s‖ ≤ h ^ 2 / 2) ∧
      ‖heunResidual (fun _ (v : ℝ) ↦ v) 0 1 h h‖ = h ^ 2 / 2 := by
  have heq : ∀ s, heunResidual (fun _ (v : ℝ) ↦ v) 0 1 h s = -(s ^ 2 / 2) := fun s ↦ by
    simpa using heunResidual_id_zero (1 : ℝ) hh.ne' s
  refine ⟨heq, heq h, fun s hs ↦ ?_, by rw [heq h, norm_neg, Real.norm_of_nonneg (by positivity)]⟩
  rw [heq s, norm_neg, Real.norm_of_nonneg (by positivity)]; nlinarith [hs.left, hs.right]

/-- Sharpness of `TauCeti.norm_heunEulerPair_diff_le`: dropping `0 ≤ h` makes the bound false. -/
example : LipschitzWith (1 : ℝ≥0) (fun v : ℝ ↦ v) ∧ ‖(1 : ℝ) - 1‖ ≤ (-2 : ℝ) * (-1) ∧
    ((-2 : ℝ) + ((1 : ℝ≥0) : ℝ) * ‖(1 : ℝ)‖) * (-1 : ℝ) ^ 2 / 2 <
      ‖heunEulerPair.highOutput (fun _ (v : ℝ) ↦ v) 0 1 (-1) -
        heunEulerPair.lowOutput (fun _ (v : ℝ) ↦ v) 0 1 (-1)‖ := by
  refine ⟨LipschitzWith.id, by norm_num, by rw [heunEulerPair_diff]; norm_num⟩

/-- Sharpness of `TauCeti.norm_sub_linearInterp_le` on `[0, h]` for `r x = -(x ^ 2 / 2)`. -/
example {h : ℝ} (hh : 0 < h) (x : ℝ) (hx : x ∈ Icc 0 h) :
    ‖-(x ^ 2 / 2) - (((h - x) / (h - 0)) • (-(0 ^ 2 / 2)) +
        ((x - 0) / (h - 0)) • (-(h ^ 2 / 2)))‖ = 1 * (x - 0) * (h - x) / 2 := by
  have hval : -(x ^ 2 / 2) - (((h - x) / (h - 0)) • (-(0 ^ 2 / 2)) +
      ((x - 0) / (h - 0)) • (-(h ^ 2 / 2))) = x * (h - x) / 2 := by
    simp only [smul_eq_mul]; field_simp [hh.ne']; ring
  rw [hval, Real.norm_of_nonneg (div_nonneg (mul_nonneg hx.left (sub_nonneg.mpr hx.right))
    (by norm_num))]; ring

/-- Necessity of `r a = 0` in `TauCeti.norm_le_of_eq_zero_left`: `r x = 1` on `[0, 1]`, `M = 0`. -/
example : ((0 - 0 : ℝ) / (1 - 0)) * ‖(1 : ℝ)‖ + (0 / 2) * (0 - 0) * (1 - 0) < ‖(1 : ℝ)‖ := by
  norm_num

end Checks

end TauCeti
