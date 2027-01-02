/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Rational
public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Uniform bounds for the zero-balanced logarithmic series

This file proves two uniform estimates:

* **Uniform digamma control.** For `a ∈ [1/4, 1]` and `k ≥ 1`,
  `0 ≤ ψ(k + 1) - ψ(k + a) ≤ ψ(2) - ψ(5/4)`, and the difference decreases in both `k` and
  `a`.  The endpoint value is explicit: `ψ(2) - ψ(5/4) = π / 2 + 3 log 2 - 3`.
* **Uniform zero-balanced remainder.** For fixed `M₀ > 0`, `N ≥ 2`, `a ∈ [0, 1]` for the raw
  tail and `a ∈ [1/4, 1]` for the normalized tail, and `‖x‖ ≤ exp (-(M₀ N))`, the `k ≥ 1`
  tail `zeroBalancedTail a x = ∑_{k ≥ 1} zeroBalancedTerm a x k` and its variation in `a` are
  `O_{M₀}(‖x‖ (1 + ‖log x‖))`, uniformly in `a` and `N`.  The `a`-variation is the finite
  difference bound `‖tail a x - tail b x‖ ≤ C |a - b| ‖x‖ (1 + ‖log x‖)`, which gives the
  factor `1/N` when comparing `a₊ - a₋ = 1/N`; no differentiability in `a` is claimed.

The proofs use the existing series and tail estimates
`norm_tsum_zeroBalancedTerm_succ_le` and `norm_tsum_zeroBalancedTerm_succ_sub_le` from
`ZeroBalanced/Basic.lean`, the monotonicity of `Real.digamma` and
`Real.digamma_add_one_sub_digamma_add_le` from `GaussSeries.lean`, the rational digamma
values of `Gamma/Digamma/Rational.lean`, and a uniform prefactor analysis:
`Real.analyticAt_Gamma` gives analyticity of `a ↦ Γ(2a)/Γ(a)²` on `[1/4, 1]`, whence
continuity bounds it on the compact interval and `ContDiffOn.exists_lipschitzOnWith` yields
the Lipschitz estimate.

## Main results

* `Real.digamma_five_quarters`, `Real.digamma_two_sub_digamma_five_quarters`: the endpoint
  values, derived from the existing `Real.digamma_one_quarter` in
  `Gamma/Digamma/Rational.lean`.
* `TauCeti.zero_balanced_digamma_bounds`: uniform digamma control.
* `Complex.zeroBalancedTail`: the raw `k ≥ 1` term tail; `Complex.zeroBalancedPrefactor` and
  `Complex.zeroBalancedSeriesTail`: the prefactor `Γ(2a)/Γ(a)²` and the normalized series
  tail, with defining equations `Complex.zeroBalancedTail_def`,
  `Complex.zeroBalancedPrefactor_def` and `Complex.zeroBalancedSeriesTail_def`.
* `TauCeti.zeroBalancedTail_uniform_bound`, `TauCeti.zeroBalancedTail_uniform_sub_bound`:
  raw term-tail bounds; `TauCeti.zeroBalancedSeriesTail_uniform_bound`: normalized tail bound;
  `TauCeti.zeroBalancedPrefactor_lipschitz` and
  `TauCeti.zeroBalancedSeriesTail_uniform_sub_bound`: normalized finite-difference bounds.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), Lemma 5.2.9, p. 676.
* NIST DLMF, 5.4.12, 5.7.6, 5.15.6, 5.15.7.
-/

public section

open Complex Filter Metric Set Topology
open scoped Nat Topology

namespace TauCeti

/-! ### Explicit endpoint and uniform digamma control -/

/-- **Uniform digamma coefficient bound.** For `a ∈ [1/4, 1]` and `k ≥ 1`,
`0 ≤ ψ(k + 1) - ψ(k + a) ≤ ψ(2) - ψ(5/4) = π/2 + 3 log 2 - 3`. -/
theorem zero_balanced_digamma_bounds {a : ℝ} (ha0 : 1 / 4 ≤ a) (ha1 : a ≤ 1) {k : ℝ}
    (hk : 1 ≤ k) :
    0 ≤ Real.digamma (k + 1) - Real.digamma (k + a) ∧
      Real.digamma (k + 1) - Real.digamma (k + a) ≤
        Real.pi / 2 + 3 * Real.log 2 - 3 := by
  have hmono : Real.digamma (k + a) ≤ Real.digamma (k + 1) :=
    Real.monotoneOn_digamma (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith))
      (by linarith)
  have hle : Real.digamma (k + 1) - Real.digamma (k + a) ≤
      Real.digamma ((1 : ℝ) + 1) - Real.digamma ((1 : ℝ) + 1 / 4) :=
    Real.digamma_add_one_sub_digamma_add_le (x := (1 : ℝ)) (x' := k)
      (a := (1 / 4 : ℝ)) (a' := a) (by norm_num) (by norm_num) hk ha0
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at hle
  rw [Real.digamma_two_sub_digamma_five_quarters] at hle
  exact ⟨by linarith, hle⟩

end TauCeti

namespace Complex

/-- The `k ≥ 1` part of the zero-balanced logarithmic series. -/
noncomputable def zeroBalancedTail (a x : ℂ) : ℂ :=
  ∑' k : ℕ, TauCeti.zeroBalancedTerm a x (k + 1)

/-- The Gamma prefactor `Γ(2a)/Γ(a)²` of the zero-balanced series. -/
noncomputable def zeroBalancedPrefactor (a : ℂ) : ℂ :=
  Gamma (2 * a) / Gamma a ^ 2

/-- The normalized `k ≥ 1` tail of the zero-balanced series:
`(Γ(2a)/Γ(a)²) * zeroBalancedTail a x`. -/
noncomputable def zeroBalancedSeriesTail (a x : ℂ) : ℂ :=
  zeroBalancedPrefactor a * zeroBalancedTail a x

/-- Defining equation for `zeroBalancedTail`. -/
theorem zeroBalancedTail_def (a x : ℂ) :
    zeroBalancedTail a x = ∑' k : ℕ, TauCeti.zeroBalancedTerm a x (k + 1) := (rfl)

/-- Defining equation for `zeroBalancedPrefactor`. -/
theorem zeroBalancedPrefactor_def (a : ℂ) :
    zeroBalancedPrefactor a = Gamma (2 * a) / Gamma a ^ 2 := (rfl)

/-- Defining equation for `zeroBalancedSeriesTail`. -/
theorem zeroBalancedSeriesTail_def (a x : ℂ) :
    zeroBalancedSeriesTail a x = zeroBalancedPrefactor a * zeroBalancedTail a x := (rfl)

end Complex

namespace TauCeti

/-- The real prefactor `Γ(2a)/Γ(a)²`. -/
private noncomputable def prefactorReal (a : ℝ) : ℝ :=
  Real.Gamma (2 * a) / (Real.Gamma a) ^ 2

private lemma zeroBalancedPrefactor_eq_ofReal (a : ℝ) :
    Complex.zeroBalancedPrefactor (a : ℂ) = (prefactorReal a : ℂ) := by
  have h2 : (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.zeroBalancedPrefactor_def, prefactorReal, h2, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal]
  push_cast
  ring

/-- The real prefactor is analytic at every positive argument. -/
private lemma analyticAt_prefactorReal {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℝ prefactorReal a := by
  have hA : AnalyticAt ℝ (fun x : ℝ => Real.Gamma (2 * x)) a := by
    have h := Real.analyticAt_Gamma (s := 2 * a)
      (Real.ne_neg_natCast_of_pos (by linarith : (0 : ℝ) < 2 * a))
    simpa [Function.comp_def] using h.comp (analyticAt_const.mul analyticAt_id)
  have hB : AnalyticAt ℝ Real.Gamma a := Real.analyticAt_Gamma (Real.ne_neg_natCast_of_pos ha)
  exact hA.div (hB.pow 2) (pow_ne_zero 2 (Real.Gamma_pos_of_pos ha).ne')

/-- The prefactor `Γ(2a)/Γ(a)²` is uniformly bounded by a positive constant on
`a ∈ [1/4, 1]` (the image of the compact interval under the real prefactor is bounded; the
prefactor is analytic on `(0, ∞)`). -/
theorem zeroBalancedPrefactor_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 / 4 ≤ a → a ≤ 1 →
      ‖Complex.zeroBalancedPrefactor (a : ℂ)‖ ≤ C := by
  have hcont : ContinuousOn prefactorReal (Icc (1 / 4 : ℝ) 1) := fun a ha =>
    (analyticAt_prefactorReal (by linarith [ha.1])).continuousAt.continuousWithinAt
  obtain ⟨C, hC0, hC⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C, hC0, fun a ha0 ha1 => ?_⟩
  rw [zeroBalancedPrefactor_eq_ofReal, Complex.norm_real]
  exact hC (prefactorReal a) (Set.mem_image_of_mem prefactorReal ⟨ha0, ha1⟩)

/-- Exponential cutoff and uniform denominator comparison for the raw tail bounds: for
`M₀ > 0`, `N ≥ 2` and `‖x‖ ≤ exp (-(M₀ N))`, one has `‖x‖ < 1` and, for every exponent `m : ℕ`,
`‖x‖ / (1 - ‖x‖) ^ m ≤ ‖x‖ / (1 - exp (-(2 M₀))) ^ m`. -/
private lemma exp_cutoff_and_div_bound {M₀ : ℝ} (hM₀ : 0 < M₀) {N : ℕ} (hN : 2 ≤ N) {x : ℂ}
    (hx : ‖x‖ ≤ Real.exp (-(M₀ * (N : ℝ)))) :
    ‖x‖ < 1 ∧ ∀ m : ℕ, ‖x‖ / (1 - ‖x‖) ^ m ≤
      ‖x‖ / (1 - Real.exp (-(2 * M₀))) ^ m := by
  have he : Real.exp (-(2 * M₀)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hxle : ‖x‖ ≤ Real.exp (-(2 * M₀)) :=
    hx.trans (Real.exp_le_exp.mpr (by nlinarith))
  refine ⟨hxle.trans_lt he, fun m => ?_⟩
  have hbase : 1 - Real.exp (-(2 * M₀)) ≤ 1 - ‖x‖ := by linarith
  have hden : 0 < 1 - Real.exp (-(2 * M₀)) := by linarith
  have hpow : (1 - Real.exp (-(2 * M₀))) ^ m ≤ (1 - ‖x‖) ^ m :=
    pow_le_pow_left₀ hden.le hbase m
  exact div_le_div_of_nonneg_left (norm_nonneg x) (pow_pos hden m) hpow

/-- **Uniform tail bound.** For fixed `M₀ > 0`, on `a ∈ [0, 1]`, `N ≥ 2`, and
`‖x‖ ≤ exp (-(M₀ N))`, the raw `k ≥ 1` term tail is bounded by `C(M₀) ‖x‖ (1 + ‖log x‖)`
for some positive constant `C(M₀)` depending only on `M₀`; the proof's witness
`2 / (1 - exp (-(2 M₀)))` is not exposed by the statement. -/
theorem zeroBalancedTail_uniform_bound {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∀ x : ℂ, ‖x‖ ≤ Real.exp (-(M₀ * N)) →
        ‖Complex.zeroBalancedTail (a : ℂ) x‖ ≤ C * ‖x‖ * (1 + ‖Complex.log x‖) := by
  have he : Real.exp (-(2 * M₀)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨2 / (1 - Real.exp (-(2 * M₀))), by positivity, ?_⟩
  intro N hN a ha0 ha1 x hxN
  obtain ⟨hxlt, hdiv⟩ := exp_cutoff_and_div_bound hM₀ hN hxN
  have hmain := norm_tsum_zeroBalancedTerm_succ_le (a := a) (x := x) ha0 ha1 hxlt
  have hmain' : ‖Complex.zeroBalancedTail (a : ℂ) x‖ ≤
      ‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2) := by
    simpa [Complex.zeroBalancedTail_def] using hmain
  have hL : ‖Complex.log x‖ + 2 ≤ 2 * (1 + ‖Complex.log x‖) := by
    nlinarith [norm_nonneg (Complex.log x)]
  have hfrac : ‖x‖ / (1 - ‖x‖) ≤ ‖x‖ / (1 - Real.exp (-(2 * M₀))) := by
    simpa using hdiv 1
  calc ‖Complex.zeroBalancedTail (a : ℂ) x‖
      ≤ ‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2) := hmain'
    _ ≤ ‖x‖ / (1 - Real.exp (-(2 * M₀))) * (2 * (1 + ‖Complex.log x‖)) :=
        mul_le_mul hfrac hL (by positivity) (by positivity)
    _ = (2 / (1 - Real.exp (-(2 * M₀)))) * ‖x‖ * (1 + ‖Complex.log x‖) := by ring

/-- **Uniform finite-difference control.** For fixed `M₀ > 0`, `N ≥ 2`, `a, b ∈ [0, 1]`, and
`‖x‖ ≤ exp (-(M₀ N))`, the `a`-variation of the raw `k ≥ 1` tail is bounded by
`C(M₀) |a - b| ‖x‖ (1 + ‖log x‖)` for some positive `C(M₀)` depending only on `M₀`; the
proof's witness `8 / (1 - exp (-(2 M₀)))²` is not exposed by the statement. -/
theorem zeroBalancedTail_uniform_sub_bound {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 →
      0 ≤ b → b ≤ 1 → ∀ x : ℂ, ‖x‖ ≤ Real.exp (-(M₀ * N)) →
        ‖Complex.zeroBalancedTail (a : ℂ) x - Complex.zeroBalancedTail (b : ℂ) x‖ ≤
          C * |a - b| * ‖x‖ * (1 + ‖Complex.log x‖) := by
  have he : Real.exp (-(2 * M₀)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨8 / (1 - Real.exp (-(2 * M₀))) ^ 2, by positivity, ?_⟩
  intro N hN a b ha0 ha1 hb0 hb1 x hxN
  obtain ⟨hxlt, hdiv⟩ := exp_cutoff_and_div_bound hM₀ hN hxN
  have hmain := norm_tsum_zeroBalancedTerm_succ_sub_le (a := a) (b := b) (x := x)
    ha0 ha1 hb0 hb1 hxlt
  have hmain' : ‖Complex.zeroBalancedTail (a : ℂ) x - Complex.zeroBalancedTail (b : ℂ) x‖ ≤
      2 * (‖Complex.log x‖ + 4) * |a - b| * (‖x‖ / (1 - ‖x‖) ^ 2) := by
    simpa [Complex.zeroBalancedTail_def] using hmain
  have hL : ‖Complex.log x‖ + 4 ≤ 4 * (1 + ‖Complex.log x‖) := by
    nlinarith [norm_nonneg (Complex.log x)]
  have h2 : 2 * (‖Complex.log x‖ + 4) ≤ 2 * (4 * (1 + ‖Complex.log x‖)) :=
    mul_le_mul_of_nonneg_left hL zero_le_two
  have hstep : 2 * (‖Complex.log x‖ + 4) * |a - b| ≤
      2 * (4 * (1 + ‖Complex.log x‖)) * |a - b| :=
    mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  calc ‖Complex.zeroBalancedTail (a : ℂ) x - Complex.zeroBalancedTail (b : ℂ) x‖
      ≤ 2 * (‖Complex.log x‖ + 4) * |a - b| * (‖x‖ / (1 - ‖x‖) ^ 2) := hmain'
    _ ≤ 2 * (4 * (1 + ‖Complex.log x‖)) * |a - b| *
          (‖x‖ / (1 - Real.exp (-(2 * M₀))) ^ 2) :=
        mul_le_mul hstep (hdiv 2) (by positivity) (by positivity)
    _ = (8 / (1 - Real.exp (-(2 * M₀))) ^ 2) * |a - b| * ‖x‖ *
          (1 + ‖Complex.log x‖) := by ring

/-- **Uniform normalized tail bound.** For fixed `M₀ > 0`, `N ≥ 2`, `a ∈ [1/4, 1]` and
`‖x‖ ≤ exp (-(M₀ N))`, the normalized series tail is bounded by `C(M₀) ‖x‖ (1 + ‖log x‖)` for
some positive `C(M₀)` depending only on `M₀`; the proof takes the product of a prefactor bound
with the raw tail witness, which the statement does not expose. -/
theorem zeroBalancedSeriesTail_uniform_bound {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a : ℝ, 1 / 4 ≤ a → a ≤ 1 →
      ∀ x : ℂ, ‖x‖ ≤ Real.exp (-(M₀ * N)) →
        ‖Complex.zeroBalancedSeriesTail (a : ℂ) x‖ ≤ C * ‖x‖ * (1 + ‖Complex.log x‖) := by
  obtain ⟨Cp, hCp0, hCp⟩ := zeroBalancedPrefactor_norm_bound
  obtain ⟨Ct, hCt0, hCt⟩ := zeroBalancedTail_uniform_bound hM₀
  refine ⟨Cp * Ct, mul_pos hCp0 hCt0, ?_⟩
  intro N hN a ha0 ha1 x hxN
  have hraw := hCt N hN a (by linarith) (by linarith) x hxN
  have hP := hCp a ha0 ha1
  calc ‖Complex.zeroBalancedSeriesTail (a : ℂ) x‖
      = ‖Complex.zeroBalancedPrefactor (a : ℂ)‖ * ‖Complex.zeroBalancedTail (a : ℂ) x‖ := by
        rw [Complex.zeroBalancedSeriesTail_def, norm_mul]
    _ ≤ Cp * (Ct * ‖x‖ * (1 + ‖Complex.log x‖)) :=
        mul_le_mul hP hraw (norm_nonneg _) hCp0.le
    _ = (Cp * Ct) * ‖x‖ * (1 + ‖Complex.log x‖) := by ring

/-! ### Normalized series-tail Lipschitz control -/

/-- The complex prefactor is `L`-Lipschitz on `[1/4, 1]`, i.e.
`‖P a - P b‖ ≤ L |a - b|`. This is a finite-difference bound for the real prefactor, obtained
from `ContDiffOn.exists_lipschitzOnWith`; it is not a derivative statement. -/
theorem zeroBalancedPrefactor_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ 1 → 1 / 4 ≤ b → b ≤ 1 →
      ‖Complex.zeroBalancedPrefactor (a : ℂ) - Complex.zeroBalancedPrefactor (b : ℂ)‖ ≤
        L * |a - b| := by
  have hf : ContDiffOn ℝ 1 prefactorReal (Icc (1 / 4 : ℝ) 1) := fun a ha =>
    (analyticAt_prefactorReal (by linarith [ha.1])).contDiffAt.contDiffWithinAt
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro a b ha0 ha1 hb0 hb1
  have h := hK.dist_le_mul a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩
  rw [zeroBalancedPrefactor_eq_ofReal, zeroBalancedPrefactor_eq_ofReal]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [Real.dist_eq, abs_sub_comm] using h

/-- **Normalized series-tail Lipschitz bound.** For fixed `M₀ > 0`, `N ≥ 2`, `a, b ∈ [1/4, 1]`
and `‖x‖ ≤ exp (-(M₀ N))`,
`‖zeroBalancedSeriesTail a x - zeroBalancedSeriesTail b x‖ ≤ C(M₀) |a - b| ‖x‖ (1 + ‖log x‖)`
for some positive `C(M₀)` depending only on `M₀`; the proof combines the prefactor Lipschitz and
norm bounds with the raw tail bounds, and the statement does not expose the constant. -/
theorem zeroBalancedSeriesTail_uniform_sub_bound {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℝ, 1 / 4 ≤ a → a ≤ 1 →
      1 / 4 ≤ b → b ≤ 1 → ∀ x : ℂ, ‖x‖ ≤ Real.exp (-(M₀ * N)) →
        ‖Complex.zeroBalancedSeriesTail (a : ℂ) x - Complex.zeroBalancedSeriesTail (b : ℂ) x‖ ≤
          C * |a - b| * ‖x‖ * (1 + ‖Complex.log x‖) := by
  obtain ⟨Lp, hLp0, hLp⟩ := zeroBalancedPrefactor_lipschitz
  obtain ⟨Cp, hCp0, hCp⟩ := zeroBalancedPrefactor_norm_bound
  obtain ⟨B, hB0, hB⟩ := zeroBalancedTail_uniform_bound hM₀
  obtain ⟨Ct, hCt0, hCt⟩ := zeroBalancedTail_uniform_sub_bound hM₀
  refine ⟨Cp * Ct + Lp * B, by positivity, ?_⟩
  intro N hN a b ha0 ha1 hb0 hb1 x hxN
  have hTdiff := hCt N hN a b (by linarith) (by linarith) (by linarith) (by linarith) x hxN
  have hTb := hB N hN b (by linarith) (by linarith) x hxN
  have hP := hCp a ha0 ha1
  have hPdiff := hLp a b ha0 ha1 hb0 hb1
  rw [Complex.zeroBalancedSeriesTail_def, Complex.zeroBalancedSeriesTail_def]
  have hrem : ‖Complex.zeroBalancedPrefactor (a : ℂ) * Complex.zeroBalancedTail (b : ℂ) x -
      Complex.zeroBalancedPrefactor (b : ℂ) * Complex.zeroBalancedTail (b : ℂ) x‖ =
      ‖Complex.zeroBalancedPrefactor (a : ℂ) - Complex.zeroBalancedPrefactor (b : ℂ)‖ *
        ‖Complex.zeroBalancedTail (b : ℂ) x‖ := by
    rw [← sub_mul, norm_mul]
  calc ‖Complex.zeroBalancedPrefactor (a : ℂ) * Complex.zeroBalancedTail (a : ℂ) x -
        Complex.zeroBalancedPrefactor (b : ℂ) * Complex.zeroBalancedTail (b : ℂ) x‖
      ≤ ‖Complex.zeroBalancedPrefactor (a : ℂ)‖ *
            ‖Complex.zeroBalancedTail (a : ℂ) x - Complex.zeroBalancedTail (b : ℂ) x‖ +
          ‖Complex.zeroBalancedPrefactor (a : ℂ) * Complex.zeroBalancedTail (b : ℂ) x -
            Complex.zeroBalancedPrefactor (b : ℂ) * Complex.zeroBalancedTail (b : ℂ) x‖ :=
        norm_mul_sub_le_left _ _ _ _
    _ ≤ Cp * (Ct * |a - b| * ‖x‖ * (1 + ‖Complex.log x‖)) +
          (Lp * |a - b|) * (B * ‖x‖ * (1 + ‖Complex.log x‖)) := by
        rw [hrem]
        exact add_le_add (mul_le_mul hP hTdiff (norm_nonneg _) hCp0.le)
          (mul_le_mul hPdiff hTb (norm_nonneg _) (mul_nonneg hLp0 (abs_nonneg _)))
    _ = (Cp * Ct + Lp * B) * |a - b| * ‖x‖ * (1 + ‖Complex.log x‖) := by ring

end TauCeti
