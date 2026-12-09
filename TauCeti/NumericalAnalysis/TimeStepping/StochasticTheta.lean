/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Mean-square stability of the stochastic θ-method

For the linear test equation `du = r u dt + σ u dW`, the stochastic θ-method (the θ-Euler–Maruyama
method) with step `h`, driven by the increments `ΔB_n = B((n + 1) h) - B(n h)`, is

`(1 - θ r h) u_{n+1} = (1 + (1 - θ) r h + σ ΔB_n) u_n`,  `u_0 = x`.

The explicit Euler–Maruyama method is `θ = 0`, the drift-implicit (backward) method is `θ = 1`
and the trapezoidal method is `θ = 1 / 2`. Since `ΔB_n` is independent of `u_n`, with mean `0`
and second moment `h`, the second moments satisfy `E u_{n+1}² = R E u_n²` with the
**mean-square amplification factor**

`R = ((1 + (1 - θ) r h)² + σ² h) / (1 - θ r h)²`

(`TauCeti.thetaAmplification`). Hence `E u_n² = Rⁿ x²`, and for `x ≠ 0` and `h > 0` the second
moments tend to `0` if and only if `R < 1`, that is, if and only if
`r + σ² / 2 + (1 - 2 θ) r² h / 2 < 0`. The equation itself is mean-square stable if and only if
`r + σ² / 2 < 0`
(`ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_geometricBrownianMotion_iff`). The
trapezoidal method `θ = 1 / 2` reproduces this condition for every step with `1 - r h / 2 ≠ 0`,
every `θ ≥ 1 / 2` inherits it for every step, and the explicit method inherits it only under the
step restriction `h < -2 (r + σ² / 2) / r²`.

The second-moment identity uses only that the increments are independent with mean `0` and
second moment `h`; it is proved in that generality and then specialised to the increments of a
pre-Brownian motion.

## Main definitions

* `TauCeti.thetaAmplification r σ θ h`: the mean-square amplification factor `R`. It is the junk
  value `0` when `1 - θ r h = 0`.

## Main results

* `TauCeti.thetaAmplification_lt_one_iff`: for `h > 0` and `1 - θ r h ≠ 0`, `R < 1` if and only
  if `r + σ² / 2 + (1 - 2 θ) r² h / 2 < 0`.
* `TauCeti.tendsto_thetaAmplification_pow_mul_iff`: for `x ≠ 0`, `Rⁿ x² → 0` under the same
  condition.
* `TauCeti.thetaAmplification_zero_lt_one_iff`,
  `TauCeti.thetaAmplification_lt_one_of_half_le` and
  `TauCeti.thetaAmplification_half_lt_one_iff`: the explicit method, the methods with
  `θ ≥ 1 / 2`, and the trapezoidal method.
* `TauCeti.integral_sq_theta_eq_of_iIndepFun`: `E u_n² = Rⁿ x²` for independent increments with
  mean `0` and second moment `h`.
* `ProbabilityTheory.IsPreBrownianReal.integral_sq_theta_eq`: `E u_n² = Rⁿ x²` for Brownian
  increments.
* `ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_theta_iff`: mean-square stability of
  the θ-method driven by a Brownian motion.

## References

* G. J. Lord, C. E. Powell and T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Example 8.26, p. 335; (8.52) and Definition 8.27, p. 336;
  p. 337.
* P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §4.8, (8.10), p. 152, and §6.3, pp. 234–235.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped NNReal

namespace TauCeti

/-- The **mean-square amplification factor** `((1 + (1 - θ) r h)² + σ² h) / (1 - θ r h)²` of the
stochastic θ-method with step `h` for the linear test equation `du = r u dt + σ u dW`. It is the
junk value `0` when `1 - θ r h = 0`. -/
def thetaAmplification (r σ θ h : ℝ) : ℝ :=
  ((1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h) / (1 - θ * r * h) ^ 2

/-- The defining formula of `TauCeti.thetaAmplification`. -/
theorem thetaAmplification_def (r σ θ h : ℝ) :
    thetaAmplification r σ θ h =
      ((1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h) / (1 - θ * r * h) ^ 2 :=
  (rfl)

/-- With the step `0` the amplification factor is `1`. -/
@[simp]
theorem thetaAmplification_zero_step (r σ θ : ℝ) : thetaAmplification r σ θ 0 = 1 := by
  simp [thetaAmplification_def]

variable {r σ θ h x : ℝ}

/-- For a nonnegative step the amplification factor is nonnegative. -/
theorem thetaAmplification_nonneg (hh : 0 ≤ h) : 0 ≤ thetaAmplification r σ θ h := by
  rw [thetaAmplification_def]
  positivity

/-- **The mean-square stability condition of the θ-method.** For a positive step `h` with
`1 - θ r h ≠ 0`, the amplification factor is less than `1` if and only if
`r + σ² / 2 + (1 - 2 θ) r² h / 2 < 0`. -/
theorem thetaAmplification_lt_one_iff (hh : 0 < h) (hden : 1 - θ * r * h ≠ 0) :
    thetaAmplification r σ θ h < 1 ↔ r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2 < 0 := by
  have hsub : (1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h - (1 - θ * r * h) ^ 2 =
      2 * h * (r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2) := by ring
  rw [thetaAmplification_def, div_lt_one (by positivity), ← sub_neg, hsub]
  exact ⟨fun H ↦ neg_of_mul_neg_right H (by positivity),
    fun H ↦ mul_neg_of_pos_of_neg (by positivity) H⟩

/-- For `x ≠ 0`, a positive step `h` and `1 - θ r h ≠ 0`, the sequence `Rⁿ x²` of second moments
of the θ-method tends to `0` if and only if `r + σ² / 2 + (1 - 2 θ) r² h / 2 < 0`. -/
theorem tendsto_thetaAmplification_pow_mul_iff (hh : 0 < h) (hden : 1 - θ * r * h ≠ 0)
    (hx : x ≠ 0) :
    Tendsto (fun n : ℕ ↦ thetaAmplification r σ θ h ^ n * x ^ 2) atTop (𝓝 0) ↔
      r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2 < 0 := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hmul : Tendsto (fun n : ℕ ↦ thetaAmplification r σ θ h ^ n * x ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ thetaAmplification r σ θ h ^ n) atTop (𝓝 0) :=
    ⟨fun H ↦ by
      refine (zero_mul (x ^ 2)⁻¹ ▸ H.mul_const (x ^ 2)⁻¹).congr fun n ↦ ?_
      rw [mul_assoc, mul_inv_cancel₀ hx2, mul_one],
      fun H ↦ by simpa using H.mul_const (x ^ 2)⟩
  rw [hmul, tendsto_pow_atTop_nhds_zero_iff, abs_of_nonneg (thetaAmplification_nonneg hh.le),
    thetaAmplification_lt_one_iff hh hden]

/-- **The explicit Euler–Maruyama method** (`θ = 0`) is mean-square stable if and only if
`h < -2 (r + σ² / 2) / r²`. When `r + σ² / 2 < 0` this is a genuine step restriction; when
`r = 0` both sides are false. -/
theorem thetaAmplification_zero_lt_one_iff (hh : 0 < h) :
    thetaAmplification r σ 0 h < 1 ↔ h < -2 * (r + σ ^ 2 / 2) / r ^ 2 := by
  rw [thetaAmplification_lt_one_iff hh (by simp)]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [show (0 : ℝ) ^ 2 = 0 by norm_num, div_zero]
    constructor <;> intro H <;> nlinarith [sq_nonneg σ]
  · rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro H <;> linarith

/-- **Methods with `θ ≥ 1 / 2`** are mean-square stable for every positive step whenever the
equation is, that is, whenever `r + σ² / 2 < 0`. -/
theorem thetaAmplification_lt_one_of_half_le (hθ : 1 / 2 ≤ θ) (hh : 0 < h)
    (hrσ : r + σ ^ 2 / 2 < 0) : thetaAmplification r σ θ h < 1 := by
  have hr : r < 0 := by nlinarith [sq_nonneg σ]
  have hden : 0 < 1 - θ * r * h := by nlinarith [mul_pos hh (neg_pos.2 hr)]
  rw [thetaAmplification_lt_one_iff hh hden.ne']
  nlinarith [sq_nonneg r, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * θ - 1)
    (sq_nonneg r)) hh.le]

/-- **The trapezoidal method** (`θ = 1 / 2`) is mean-square stable if and only if the equation
is, that is, if and only if `r + σ² / 2 < 0`, provided `1 - r h / 2 ≠ 0`. -/
theorem thetaAmplification_half_lt_one_iff (hh : 0 < h) (hden : 1 - r * h / 2 ≠ 0) :
    thetaAmplification r σ (1 / 2) h < 1 ↔ r + σ ^ 2 / 2 < 0 := by
  rw [thetaAmplification_lt_one_iff hh (by convert hden using 1; ring)]
  norm_num

section SecondMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The iterates of `c u (n + 1) = a n u n` with `c ≠ 0` are `u n = u 0 ∏_{k < n} a k / c`. -/
private lemma eq_mul_prod_div_of_mul_succ_eq {c : ℝ} (hc : c ≠ 0) {a u : ℕ → ℝ}
    (hu : ∀ n, c * u (n + 1) = a n * u n) (n : ℕ) :
    u n = u 0 * ∏ k ∈ range n, a k / c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : u (n + 1) = u n * (a n / c) := by
      rw [mul_div_assoc', eq_div_iff hc]
      linear_combination hu n
    rw [hsucc, ih, prod_range_succ, mul_assoc]

/-- For `ξ` with mean `0` and second moment `h`, `E ((a + σ ξ) / c)² = (a² + σ² h) / c²`. -/
private lemma integral_sq_add_mul_div [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hmean : ∫ ω, ξ ω ∂P = 0) (hvar : ∫ ω, ξ ω ^ 2 ∂P = h) (a c : ℝ) :
    ∫ ω, ((a + σ * ξ ω) / c) ^ 2 ∂P = (a ^ 2 + σ ^ 2 * h) / c ^ 2 := by
  have h1 : Integrable ξ P := hξ.integrable one_le_two
  have h2 : Integrable (fun ω ↦ ξ ω ^ 2) P := hξ.integrable_sq
  have hexp : ∀ ω, ((a + σ * ξ ω) / c) ^ 2 =
      (c ^ 2)⁻¹ * (a ^ 2 + ((2 * a * σ) * ξ ω + σ ^ 2 * ξ ω ^ 2)) := fun ω ↦ by ring
  have hi : Integrable (fun ω ↦ 2 * a * σ * ξ ω + σ ^ 2 * ξ ω ^ 2) P :=
    (h1.const_mul _).add (h2.const_mul _)
  simp_rw [hexp]
  rw [integral_const_mul, integral_add (integrable_const _) hi,
    integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const, integral_const_mul, integral_const_mul, hmean, hvar]
  simp
  ring

/-- **Second moments of the θ-method.** Let `ξ` be independent square-integrable increments with
mean `0` and second moment `h`, and let `U` satisfy
`(1 - θ r h) U (n + 1) = (1 + (1 - θ) r h + σ ξ n) U n` with `U 0 = x` and `1 - θ r h ≠ 0`.
Then `E (U n)² = Rⁿ x²`, with `R` the amplification factor `TauCeti.thetaAmplification`. -/
theorem integral_sq_theta_eq_of_iIndepFun {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hξL2 : ∀ n, MemLp (ξ n) 2 P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    (hvar : ∀ n, ∫ ω, ξ n ω ^ 2 ∂P = h) (hden : 1 - θ * r * h ≠ 0) {U : ℕ → Ω → ℝ}
    (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * ξ n ω) * U n ω) (n : ℕ) :
    ∫ ω, U n ω ^ 2 ∂P = thetaAmplification r σ θ h ^ n * x ^ 2 := by
  have := hξ.isProbabilityMeasure
  set g : ℝ → ℝ := fun y ↦ ((1 + (1 - θ) * r * h + σ * y) / (1 - θ * r * h)) ^ 2 with hg
  have hU : ∀ ω, U n ω ^ 2 = x ^ 2 * ∏ k : Fin n, g (ξ k ω) := fun ω ↦ by
    rw [eq_mul_prod_div_of_mul_succ_eq hden (u := (U · ω)) (fun n ↦ hstep n ω) n, hinit, mul_pow,
      ← prod_pow, prod_range]
  simp_rw [hU]
  rw [integral_const_mul, (hξ.precomp Fin.val_injective).integral_fun_prod_comp (f := fun _ ↦ g)
    (fun k ↦ (hξL2 k).aestronglyMeasurable.aemeasurable)
    (fun _ ↦ (by fun_prop : Continuous g).aestronglyMeasurable)]
  simp_rw [hg, integral_sq_add_mul_div (hξL2 _) (hmean _) (hvar _)]
  rw [prod_const, card_univ, Fintype.card_fin, thetaAmplification_def, mul_comm]

end SecondMoment

end TauCeti

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {r σ θ x : ℝ}

/-- **Second moments of the θ-method driven by a Brownian motion.** If
`(1 - θ r h) U (n + 1) = (1 + (1 - θ) r h + σ (B ((n + 1) h) - B (n h))) U n` with `U 0 = x` and
`1 - θ r h ≠ 0`, then `E (U n)² = Rⁿ x²`, with `R` the amplification factor
`TauCeti.thetaAmplification`. -/
theorem integral_sq_theta_eq (hB : IsPreBrownianReal B P) (h : ℝ≥0)
    (hden : 1 - θ * r * h ≠ 0) {U : ℕ → Ω → ℝ} (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) (n : ℕ) :
    ∫ ω, U n ω ^ 2 ∂P = thetaAmplification r σ θ h ^ n * x ^ 2 := by
  have hmono : Monotone fun n : ℕ ↦ (n : ℝ≥0) * h := fun m n hmn ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (zero_le (a := h))
  refine integral_sq_theta_eq_of_iIndepFun (hB.hasIndepIncrements.nat hmono) (fun n ↦ ?_)
    (fun n ↦ ?_) (fun n ↦ ?_) hden hinit hstep n
  · simpa using hB.memLp_pow_sub (n * h) ((n + 1 : ℕ) * h) 1 ENNReal.ofNat_ne_top
  · rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _), hB.integral_eval,
      hB.integral_eval, sub_zero]
  · rw [hB.integral_sq_sub_of_le (hmono n.le_succ)]
    push_cast
    ring

/-- **Mean-square stability of the θ-method driven by a Brownian motion.** For a positive step
`h`, `x ≠ 0` and `1 - θ r h ≠ 0`, the second moments `E (U n)²` of the θ-method tend to `0` if and
only if `r + σ² / 2 + (1 - 2 θ) r² h / 2 < 0`. -/
theorem tendsto_integral_sq_theta_iff (hB : IsPreBrownianReal B P) {h : ℝ≥0} (hh : 0 < h)
    (hx : x ≠ 0) (hden : 1 - θ * r * h ≠ 0) {U : ℕ → Ω → ℝ} (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) :
    Tendsto (fun n ↦ ∫ ω, U n ω ^ 2 ∂P) atTop (𝓝 0) ↔
      r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2 < 0 := by
  simp_rw [hB.integral_sq_theta_eq h hden hinit hstep]
  exact tendsto_thetaAmplification_pow_mul_iff (NNReal.coe_pos.2 hh) hden hx

end ProbabilityTheory.IsPreBrownianReal
