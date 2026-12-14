/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Mean-square stability of the stochastic θ-method

For the linear test equation `du = r u dt + σ u dW` with step `h ≥ 0`, the stochastic θ-method
(θ-Euler–Maruyama method) driven by a Brownian motion `B` reads
`(1 - θ r h) u_{n+1} = (1 + (1 - θ) r h + σ ΔB_n) u_n`, `ΔB_n = B((n + 1) h) - B(n h)`,
`u_0 = x`. Since `u_n` is known at time `n h` and `ΔB_n` is a centred Gaussian increment of
variance `h` independent of that information, the second moments grow geometrically with the
mean-square amplification factor
`R = ((1 + (1 - θ) r h)² + σ² h) / (1 - θ r h)²`.

## Main definitions

* `TauCeti.thetaAmplification r σ θ h`: the factor `R`; it is the junk value `0` when
  `1 - θ r h = 0`.

## Main results

* `TauCeti.thetaAmplification_lt_one_iff`: for `h > 0` and `1 - θ r h ≠ 0`, `R < 1` if and only
  if `r + σ²/2 + (1 - 2θ) r² h / 2 < 0`.
* `TauCeti.thetaAmplification_lt_one_cases`: the regimes. If `r + σ²/2 < 0`, the explicit method
  is mean-square stable iff `h < -2 (r + σ²/2) / r²`, and every `θ ≥ 1/2` is stable for every
  `h > 0`; for `θ = 1/2` (with `1 - r h / 2 ≠ 0`) stability is equivalent to `r + σ²/2 < 0`.
* `TauCeti.integral_sq_theta_eq`: `E u_n² = Rⁿ x²`. This needs no hypothesis on `1 - θ r h`:
  when it vanishes, the recursion forces `x = 0` and `u_n = 0` almost surely, and both sides
  are `0`.
* `TauCeti.theta_meanSquare_stability`: for `h > 0` and `x ≠ 0`, `E u_n² → 0` if and only if
  `r + σ²/2 + (1 - 2θ) r² h / 2 < 0`.

The Brownian motion is a pre-Brownian motion relative to a filtration
(`TauCeti.Probability.IsFilteredPreBrownianReal`): only the Gaussian laws of the increments and
their independence of the past are used, not path continuity.

## References

* G. J. Lord, C. E. Powell, T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, (8.52), Definition 8.27, pp. 335–337.
* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §6.3, pp. 234–235, and §9.8.

The second-moment recursion is adapted from B. Braams, `lean-NASC`,
`NASC/StochasticEquations/TimeStepping.lean` (`theta_mean_square_stability`),
<https://github.com/bjbraams/lean-NASC>.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti

/-! ### The amplification factor -/

/-- The mean-square amplification factor `R = ((1 + (1 - θ) r h)² + σ² h) / (1 - θ r h)²` of
the stochastic θ-method with step `h` for `du = r u dt + σ u dW`. It is the junk value `0`
when `1 - θ r h = 0`. -/
def thetaAmplification (r σ θ h : ℝ) : ℝ :=
  ((1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h) / (1 - θ * r * h) ^ 2

/-- The defining formula of `TauCeti.thetaAmplification`. -/
theorem thetaAmplification_def (r σ θ h : ℝ) :
    thetaAmplification r σ θ h =
      ((1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h) / (1 - θ * r * h) ^ 2 :=
  (rfl)

/-- With step `0` the amplification factor is `1`. -/
@[simp]
theorem thetaAmplification_zero_step (r σ θ : ℝ) : thetaAmplification r σ θ 0 = 1 := by
  simp [thetaAmplification_def]

/-- The amplification factor is nonnegative for nonnegative steps. -/
theorem thetaAmplification_nonneg (r σ θ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ thetaAmplification r σ θ h := by
  rw [thetaAmplification_def]
  positivity

/-- **Mean-square stability criterion.** For `h > 0` and `1 - θ r h ≠ 0`, the amplification
factor is below `1` if and only if `r + σ²/2 + (1 - 2θ) r² h / 2 < 0`. -/
theorem thetaAmplification_lt_one_iff {r σ θ h : ℝ} (hh : 0 < h) (hden : 1 - θ * r * h ≠ 0) :
    thetaAmplification r σ θ h < 1 ↔ r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2 < 0 := by
  have hd : 0 < (1 - θ * r * h) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hden).symm
  have he : (1 + (1 - θ) * r * h) ^ 2 + σ ^ 2 * h - (1 - θ * r * h) ^ 2 =
      (2 * h) * (r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2) := by ring
  rw [thetaAmplification_def, div_lt_one hd, ← sub_neg, he]
  exact ⟨fun H => neg_of_mul_neg_right H (by positivity), mul_neg_of_pos_of_neg (by positivity)⟩

/-- **The three regimes.** If `r + σ²/2 < 0`, the explicit method (`θ = 0`) is mean-square
stable if and only if `h < -2 (r + σ²/2) / r²`, and every `θ ≥ 1/2` is mean-square stable for
every `h > 0`. For `θ = 1/2` and `1 - r h / 2 ≠ 0`, mean-square stability is equivalent to
`r + σ²/2 < 0`, the mean-square stability condition of the equation. -/
theorem thetaAmplification_lt_one_cases (r σ : ℝ) {h : ℝ} (hh : 0 < h) :
    (r + σ ^ 2 / 2 < 0 →
        (thetaAmplification r σ 0 h < 1 ↔ h < -2 * (r + σ ^ 2 / 2) / r ^ 2) ∧
        ∀ θ : ℝ, 1 / 2 ≤ θ → thetaAmplification r σ θ h < 1) ∧
      (1 - r * h / 2 ≠ 0 → (thetaAmplification r σ (1 / 2) h < 1 ↔ r + σ ^ 2 / 2 < 0)) := by
  refine ⟨fun hc => ⟨?_, fun θ hθ => ?_⟩, fun hden => ?_⟩
  · have hr : r < 0 := by nlinarith [sq_nonneg σ]
    rw [thetaAmplification_lt_one_iff hh (by simp), lt_div_iff₀ (by nlinarith [hr])]
    constructor <;> intro H <;> linarith
  · have hr : r < 0 := by nlinarith [sq_nonneg σ]
    have hθrh : θ * r * h < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hr) hh
    have hs : (1 - 2 * θ) * r ^ 2 * h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r)) hh.le
    rw [thetaAmplification_lt_one_iff hh (by linarith)]
    linarith
  · rw [thetaAmplification_lt_one_iff hh (fun h0 => hden (by linarith))]
    constructor <;> intro H <;> linarith

/-! ### Second moments of the θ-method -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The grid points are ordered: `n h ≤ (n + 1) h`. -/
private theorem natCast_mul_le_succ_mul (n : ℕ) (h : ℝ≥0) :
    (n : ℝ≥0) * h ≤ ((n + 1 : ℕ) : ℝ≥0) * h := by
  gcongr
  simp

/-- If `1 - θ r h ≠ 0`, the θ-recursion solved for `u_{n+1}`. -/
private theorem theta_succ_eq {B : ℝ≥0 → Ω → ℝ} {h : ℝ≥0} {r σ θ : ℝ}
    (hden : 1 - θ * r * h ≠ 0) {U : ℕ → Ω → ℝ}
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) (n : ℕ)
    (ω : Ω) : U (n + 1) ω = (1 - θ * r * h)⁻¹ *
      ((1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) :=
  (eq_inv_mul_iff_mul_eq₀ hden).mpr (hstep n ω)

/-- One step of the θ-recursion in mean square: if `V` is known at time `n h`, then
`E[((a + σ ΔB_n) V)²] = (a² + σ² h) E[V²]`. -/
private theorem integral_sq_theta_step {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal F B P) (h : ℝ≥0) (a σ : ℝ) (n : ℕ)
    {V : Ω → ℝ} (hV : Measurable[F (n * h)] V) :
    ∫ ω, ((a + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * V ω) ^ 2 ∂P =
      (a ^ 2 + σ ^ 2 * h) * ∫ ω, V ω ^ 2 ∂P := by
  have hst := natCast_mul_le_succ_mul n h
  have hΔ : (((n + 1 : ℕ) * h : ℝ≥0) : ℝ) - ((n * h : ℝ≥0) : ℝ) = h := by push_cast; ring
  simp_rw [mul_comm _ (V _)]
  rw [hB.integral_sq_mul_add_mul_sub hst hV.stronglyMeasurable, hΔ, mul_comm]

/-- If `1 - θ r h = 0`, the θ-multiplier `1 + (1 - θ) r h + σ ΔB_n` is almost surely nonzero,
so the recursion forces `u_n = 0` almost surely. -/
private theorem theta_ae_eq_zero_of_den_eq_zero {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal F B P) {h : ℝ≥0} {r σ θ : ℝ}
    (hd : 1 - θ * r * h = 0) {U : ℕ → Ω → ℝ}
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) (n : ℕ) :
    U n =ᵐ[P] 0 := by
  set a := 1 + (1 - θ) * r * h
  have ha : a ≠ 0 := by
    intro ha
    have hrh : r * (h : ℝ) = 0 := by linear_combination ha - hd
    rw [mul_assoc, hrh, mul_zero, sub_zero] at hd
    exact one_ne_zero hd
  -- The multiplier `a + σ ΔB_n` is Gaussian with mean `a ≠ 0`, hence almost surely nonzero.
  have hlaw := gaussianReal_const_add
    (gaussianReal_const_mul (hB.hasLaw_sub_of_le (natCast_mul_le_succ_mul n h)) σ) a
  have hnull : ∀ᵐ ω ∂P, a + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω) ≠ 0 := by
    refine (ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0).compl).mp ?_
    rw [hlaw.map_eq]
    exact Probability.ae_gaussianReal_ne (by simpa using ha.symm) _
  filter_upwards [hnull] with ω hω
  have h0 := hstep n ω
  rw [hd, zero_mul] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left hω

/-- If `1 - θ r h = 0`, the θ-recursion forces the initial value `x` to be `0`. -/
private theorem theta_init_eq_zero_of_den_eq_zero {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal F B P)
    {h : ℝ≥0} {r σ θ x : ℝ} (hd : 1 - θ * r * h = 0) {U : ℕ → Ω → ℝ}
    (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) :
    x = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, hω⟩ := (theta_ae_eq_zero_of_den_eq_zero hB hd hstep 0).exists
  rw [← hinit ω]
  exact hω

/-- If `1 - θ r h ≠ 0`, every iterate `u_n` of the θ-method is known at time `n h`. -/
private theorem measurable_theta {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal F B P) {h : ℝ≥0} {r σ θ x : ℝ}
    (hden : 1 - θ * r * h ≠ 0) {U : ℕ → Ω → ℝ} (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) (n : ℕ) :
    Measurable[F (n * h)] (U n) := by
  induction n with
  | zero =>
    rw [funext hinit]
    exact measurable_const
  | succ n ih =>
    have hst := natCast_mul_le_succ_mul n h
    rw [funext (theta_succ_eq hden hstep n)]
    exact ((((hB.adapted _).sub ((hB.adapted _).mono (F.mono hst) le_rfl)).const_mul σ
      |>.const_add _).mul (ih.mono (F.mono hst) le_rfl)).const_mul _

/-- **Second moments of the stochastic θ-method.** If `u_0 = x` and
`(1 - θ r h) u_{n+1} = (1 + (1 - θ) r h + σ ΔB_n) u_n` for a pre-Brownian motion `B` relative
to a filtration, then `E u_n² = Rⁿ x²` with `R = thetaAmplification r σ θ h`. No condition on
`1 - θ r h` is needed: if it vanishes, the recursion forces `x = 0` and `u_n = 0` almost surely,
so both sides are `0` (there `R` is the junk value `0`). -/
theorem integral_sq_theta_eq (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsFilteredPreBrownianReal F B P) (h : ℝ≥0) (r σ θ x : ℝ)
    (U : ℕ → Ω → ℝ) (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) (n : ℕ) :
    ∫ ω, U n ω ^ 2 ∂P = thetaAmplification r σ θ h ^ n * x ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  by_cases hd : 1 - θ * r * h = 0
  · have hx : x = 0 := theta_init_eq_zero_of_den_eq_zero hB hd hinit hstep
    have hz : (fun ω => U n ω ^ 2) =ᵐ[P] fun _ => 0 :=
      (theta_ae_eq_zero_of_den_eq_zero hB hd hstep n).mono fun ω hω => by
        simp [show U n ω = 0 from hω]
    rw [integral_congr_ae hz, integral_zero, hx]
    simp
  induction n with
  | zero => simp [hinit]
  | succ n ih =>
    simp_rw [theta_succ_eq hd hstep, mul_pow (1 - θ * r * h)⁻¹, integral_const_mul]
    rw [integral_sq_theta_step hB h _ σ n (measurable_theta hB hd hinit hstep n), ih,
      thetaAmplification_def, div_eq_inv_mul, ← inv_pow, pow_succ]
    ring

/-- **Mean-square stability of the stochastic θ-method.** For `h > 0` and `x ≠ 0`, the second
moments `E u_n²` of the θ-method tend to `0` if and only if
`r + σ²/2 + (1 - 2θ) r² h / 2 < 0`. The recursion with `x ≠ 0` forces `1 - θ r h ≠ 0`. -/
theorem theta_meanSquare_stability (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsFilteredPreBrownianReal F B P) (h : ℝ≥0)
    (hh : 0 < h) (r σ θ x : ℝ) (hx : x ≠ 0) (U : ℕ → Ω → ℝ)
    (hinit : ∀ ω, U 0 ω = x)
    (hstep : ∀ n ω, (1 - θ * r * h) * U (n + 1) ω =
      (1 + (1 - θ) * r * h + σ * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω)) * U n ω) :
    Tendsto (fun n => ∫ ω, U n ω ^ 2 ∂P) atTop (𝓝 0) ↔
      r + σ ^ 2 / 2 + (1 - 2 * θ) * r ^ 2 * h / 2 < 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hden : 1 - θ * r * h ≠ 0 := fun hd ↦
    hx (theta_init_eq_zero_of_den_eq_zero hB hd hinit hstep)
  simp_rw [integral_sq_theta_eq F P B hB h r σ θ x U hinit hstep]
  rw [← thetaAmplification_lt_one_iff (NNReal.coe_pos.mpr hh) hden]
  have hR := thetaAmplification_nonneg r σ θ h.coe_nonneg
  constructor
  · intro H
    have hlim := H.div_const (x ^ 2)
    simp only [zero_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)] at hlim
    simpa only [abs_of_nonneg hR] using tendsto_pow_atTop_nhds_zero_iff.mp hlim
  · intro H
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hR H).mul_const (x ^ 2)

end TauCeti
