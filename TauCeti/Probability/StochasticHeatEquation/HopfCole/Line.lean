/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.HopfCole.Basic
public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Line

/-!
# Hopf–Cole solutions of the KPZ equation on the line

Let `ξ` be a space-time white noise on `ℝ × ℝ`. A field `h` is a Hopf–Cole solution of the
Kardar–Parisi–Zhang equation

`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ξ` on `(t₀, t₀ + T] × ℝ`

if `Z = exp (λ h / κ)` is a mild solution of the stochastic heat equation
`∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ξ`, in the sense of `TauCeti.IsLineWalshMildSolution`. This is
`TauCeti.IsHopfColeSolution` for the heat kernel, with the condition that the initial datum `Z₀`, a
random measure, has Gaussian growth. The constants are meant to satisfy `κ > 0` and `λ ≠ 0`, and
this overview assumes it; a theorem states the hypotheses where it needs them.

The *narrow wedge* at `x₀` is the point mass `Z₀ = δ_{x₀}`. The definition requires Gaussian growth
at every rate, which restricts the profiles: for `κ = λ = 1` it excludes `h₀(y) = y²`, although the
heat flow of `exp (y²) dy` is finite for short times.

Existence of positive solutions of the stochastic heat equation is not treated here, except for
`σ = 0`. Then `h = (κ/λ) log u` for the heat flow `u` of the initial measure, which gives
`(κ/λ) (-log (2πκr) / 2 - (x - x₀)² / (2κr))` at the time `t₀ + r` for the narrow wedge, and
`a x + λ a² r / 2` for the profile `h₀(y) = a y`.

## Main definitions

* `TauCeti.IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h`: the field `h` is a Hopf–Cole solution.

## Main results

* `TauCeti.isLineHopfColeSolution_iff`: the characterization by mild solutions, and
  `TauCeti.bijOn_exp_isLineHopfColeSolution`: `h ↦ exp (λ h / κ)` is a bijection from the Hopf–Cole
  solutions to the positive mild solutions of the stochastic heat equation.
* `TauCeti.isLineHopfColeSolution_neg_iff`, `TauCeti.isLineHopfColeSolution_neg_noise_iff`,
  `TauCeti.isLineHopfColeSolution_neg_lam_iff`: changes of sign of `h`, of the noise and of the
  nonlinearity.
* `TauCeti.IsLineHopfColeSolution.add_log_of_measurable_zero` and
  `TauCeti.IsLineHopfColeSolution.add_of_measurable_zero`: random factors of the initial datum, and
  random constants added to the initial profile, known at the initial time.
* `TauCeti.not_isLineHopfColeSolution_sq`: quadratic profiles excluded by the growth condition.
* `TauCeti.isLineHopfColeSolution_log_gaussWeierstrass`, `TauCeti.isLineHopfColeSolution_dirac`,
  `TauCeti.isLineHopfColeSolution_linear`: solutions for `σ = 0`.

## References

* G. Amir, I. Corwin, J. Quastel, *Probability distribution of the free energy of the continuum
  directed random polymer in 1+1 dimensions*, Comm. Pure Appl. Math. 64 (2011), arXiv:1003.0443,
  (1.1)–(1.6), where `κ = 1`, `λ = -1` and `σ = 1`.
* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, §1.4 and Definition 4.1.
* I. Corwin, H. Shen, *Open ASEP in the weakly asymmetric regime*, Comm. Pure Appl. Math. 71 (2018),
  arXiv:1610.04931, (2.5)–(2.6).
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ lam σ t₀ : ℝ} {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {T : ℝ≥0} {Z₀ : Ω → Measure ℝ} {Z h h' : ℝ≥0 → ℝ → Ω → ℝ} {μ₀ : Measure ℝ}

/-- **Hopf–Cole solutions on the line.** The random field `h` is a Hopf–Cole solution on
`(t₀, t₀ + T] × ℝ`, with times counted from `t₀`, of the KPZ equation
`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ξ` driven by the space-time noise `W`, with initial datum
the random measure `Z₀`, which has Gaussian growth. It is meant for `κ > 0` and `λ ≠ 0`. -/
structure IsLineHopfColeSolution (κ lam σ : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0) (Z₀ : Ω → Measure ℝ) (h : ℝ≥0 → ℝ → Ω → ℝ) : Prop where
  /-- The field is a Hopf–Cole solution for the heat kernel. -/
  isHopfColeSolution : IsHopfColeSolution (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) univ κ lam σ
    ℱ t₀ W P T Z₀ h
  /-- The initial datum has Gaussian growth, at every rate. -/
  ae_integrable_exp : ∀ᵐ ω ∂P, ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) (Z₀ ω)

/-- The field `h` is a Hopf–Cole solution on the line if and only if `exp (λ h / κ)` is a mild
solution of the stochastic heat equation on the line with coupling `λ σ / κ`. -/
theorem isLineHopfColeSolution_iff : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h ↔
    IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ fun r x ω ↦ exp (lam * h r x ω / κ) :=
  ⟨fun hh ↦ ⟨isHopfColeSolution_iff.1 hh.isHopfColeSolution, hh.ae_integrable_exp⟩,
    fun hZ ↦ ⟨isHopfColeSolution_iff.2 hZ.toIsWalshMildSolution, hZ.ae_integrable_exp⟩⟩

/-- For a positive field `Z`, the field `(κ/λ) log Z` is a Hopf–Cole solution if and only if `Z` is
a mild solution of the stochastic heat equation. -/
theorem isLineHopfColeSolution_log_iff (hκ : κ ≠ 0) (hlam : lam ≠ 0) (hZ : ∀ r x ω, 0 < Z r x ω) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ (fun r x ω ↦ κ / lam * log (Z r x ω)) ↔
      IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ Z :=
  ⟨fun hh ↦ ⟨(isHopfColeSolution_log_iff hκ hlam hZ).1 hh.isHopfColeSolution,
      hh.ae_integrable_exp⟩,
    fun h ↦ ⟨(isHopfColeSolution_log_iff hκ hlam hZ).2 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩⟩

/-- **The Hopf–Cole transform.** For `κ, λ ≠ 0` the map `h ↦ exp (λ h / κ)` is a bijection from the
Hopf–Cole solutions of the KPZ equation to the positive mild solutions of the stochastic heat
equation with coupling `λ σ / κ`. -/
theorem bijOn_exp_isLineHopfColeSolution (hκ : κ ≠ 0) (hlam : lam ≠ 0) :
    BijOn (fun (h : ℝ≥0 → ℝ → Ω → ℝ) r x ω ↦ exp (lam * h r x ω / κ))
      {h | IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h}
      {Z | IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ Z ∧ ∀ r x ω, 0 < Z r x ω} := by
  have hbij := bijOn_exp_isHopfColeSolution (D := univ) (σ := σ) (ℱ := ℱ) (t₀ := t₀) (W := W)
    (P := P) (T := T) (Z₀ := Z₀) (K := fun t x y ↦ heatKernel (κ * t / 2) (x - y)) hκ hlam
  refine ⟨fun h hh ↦ ⟨isLineHopfColeSolution_iff.1 hh, fun _ _ _ ↦ exp_pos _⟩,
    hbij.injOn.mono fun h hh ↦ hh.isHopfColeSolution, fun Z ⟨hZ, hpos⟩ ↦ ?_⟩
  obtain ⟨h, hh, rfl⟩ := hbij.surjOn ⟨hZ.toIsWalshMildSolution, hpos⟩
  exact ⟨h, ⟨hh, hZ.ae_integrable_exp⟩, rfl⟩

/-- **Reflection.** The field `-h` solves the KPZ equation with the constants `κ, -λ, -σ` if and
only if `h` solves it with the constants `κ, λ, σ`, with the same noise and initial datum. If the
datum is that of a profile `h₀`, it is also that of `-h₀` for `-λ` (`TauCeti.hopfColeDatum_neg`). -/
theorem isLineHopfColeSolution_neg_iff :
    IsLineHopfColeSolution κ (-lam) (-σ) ℱ t₀ W P T Z₀ (-h) ↔
      IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h :=
  ⟨fun hh ↦ ⟨isHopfColeSolution_neg_iff.1 hh.isHopfColeSolution, hh.ae_integrable_exp⟩,
    fun hh ↦ ⟨isHopfColeSolution_neg_iff.2 hh.isHopfColeSolution, hh.ae_integrable_exp⟩⟩

/-- **Multiples of the noise.** For `c ≠ 0` the solutions with the noise strength `σ` driven by
`c W` are the solutions with the noise strength `σ c` driven by `W`. -/
theorem isLineHopfColeSolution_smul_noise_iff {c : ℝ} (hc : c ≠ 0) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ (c • W) P T Z₀ h ↔
      IsLineHopfColeSolution κ lam (σ * c) ℱ t₀ W P T Z₀ h :=
  ⟨fun hh ↦ ⟨(isHopfColeSolution_smul_noise_iff hc).1 hh.isHopfColeSolution,
      hh.ae_integrable_exp⟩,
    fun hh ↦ ⟨(isHopfColeSolution_smul_noise_iff hc).2 hh.isHopfColeSolution,
      hh.ae_integrable_exp⟩⟩

/-- **The sign of the noise.** The solutions driven by `-W` are the solutions driven by `W` with `σ`
replaced by `-σ`. If `W` is a space-time white noise, so is `-W`
(`TauCeti.IsSpaceTimeWhiteNoise.neg`). -/
theorem isLineHopfColeSolution_neg_noise_iff :
    IsLineHopfColeSolution κ lam σ ℱ t₀ (-W) P T Z₀ h ↔
      IsLineHopfColeSolution κ lam (-σ) ℱ t₀ W P T Z₀ h :=
  ⟨fun hh ↦ ⟨isHopfColeSolution_neg_noise_iff.1 hh.isHopfColeSolution, hh.ae_integrable_exp⟩,
    fun hh ↦ ⟨isHopfColeSolution_neg_noise_iff.2 hh.isHopfColeSolution, hh.ae_integrable_exp⟩⟩

/-- **The sign of the nonlinearity.** The field `-h` solves the equation with the constants
`κ, -λ, σ` driven by `W` if and only if `h` solves the equation with the constants `κ, λ, σ` driven
by `-W`. For `κ = λ = σ = 1` this relates the solutions `-log Z` of Amir, Corwin and Quastel to the
canonical equation. -/
theorem isLineHopfColeSolution_neg_lam_iff :
    IsLineHopfColeSolution κ (-lam) σ ℱ t₀ W P T Z₀ (-h) ↔
      IsLineHopfColeSolution κ lam σ ℱ t₀ (-W) P T Z₀ h :=
  ⟨fun hh ↦ ⟨isHopfColeSolution_neg_lam_iff.1 hh.isHopfColeSolution, hh.ae_integrable_exp⟩,
    fun hh ↦ ⟨isHopfColeSolution_neg_lam_iff.2 hh.isHopfColeSolution, hh.ae_integrable_exp⟩⟩

/-- **Translation in time.** The solutions after `t₀ + c` driven by the noise translated by `c` are
the solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isLineHopfColeSolution_translateTime_iff (c : ℝ) :
    IsLineHopfColeSolution κ lam σ ℱ (t₀ + c) (fun φ ↦ W (translateTime volume c φ)) P T Z₀ h ↔
      IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h :=
  ⟨fun hh ↦ ⟨(isHopfColeSolution_translateTime_iff c).1 hh.isHopfColeSolution,
      hh.ae_integrable_exp⟩,
    fun hh ↦ ⟨(isHopfColeSolution_translateTime_iff c).2 hh.isHopfColeSolution,
      hh.ae_integrable_exp⟩⟩

namespace IsLineHopfColeSolution

/-- A solution up to the time `T` is a solution up to every earlier time. -/
theorem mono (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h) {S : ℝ≥0} (hS : S ≤ T) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P S Z₀ h :=
  ⟨hh.isHopfColeSolution.mono hS Subset.rfl, hh.ae_integrable_exp⟩

/-- **Modifications.** A predictable field that agrees with a solution almost surely at every time
in `(0, T]` and every point is a solution. -/
theorem congr [SFinite P] (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h)
    (hh' : IsPredictableField ℱ h') (heq : ∀ r ∈ Ioc 0 T, ∀ x, h r x =ᵐ[P] h' r x) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h' :=
  ⟨hh.isHopfColeSolution.congr
    (fun x _ ↦ .heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)) (.of_forall mem_univ) hh'
    fun r hr x _ ↦ heq r hr x, hh.ae_integrable_exp⟩

/-- For `κ = 0` the kernel is zero and `exp (λ h / κ) = 1` by convention, so a solution exists only
up to the time `T = 0`. -/
private theorem eq_zero_of_zero_diffusivity [NeZero P]
    (hh : IsLineHopfColeSolution 0 lam σ ℱ t₀ W P T Z₀ h) : T = 0 := by
  by_contra hT
  obtain ⟨I, -, hI⟩ := (isHopfColeSolution_iff.1 hh.isHopfColeSolution).exists_isWalshIntegral T
    ⟨pos_iff_ne_zero.2 hT, le_rfl⟩ 0 (mem_univ _)
  obtain ⟨ω, hω⟩ := hI.exists
  simp at hω

/-- **Random factors of the datum.** Let `c` be a positive random variable known at the initial
time. If `h` is a solution with initial datum `Z₀`, then `h + (κ/λ) log c` is a solution with
initial datum `c Z₀`. -/
theorem add_log_of_measurable_zero (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h)
    (hlam : lam ≠ 0) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0}
    (hc : Measurable[ℱ 0] c) (hc₀ : ∀ ω, 0 < c ω) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω)
      fun r x ω ↦ h r x ω + κ / lam * log (c ω) := by
  refine ⟨?_, hh.ae_integrable_exp.mono fun _ hω b hb ↦ (hω b hb).smul_measure_nnreal⟩
  rcases eq_or_ne κ 0 with rfl | hκ
  · have := hW.isProbabilityMeasure
    obtain rfl := hh.eq_zero_of_zero_diffusivity
    have hZ := isHopfColeSolution_iff.1 hh.isHopfColeSolution
    refine isHopfColeSolution_iff.2
      ⟨?_, (hZ.mul_of_measurable_zero hW hc).measurable_initial, ?_, ?_⟩
    · simpa only [div_zero] using hZ.isPredictableField
    all_goals simp
  · exact hh.isHopfColeSolution.add_log_of_measurable_zero hκ hlam hW hc hc₀

/-- **Recentring.** Let `a` be a random variable known at the initial time. If `h` is a solution
with the initial profile `h₀`, then `h + a` is a solution with the initial profile `h₀ + a`. The
reference measure `ν` of the profile is arbitrary. -/
theorem add_of_measurable_zero {ν : Measure ℝ} {h₀ : ℝ → Ω → ℝ}
    (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T (hopfColeDatum κ lam ν h₀) h)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {a : Ω → ℝ} (ha : Measurable[ℱ 0] a) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T
      (hopfColeDatum κ lam ν fun y ω ↦ h₀ y ω + a ω) fun r x ω ↦ h r x ω + a ω := by
  refine ⟨hh.isHopfColeSolution.add_of_measurable_zero hW ha, ?_⟩
  rw [hopfColeDatum_add]
  exact hh.ae_integrable_exp.mono fun _ hω b hb ↦ (hω b hb).smul_measure_nnreal

end IsLineHopfColeSolution

/-- **Quadratic profiles.** If `λ a / κ > 0`, then no field is a solution in the sense of
`TauCeti.IsLineHopfColeSolution` with the initial profile `y ↦ a y²`, for any `T`: the datum
`exp (λ a y² / κ) dy` does not have Gaussian growth at the rates `c ≤ λ a / κ`, and the definition
requires it at every rate. This says nothing about solutions for short times without this
condition. -/
theorem not_isLineHopfColeSolution_sq [NeZero P] {a : ℝ} (ha : 0 < lam * a / κ) :
    ¬ IsLineHopfColeSolution κ lam σ ℱ t₀ W P T
      (hopfColeDatum κ lam volume fun y _ ↦ a * y ^ 2) h := fun hh ↦ by
  obtain ⟨ω, hω⟩ := hh.ae_integrable_exp.exists
  have := (integrable_hopfColeDatum_iff (by fun_prop)).1 (hω _ ha)
  simp only [← exp_add] at this
  have hone (y : ℝ) : lam * (a * y ^ 2) / κ + -(lam * a / κ) * y ^ 2 = 0 := by ring
  simp only [hone, exp_zero, integrable_const_iff_isFiniteMeasure one_ne_zero,
    isFiniteMeasure_iff, Real.volume_univ, lt_irrefl] at this

/-! ### Solutions without noise -/

/-- **Zero noise.** For `κ > 0`, `λ ≠ 0` and `σ = 0`, a nonzero deterministic initial measure `μ₀`
of Gaussian growth has the Hopf–Cole solution `(κ/λ) log u`, where `u` is the heat flow of `μ₀`. -/
theorem isLineHopfColeSolution_log_gaussWeierstrass (hκ : 0 < κ) (hlam : lam ≠ 0)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hμ₀ : μ₀ ≠ 0)
    (hμ : ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) μ₀) (T : ℝ≥0) :
    IsLineHopfColeSolution κ lam 0 ℱ t₀ W P T (fun _ ↦ μ₀)
      fun r x _ ↦ κ / lam * log (gaussWeierstrass μ₀ (κ * r / 2) x) := by
  have := hW.isProbabilityMeasure
  have hmild := isLineWalshMildSolution_gaussWeierstrass hW hμ κ T
  rw [isLineHopfColeSolution_iff, mul_zero, zero_div]
  refine hmild.congr (isPredictableField_iff.2 ?_) fun r hr x ↦ .of_forall fun ω ↦ ?_
  · exact ((((isPredictableField_iff.1 hmild.isPredictableField).log.const_mul _).const_mul
      lam).div_const κ).exp
  · have hr₀ : 0 < κ * r / 2 := by have := NNReal.coe_pos.2 hr.1; positivity
    have hcancel (z : ℝ) : lam * (κ / lam * z) / κ = z := by field_simp
    dsimp only
    rw [hcancel,
      exp_log (gaussWeierstrass_pos hμ₀ hr₀ (integrable_heatKernel_sub_of_forall_real hμ _ x))]

/-- **The narrow wedge without noise.** For `κ > 0`, `λ ≠ 0` and `σ = 0` a solution from the point
mass at `x₀` is the parabola `h(t₀ + r, x) = (κ/λ) (-log (2πκr) / 2 - (x - x₀)² / (2κr))`. -/
theorem isLineHopfColeSolution_dirac (hκ : 0 < κ) (hlam : lam ≠ 0)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (x₀ : ℝ) (T : ℝ≥0) :
    IsLineHopfColeSolution κ lam 0 ℱ t₀ W P T (fun _ ↦ .dirac x₀) fun r x _ ↦
      κ / lam * (-(log (2 * π * κ * r) / 2) - (x - x₀) ^ 2 / (2 * κ * r)) := by
  have := hW.isProbabilityMeasure
  refine (isLineHopfColeSolution_log_gaussWeierstrass hκ hlam hW (Measure.dirac_ne_zero)
    (fun c _ ↦ integrable_dirac (by simp)) T).congr
    (.of_measurable (f := fun r x ↦
      κ / lam * (-(log (2 * π * κ * r) / 2) - (x - x₀) ^ 2 / (2 * κ * r))) (by fun_prop))
    fun r hr x ↦ .of_forall fun ω ↦ ?_
  have hr₀ : (0 : ℝ) < r := NNReal.coe_pos.2 hr.1
  dsimp only
  rw [gaussWeierstrass_dirac, heatKernel_real_apply,
    show 4 * π * (κ * r / 2) = 2 * π * κ * r by ring, show 4 * (κ * r / 2) = 2 * κ * r by ring,
    log_mul (by positivity) (exp_pos _).ne', log_exp, log_rpow (by positivity)]
  ring

/-- **Sloped profiles without noise.** For `κ > 0` and `σ = 0` a solution with the
initial profile `y ↦ a y` is `h(t₀ + r, x) = a x + λ a² r / 2`: a profile of slope `a` grows at the
speed `λ a² / 2`. -/
theorem isLineHopfColeSolution_linear (hκ : 0 < κ)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (a : ℝ) (T : ℝ≥0) :
    IsLineHopfColeSolution κ lam 0 ℱ t₀ W P T (hopfColeDatum κ lam volume fun y _ ↦ a * y)
      fun r x _ ↦ a * x + lam * a ^ 2 * r / 2 := by
  have := hW.isProbabilityMeasure
  obtain ⟨ω₀⟩ := P.nonempty_of_neZero
  have hint (c : ℝ) (hc : c > 0) : Integrable (fun y ↦ exp (-c * y ^ 2))
      (hopfColeDatum κ lam volume (fun y (_ : Ω) ↦ a * y) ω₀) := by
    refine (integrable_hopfColeDatum_iff (by fun_prop)).2 ((integrable_cexp_quadratic (b := (c : ℂ))
      (by simpa using hc) ((lam * a / κ : ℝ) : ℂ) 0).norm.congr (.of_forall fun y ↦ ?_))
    simp only [Complex.norm_exp, ← exp_add]
    congr 1
    norm_cast
    ring
  have hdatum : hopfColeDatum κ lam volume (fun y (_ : Ω) ↦ a * y) =
      fun _ ↦ hopfColeDatum κ lam volume (fun y (_ : Ω) ↦ a * y) ω₀ := by
    simp only [hopfColeDatum_def]
  rw [isLineHopfColeSolution_iff, mul_zero, zero_div, hdatum]
  refine (isLineWalshMildSolution_gaussWeierstrass hW hint κ T).congr
    (.of_measurable (f := fun r x ↦ exp (lam * (a * x + lam * a ^ 2 * r / 2) / κ)) (by fun_prop))
    fun r hr x ↦ .of_forall fun ω ↦ ?_
  have hr₀ : 0 < κ * r / 2 := by have := NNReal.coe_pos.2 hr.1; positivity
  have hexp (y : ℝ) : exp (lam * (a * y) / κ) * heatKernel (κ * r / 2) (x - y) =
      heatKernel (κ * r / 2) (x - y) * exp (inner ℝ (lam * a / κ) y) := by
    rw [mul_comm, Real.inner_apply]
    ring_nf
  rw [gaussWeierstrass_def, integral_hopfColeDatum (by fun_prop)]
  simp only [hexp]
  rw [integral_heatKernel_sub_mul_exp_inner hr₀, Real.inner_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  field_simp

end TauCeti
