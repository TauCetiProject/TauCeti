/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Line
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.Gaussian
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Hopf–Cole solutions of the KPZ equation on the line

Let `ξ` be a space-time white noise on `ℝ × ℝ`. The square in the Kardar–Parisi–Zhang equation

`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ξ` on `(t₀, t₀ + T] × ℝ`

has no classical meaning, because solutions are not expected to be differentiable in space. The
Hopf–Cole transform `Z = exp (λ h / κ)` formally solves the linear equation
`∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ξ`; for a forcing that is a function this is the theorem
`TauCeti.deriv_exp_mul_div_eq_iff`. So `h` is called a *Hopf–Cole solution* if `exp (λ h / κ)` is a
mild solution of the stochastic heat equation with coupling `λ σ / κ`, in the sense of
`TauCeti.IsLineWalshMildSolution`. The constants are meant to satisfy `κ > 0` and `λ ≠ 0`, and this
overview assumes it; a theorem states the hypotheses where it needs them. The canonical constants
are `κ = λ = σ = 1`.

The initial datum is that of `Z`, a random measure `Z₀` of Gaussian growth. A random initial profile
`h₀` gives the measure `exp (λ h₀(y) / κ) dy` (`TauCeti.hopfColeDatum`). The *narrow wedge* at `x₀`
is the point mass `Z₀ = δ_{x₀}`, which comes from no profile. Gaussian growth restricts the
profiles: for `κ = λ = 1` there is no solution with the initial profile `h₀(y) = y²`.

A solution is real-valued, so the field `Z` is positive. Existence of positive solutions of the
stochastic heat equation is not treated here, except for `σ = 0`. Then `h = (κ/λ) log u` for the
heat flow `u` of the initial measure, which gives `(κ/λ) (-log (2πκr) / 2 - (x - x₀)² / (2κr))` at
the time `t₀ + r` for the narrow wedge, and `a x + λ a² r / 2` for the profile `h₀(y) = a y`.

## Main definitions

* `TauCeti.hopfColeDatum κ lam ν h₀`: the random measure `exp (λ h₀ / κ) ν`.
* `TauCeti.IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h`: the field `h` is a Hopf–Cole solution.

## Main results

* `TauCeti.bijOn_exp_isLineHopfColeSolution`: `h ↦ exp (λ h / κ)` is a bijection from the Hopf–Cole
  solutions to the positive mild solutions of the stochastic heat equation.
* `TauCeti.isLineHopfColeSolution_neg_iff`, `TauCeti.isLineHopfColeSolution_neg_noise_iff`,
  `TauCeti.isLineHopfColeSolution_neg_lam_iff`: changes of sign of `h`, of the noise and of the
  nonlinearity.
* `TauCeti.IsLineHopfColeSolution.add_log_of_measurable_zero`: multiplying the initial datum by a
  positive random variable `c` known at the initial time adds `(κ/λ) log c` to the solution, and
  `TauCeti.IsLineHopfColeSolution.add_of_measurable_zero`: adding a random variable known at the
  initial time to the initial profile adds it to the solution.
* `TauCeti.not_isLineHopfColeSolution_sq`: quadratic profiles without solutions.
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

/-! ### Initial data -/

section Datum

variable {E Ω : Type*} [MeasurableSpace E] {ν : Measure E} {κ lam : ℝ} {h₀ : E → Ω → ℝ} {ω : Ω}

/-- The initial datum `exp (λ h₀(y) / κ) ν(dy)` of the stochastic heat equation that belongs to the
random initial profile `h₀` of the KPZ equation. -/
noncomputable def hopfColeDatum (κ lam : ℝ) (ν : Measure E) (h₀ : E → Ω → ℝ) : Ω → Measure E :=
  fun ω ↦ ν.withDensity fun y ↦ ENNReal.ofReal (exp (lam * h₀ y ω / κ))

/-- The defining formula of the initial datum of a profile. -/
theorem hopfColeDatum_def (κ lam : ℝ) (ν : Measure E) (h₀ : E → Ω → ℝ) :
    hopfColeDatum κ lam ν h₀ =
      fun ω ↦ ν.withDensity fun y ↦ ENNReal.ofReal (exp (lam * h₀ y ω / κ)) :=
  (rfl)

/-- The datum of a jointly measurable profile is a random measure. The measure `ν` is arbitrary. -/
theorem measurable_hopfColeDatum {mΩ : MeasurableSpace Ω}
    (h : Measurable fun p : Ω × E ↦ h₀ p.2 p.1) : Measurable (hopfColeDatum κ lam ν h₀) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp only [hopfColeDatum_def, withDensity_apply _ hA]
  -- if `ν` is not σ-finite on `A`, the mass of `A` is infinite, because the density is positive
  by_cases hσ : SigmaFinite (ν.restrict A)
  swap
  · have htop (ω : Ω) : ∫⁻ y in A, ENNReal.ofReal (exp (lam * h₀ y ω / κ)) ∂ν = ∞ := by
      by_contra hne
      have hm : Measurable fun y ↦ h₀ y ω := h.comp measurable_prodMk_left
      exact hσ (Measure.sigmaFinite_of_integrable_exp ⟨by fun_prop,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le)).2
          (lt_top_iff_ne_top.2 hne)⟩)
    simp only [htop, measurable_const]
  exact (((h.const_mul lam).div_const κ).exp.ennreal_ofReal).lintegral_prod_right'

/-- Integrability against the datum of a profile. -/
theorem integrable_hopfColeDatum_iff (h : AEMeasurable (fun y ↦ h₀ y ω) ν) {f : E → ℝ} :
    Integrable f (hopfColeDatum κ lam ν h₀ ω) ↔
      Integrable (fun y ↦ exp (lam * h₀ y ω / κ) * f y) ν := by
  rw [hopfColeDatum_def, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- Integration against the datum of a profile. -/
theorem integral_hopfColeDatum (h : AEMeasurable (fun y ↦ h₀ y ω) ν) (f : E → ℝ) :
    ∫ y, f y ∂hopfColeDatum κ lam ν h₀ ω = ∫ y, exp (lam * h₀ y ω / κ) * f y ∂ν := by
  rw [hopfColeDatum_def, integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- Adding to the profile a random variable `a`, constant in space, multiplies the datum by
`exp (λ a / κ)`. -/
theorem hopfColeDatum_add (κ lam : ℝ) (ν : Measure E) (h₀ : E → Ω → ℝ) (a : Ω → ℝ) :
    hopfColeDatum κ lam ν (fun y ω ↦ h₀ y ω + a ω) =
      fun ω ↦ (exp (lam * a ω / κ)).toNNReal • hopfColeDatum κ lam ν h₀ ω := by
  ext1 ω
  simp only [hopfColeDatum_def, ENNReal.smul_def]
  rw [← withDensity_smul' _ _ (by finiteness)]
  congr 1 with y
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  ring_nf

end Datum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ lam σ t₀ : ℝ} {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {T : ℝ≥0} {Z₀ : Ω → Measure ℝ} {Z h h' : ℝ≥0 → ℝ → Ω → ℝ} {μ₀ : Measure ℝ}

/-- **Hopf–Cole solutions on the line.** The random field `h` is a Hopf–Cole solution on
`(t₀, t₀ + T] × ℝ`, with times counted from `t₀`, of the KPZ equation
`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ξ` driven by the space-time noise `W`, with initial datum
the random measure `Z₀`: the field `Z = exp (λ h / κ)` is a mild solution of the stochastic heat
equation `∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ξ` with initial datum `Z₀`. It is meant for `κ > 0` and
`λ ≠ 0`. -/
def IsLineHopfColeSolution (κ lam σ : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0) (Z₀ : Ω → Measure ℝ) (h : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ fun r x ω ↦ exp (lam * h r x ω / κ)

/-- The defining property of a Hopf–Cole solution. -/
theorem isLineHopfColeSolution_iff : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h ↔
    IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ fun r x ω ↦ exp (lam * h r x ω / κ) :=
  Iff.rfl

/-- The scalar maps `z ↦ (κ/λ) z` and `a ↦ λ a / κ` are inverse to each other. -/
private theorem mul_div_mul_div_cancel (hκ : κ ≠ 0) (hlam : lam ≠ 0) (z : ℝ) :
    lam * (κ / lam * z) / κ = z := by
  field_simp

/-- For a positive field `Z`, the field `(κ/λ) log Z` is a Hopf–Cole solution if and only if `Z` is
a mild solution of the stochastic heat equation. -/
theorem isLineHopfColeSolution_log_iff (hκ : κ ≠ 0) (hlam : lam ≠ 0) (hZ : ∀ r x ω, 0 < Z r x ω) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ (fun r x ω ↦ κ / lam * log (Z r x ω)) ↔
      IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ Z := by
  simp only [isLineHopfColeSolution_iff, mul_div_mul_div_cancel hκ hlam, exp_log (hZ _ _ _)]

/-- **The Hopf–Cole transform.** For `κ, λ ≠ 0` the map `h ↦ exp (λ h / κ)` is a bijection from the
Hopf–Cole solutions of the KPZ equation to the positive mild solutions of the stochastic heat
equation with coupling `λ σ / κ`. -/
theorem bijOn_exp_isLineHopfColeSolution (hκ : κ ≠ 0) (hlam : lam ≠ 0) :
    BijOn (fun (h : ℝ≥0 → ℝ → Ω → ℝ) r x ω ↦ exp (lam * h r x ω / κ))
      {h | IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h}
      {Z | IsLineWalshMildSolution κ (lam * σ / κ) ℱ t₀ W P T Z₀ Z ∧ ∀ r x ω, 0 < Z r x ω} := by
  refine ⟨fun h hh ↦ ⟨hh, fun _ _ _ ↦ exp_pos _⟩, fun h _ h' _ heq ↦ ?_, fun Z ⟨hZ, hpos⟩ ↦
    ⟨_, (isLineHopfColeSolution_log_iff hκ hlam hpos).2 hZ, ?_⟩⟩
  · ext r x ω
    simpa [hκ, hlam, div_left_inj₀] using congrFun (congrFun (congrFun heq r) x) ω
  · ext r x ω
    dsimp only
    rw [mul_div_mul_div_cancel hκ hlam, exp_log (hpos _ _ _)]

/-- **Reflection.** The field `-h` solves the KPZ equation with the constants `κ, -λ, -σ` if and
only if `h` solves it with the constants `κ, λ, σ`, with the same noise and initial datum. -/
theorem isLineHopfColeSolution_neg_iff :
    IsLineHopfColeSolution κ (-lam) (-σ) ℱ t₀ W P T Z₀ (-h) ↔
      IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h := by
  simp only [isLineHopfColeSolution_iff, Pi.neg_apply, neg_mul_neg]

/-- **Multiples of the noise.** For `c ≠ 0` the solutions with the noise strength `σ` driven by
`c W` are the solutions with the noise strength `σ c` driven by `W`. -/
theorem isLineHopfColeSolution_smul_noise_iff {c : ℝ} (hc : c ≠ 0) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ (c • W) P T Z₀ h ↔
      IsLineHopfColeSolution κ lam (σ * c) ℱ t₀ W P T Z₀ h := by
  rw [isLineHopfColeSolution_iff, isLineHopfColeSolution_iff,
    isLineWalshMildSolution_smul_noise_iff hc, ← mul_assoc, mul_div_right_comm (lam * σ)]

/-- **The sign of the noise.** The solutions driven by `-W` are the solutions driven by `W` with `σ`
replaced by `-σ`. If `W` is a space-time white noise, so is `-W`
(`TauCeti.IsSpaceTimeWhiteNoise.neg`). -/
theorem isLineHopfColeSolution_neg_noise_iff :
    IsLineHopfColeSolution κ lam σ ℱ t₀ (-W) P T Z₀ h ↔
      IsLineHopfColeSolution κ lam (-σ) ℱ t₀ W P T Z₀ h := by
  simpa using isLineHopfColeSolution_smul_noise_iff (W := W) (neg_ne_zero.2 one_ne_zero)

/-- **The sign of the nonlinearity.** The field `-h` solves the equation with the constants
`κ, -λ, σ` driven by `W` if and only if `h` solves the equation with the constants `κ, λ, σ` driven
by `-W`. For `κ = λ = σ = 1` this relates the solutions `-log Z` of Amir, Corwin and Quastel to the
canonical equation. -/
theorem isLineHopfColeSolution_neg_lam_iff :
    IsLineHopfColeSolution κ (-lam) σ ℱ t₀ W P T Z₀ (-h) ↔
      IsLineHopfColeSolution κ lam σ ℱ t₀ (-W) P T Z₀ h := by
  rw [isLineHopfColeSolution_neg_noise_iff]
  simpa using isLineHopfColeSolution_neg_iff (σ := -σ)

/-- **Translation in time.** The solutions after `t₀ + c` driven by the noise translated by `c` are
the solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isLineHopfColeSolution_translateTime_iff (c : ℝ) :
    IsLineHopfColeSolution κ lam σ ℱ (t₀ + c) (fun φ ↦ W (translateTime volume c φ)) P T Z₀ h ↔
      IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h :=
  isLineWalshMildSolution_translateTime_iff c

namespace IsLineHopfColeSolution

/-- A Hopf–Cole solution with `κ, λ ≠ 0` is a predictable field. -/
theorem isPredictableField (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h) (hκ : κ ≠ 0)
    (hlam : lam ≠ 0) : IsPredictableField ℱ h := by
  have := (isPredictableField_iff.1 hh.toIsWalshMildSolution.isPredictableField).log.const_mul
    (κ / lam)
  refine isPredictableField_iff.2 ?_
  convert this using 2 with p
  rw [log_exp]
  field_simp

/-- A solution up to the time `T` is a solution up to every earlier time. -/
theorem mono (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h) {S : ℝ≥0} (hS : S ≤ T) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P S Z₀ h :=
  IsLineWalshMildSolution.mono hh hS

/-- **Modifications.** A predictable field that agrees with a solution almost surely at every time
in `(0, T]` and every point is a solution. -/
theorem congr [SFinite P] (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h)
    (hh' : IsPredictableField ℱ h') (heq : ∀ r ∈ Ioc 0 T, ∀ x, h r x =ᵐ[P] h' r x) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h' :=
  IsLineWalshMildSolution.congr hh
    (isPredictableField_iff.2 (((isPredictableField_iff.1 hh').const_mul lam).div_const κ).exp)
    fun r hr x ↦ (heq r hr x).mono fun ω hω ↦ by simp only [hω]

/-- For `κ = 0` the kernel is zero and `exp (λ h / κ) = 1` by convention, so a solution exists only
up to the time `T = 0`, where every field is a solution, from every datum of a mild solution. -/
private theorem of_zero_diffusivity [NeZero P]
    (hh : IsLineHopfColeSolution 0 lam σ ℱ t₀ W P T Z₀ h) {β : ℝ} {Z₀' : Ω → Measure ℝ}
    (hZ : IsLineWalshMildSolution 0 β ℱ t₀ W P T Z₀' Z) :
    IsLineHopfColeSolution 0 lam σ ℱ t₀ W P T Z₀' h' := by
  obtain rfl : T = 0 := by
    by_contra hT
    obtain ⟨I, -, hI⟩ := hh.toIsWalshMildSolution.exists_isWalshIntegral T
      ⟨pos_iff_ne_zero.2 hT, le_rfl⟩ 0 (mem_univ _)
    obtain ⟨ω, hω⟩ := hI.exists
    simp at hω
  have hpred := hh.toIsWalshMildSolution.isPredictableField
  simp only [div_zero, exp_zero] at hpred
  refine ⟨⟨by simpa only [div_zero, exp_zero] using hpred, hZ.measurable_initial, ?_, ?_⟩,
    hZ.ae_integrable_exp⟩ <;> simp

/-- **Random factors of the datum.** Let `c` be a positive random variable known at the initial
time. If `h` is a solution with initial datum `Z₀`, then `h + (κ/λ) log c` is a solution with
initial datum `c Z₀`. -/
theorem add_log_of_measurable_zero (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T Z₀ h)
    (hlam : lam ≠ 0) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0}
    (hc : Measurable[ℱ 0] c) (hc₀ : ∀ ω, 0 < c ω) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω)
      fun r x ω ↦ h r x ω + κ / lam * log (c ω) := by
  have hmul := IsLineWalshMildSolution.mul_of_measurable_zero hh hW hc
  rcases eq_or_ne κ 0 with rfl | hκ
  · have := hW.isProbabilityMeasure
    exact hh.of_zero_diffusivity hmul
  have key (a : ℝ) (ω : Ω) :
      exp (lam * (a + κ / lam * log (c ω)) / κ) = c ω * exp (lam * a / κ) := by
    rw [mul_add, add_div, mul_div_mul_div_cancel hκ hlam, exp_add, mul_comm,
      exp_log (NNReal.coe_pos.2 (hc₀ ω))]
  simpa only [isLineHopfColeSolution_iff, key] using hmul

/-- **Recentring.** Let `a` be a random variable known at the initial time. If `h` is a solution
with the initial profile `h₀`, then `h + a` is a solution with the initial profile `h₀ + a`. In
particular the solution may be recentred so that its initial profile vanishes at a point. -/
theorem add_of_measurable_zero {h₀ : ℝ → Ω → ℝ}
    (hh : IsLineHopfColeSolution κ lam σ ℱ t₀ W P T (hopfColeDatum κ lam volume h₀) h)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {a : Ω → ℝ} (ha : Measurable[ℱ 0] a) :
    IsLineHopfColeSolution κ lam σ ℱ t₀ W P T
      (hopfColeDatum κ lam volume fun y ω ↦ h₀ y ω + a ω) fun r x ω ↦ h r x ω + a ω := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa only [isLineHopfColeSolution_iff, hopfColeDatum_def, zero_mul] using hh
  have hlog := hh.add_log_of_measurable_zero hlam hW
    (((ha.const_mul lam).div_const κ).exp.real_toNNReal) fun ω ↦ Real.toNNReal_pos.2 (exp_pos _)
  rw [← hopfColeDatum_add] at hlog
  rcases eq_or_ne κ 0 with rfl | hκ
  · have := hW.isProbabilityMeasure
    exact hh.of_zero_diffusivity hlog
  have key (ω : Ω) : κ / lam * log (exp (lam * a ω / κ)).toNNReal = a ω := by
    rw [Real.coe_toNNReal _ (exp_pos _).le, log_exp]
    field_simp
  simpa only [key] using hlog

end IsLineHopfColeSolution

/-- **Quadratic profiles.** If `λ a / κ > 0`, then the initial profile `y ↦ a y²` has no Hopf–Cole
solution, on any time interval: its datum `exp (λ a y² / κ) dy` does not have Gaussian growth at
every rate. -/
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
    dsimp only
    rw [mul_div_mul_div_cancel hκ.ne' hlam,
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
    refine (integrable_hopfColeDatum_iff (by fun_prop)).2 (((integrable_exp_neg_mul_sq
      (half_pos hc)).const_mul (exp ((lam * a / κ) ^ 2 / (2 * c)))).mono' (by fun_prop)
        (.of_forall fun y ↦ ?_))
    rw [← exp_add, ← exp_add, norm_of_nonneg (exp_pos _).le, exp_le_exp, ← sub_nonneg]
    have : (lam * a / κ) ^ 2 / (2 * c) + -(c / 2) * y ^ 2 - (lam * (a * y) / κ + -c * y ^ 2) =
      (lam * a / κ - c * y) ^ 2 / (2 * c) := by field_simp; ring
    rw [this]
    positivity
  have hdatum : hopfColeDatum κ lam volume (fun y (_ : Ω) ↦ a * y) =
      fun _ ↦ hopfColeDatum κ lam volume (fun y (_ : Ω) ↦ a * y) ω₀ := by
    simp only [hopfColeDatum_def]
  rw [isLineHopfColeSolution_iff, mul_zero, zero_div, hdatum]
  refine (isLineWalshMildSolution_gaussWeierstrass hW hint κ T).congr
    (.of_measurable (f := fun r x ↦ exp (lam * (a * x + lam * a ^ 2 * r / 2) / κ)) (by fun_prop))
    fun r hr x ↦ .of_forall fun ω ↦ ?_
  have hr₀ : 0 < κ * r / 2 := by have := NNReal.coe_pos.2 hr.1; positivity
  have hexp (y : ℝ) : exp (lam * (a * y) / κ) * heatKernel (κ * r / 2) (x - y) =
      heatKernel (κ * r / 2) (x - y) * exp (lam * a / κ * y) := by
    rw [mul_comm]
    ring_nf
  rw [gaussWeierstrass_def, integral_hopfColeDatum (by fun_prop)]
  simp only [hexp]
  rw [integral_heatKernel_real_sub_mul_exp hr₀]
  congr 1
  field_simp

end TauCeti
