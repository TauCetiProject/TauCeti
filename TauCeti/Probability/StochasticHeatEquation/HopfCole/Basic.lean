/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Hopf–Cole solutions of the KPZ equation

Let `ξ` be a space-time white noise on `ℝ × E`, where `E` is the line or an interval. The square in
the Kardar–Parisi–Zhang equation

`∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ξ`

has no classical meaning, because solutions are not expected to be differentiable in space. The
Hopf–Cole transform `Z = exp (λ h / κ)` formally solves the linear equation
`∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ξ`; for a forcing that is a function this is the theorem
`TauCeti.deriv_exp_mul_div_eq_iff`. So `h` is called a *Hopf–Cole solution* if `exp (λ h / κ)` is a
mild solution of the stochastic heat equation with coupling `λ σ / κ`, in the sense of
`TauCeti.IsWalshMildSolution`. As there, the operator `(κ/2) ∂²_x` and its boundary conditions enter
through a kernel `K_t(x, y)`, which is arbitrary here. The constants are meant to satisfy `κ > 0`
and `λ ≠ 0`; a theorem states the hypotheses where it needs them. The canonical constants are
`κ = λ = σ = 1`.

The initial datum is that of `Z`, a random measure `Z₀`. A random initial profile `h₀` gives the
measure `exp (λ h₀(y) / κ) ν(dy)` (`TauCeti.hopfColeDatum`). A point mass, the *narrow wedge*, comes
from no profile. A solution is real-valued, so the field `Z` is positive.

The equation on the line, where `K` is the heat kernel, is treated in
`TauCeti.Probability.StochasticHeatEquation.HopfCole.Line`.

## Main definitions

* `TauCeti.hopfColeDatum κ lam ν h₀`: the random measure `exp (λ h₀ / κ) ν`.
* `TauCeti.IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h`: the field `h` is a Hopf–Cole solution.

## Main results

* `TauCeti.bijOn_exp_isHopfColeSolution`: `h ↦ exp (λ h / κ)` is a bijection from the Hopf–Cole
  solutions to the positive mild solutions of the stochastic heat equation.
* `TauCeti.isHopfColeSolution_neg_iff`, `TauCeti.isHopfColeSolution_neg_noise_iff`,
  `TauCeti.isHopfColeSolution_neg_lam_iff`: changes of sign of `h`, of the noise and of the
  nonlinearity.
* `TauCeti.IsHopfColeSolution.add_log_of_measurable_zero`: multiplying the initial datum by a
  positive random variable `c` known at the initial time adds `(κ/λ) log c` to the solution, and
  `TauCeti.IsHopfColeSolution.add_of_measurable_zero`: adding a random variable known at the
  initial time to the initial profile adds it to the solution.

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

/-- The mass that the initial datum of a profile gives to a measurable set. -/
@[simp]
theorem hopfColeDatum_apply {A : Set E} (hA : MeasurableSet A) :
    hopfColeDatum κ lam ν h₀ ω A = ∫⁻ y in A, ENNReal.ofReal (exp (lam * h₀ y ω / κ)) ∂ν := by
  rw [hopfColeDatum_def, withDensity_apply _ hA]

/-- The datum of a jointly measurable profile is a random measure. The measure `ν` is arbitrary. -/
theorem measurable_hopfColeDatum {mΩ : MeasurableSpace Ω}
    (h : Measurable fun p : Ω × E ↦ h₀ p.2 p.1) : Measurable (hopfColeDatum κ lam ν h₀) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp only [hopfColeDatum_apply hA]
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
  rw [hopfColeDatum_def, MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
    (.of_forall fun _ ↦ (exp_pos _).le)]
  simp only [smul_eq_mul]

/-- Integration against the datum of a profile. -/
theorem integral_hopfColeDatum (h : AEMeasurable (fun y ↦ h₀ y ω) ν) (f : E → ℝ) :
    ∫ y, f y ∂hopfColeDatum κ lam ν h₀ ω = ∫ y, exp (lam * h₀ y ω / κ) * f y ∂ν := by
  rw [hopfColeDatum_def, MeasureTheory.integral_withDensity_ofReal (by fun_prop)
    (.of_forall fun _ ↦ (exp_pos _).le)]
  simp only [smul_eq_mul]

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

/-- The profile `-h₀` gives for the constants `κ, -λ` the same datum as `h₀` for `κ, λ`. -/
@[simp]
theorem hopfColeDatum_neg (κ lam : ℝ) (ν : Measure E) (h₀ : E → Ω → ℝ) :
    hopfColeDatum κ (-lam) ν (-h₀) = hopfColeDatum κ lam ν h₀ := by
  simp only [hopfColeDatum_def, Pi.neg_apply, neg_mul_neg]

end Datum

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure E}
  {ℱ : Filtration ℝ≥0 mΩ} {K : ℝ → E → E → ℝ} {D : Set E} {κ lam σ t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ} {T : ℝ≥0} {Z₀ : Ω → Measure E}
  {Z h h' : ℝ≥0 → E → Ω → ℝ}

/-- **Hopf–Cole solutions.** The random field `h` is a Hopf–Cole solution on `(t₀, t₀ + T] × D`,
with times counted from `t₀`, of the KPZ equation `∂_t h = (κ/2) ∂²_x h + (λ/2) (∂_x h)² + σ ξ`
driven by the space-time noise `W`, with initial datum the random measure `Z₀`: the field
`Z = exp (λ h / κ)` is a mild solution of the stochastic heat equation
`∂_t Z = (κ/2) ∂²_x Z + (λ σ / κ) Z ξ` with initial datum `Z₀`. Here `K` stands for the kernel of
`∂_t = (κ/2) ∂²_x` with the boundary conditions of `Z`. The definition is meant for `κ > 0` and
`λ ≠ 0`. -/
def IsHopfColeSolution (K : ℝ → E → E → ℝ) (D : Set E) (κ lam σ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (t₀ : ℝ) (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0)
    (Z₀ : Ω → Measure E) (h : ℝ≥0 → E → Ω → ℝ) : Prop :=
  IsWalshMildSolution K D (lam * σ / κ) ℱ t₀ W P T Z₀ fun r x ω ↦ exp (lam * h r x ω / κ)

/-- The defining property of a Hopf–Cole solution. -/
theorem isHopfColeSolution_iff : IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h ↔
    IsWalshMildSolution K D (lam * σ / κ) ℱ t₀ W P T Z₀ fun r x ω ↦ exp (lam * h r x ω / κ) :=
  Iff.rfl

/-- The scalar maps `z ↦ (κ/λ) z` and `a ↦ λ a / κ` are inverse to each other. -/
private theorem mul_div_mul_div_cancel (hκ : κ ≠ 0) (hlam : lam ≠ 0) (z : ℝ) :
    lam * (κ / lam * z) / κ = z := by
  field_simp

/-- For a positive field `Z`, the field `(κ/λ) log Z` is a Hopf–Cole solution if and only if `Z` is
a mild solution of the stochastic heat equation. -/
theorem isHopfColeSolution_log_iff (hκ : κ ≠ 0) (hlam : lam ≠ 0) (hZ : ∀ r x ω, 0 < Z r x ω) :
    IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ (fun r x ω ↦ κ / lam * log (Z r x ω)) ↔
      IsWalshMildSolution K D (lam * σ / κ) ℱ t₀ W P T Z₀ Z := by
  simp only [isHopfColeSolution_iff, mul_div_mul_div_cancel hκ hlam, exp_log (hZ _ _ _)]

/-- **The Hopf–Cole transform.** For `κ, λ ≠ 0` the map `h ↦ exp (λ h / κ)` is a bijection from the
Hopf–Cole solutions of the KPZ equation to the positive mild solutions of the stochastic heat
equation with coupling `λ σ / κ`. -/
theorem bijOn_exp_isHopfColeSolution (hκ : κ ≠ 0) (hlam : lam ≠ 0) :
    BijOn (fun (h : ℝ≥0 → E → Ω → ℝ) r x ω ↦ exp (lam * h r x ω / κ))
      {h | IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h}
      {Z | IsWalshMildSolution K D (lam * σ / κ) ℱ t₀ W P T Z₀ Z ∧ ∀ r x ω, 0 < Z r x ω} := by
  refine ⟨fun h hh ↦ ⟨isHopfColeSolution_iff.1 hh, fun _ _ _ ↦ exp_pos _⟩, fun h _ h' _ heq ↦ ?_,
    fun Z ⟨hZ, hpos⟩ ↦ ⟨_, (isHopfColeSolution_log_iff hκ hlam hpos).2 hZ, ?_⟩⟩
  · ext r x ω
    simpa [hκ, hlam, div_left_inj₀] using congrFun (congrFun (congrFun heq r) x) ω
  · ext r x ω
    dsimp only
    rw [mul_div_mul_div_cancel hκ hlam, exp_log (hpos _ _ _)]

/-- **Reflection.** The field `-h` solves the KPZ equation with the constants `κ, -λ, -σ` if and
only if `h` solves it with the constants `κ, λ, σ`, with the same noise and initial datum. If the
datum is that of a profile `h₀`, it is also that of `-h₀` for `-λ` (`TauCeti.hopfColeDatum_neg`). -/
theorem isHopfColeSolution_neg_iff :
    IsHopfColeSolution K D κ (-lam) (-σ) ℱ t₀ W P T Z₀ (-h) ↔
      IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h := by
  simp only [isHopfColeSolution_iff, Pi.neg_apply, neg_mul_neg]

/-- **Multiples of the noise.** For `c ≠ 0` the solutions with the noise strength `σ` driven by
`c W` are the solutions with the noise strength `σ c` driven by `W`. -/
theorem isHopfColeSolution_smul_noise_iff {c : ℝ} (hc : c ≠ 0) :
    IsHopfColeSolution K D κ lam σ ℱ t₀ (c • W) P T Z₀ h ↔
      IsHopfColeSolution K D κ lam (σ * c) ℱ t₀ W P T Z₀ h := by
  rw [isHopfColeSolution_iff, isHopfColeSolution_iff, isWalshMildSolution_smul_noise_iff hc,
    ← mul_assoc, mul_div_right_comm (lam * σ)]

/-- **The sign of the noise.** The solutions driven by `-W` are the solutions driven by `W` with `σ`
replaced by `-σ`. If `W` is a space-time white noise, so is `-W`
(`TauCeti.IsSpaceTimeWhiteNoise.neg`). -/
theorem isHopfColeSolution_neg_noise_iff :
    IsHopfColeSolution K D κ lam σ ℱ t₀ (-W) P T Z₀ h ↔
      IsHopfColeSolution K D κ lam (-σ) ℱ t₀ W P T Z₀ h := by
  simpa using isHopfColeSolution_smul_noise_iff (W := W) (neg_ne_zero.2 one_ne_zero)

/-- **The sign of the nonlinearity.** The field `-h` solves the equation with the constants
`κ, -λ, σ` driven by `W` if and only if `h` solves the equation with the constants `κ, λ, σ` driven
by `-W`. For `κ = λ = σ = 1` this relates the solutions `-log Z` of Amir, Corwin and Quastel to the
canonical equation. -/
theorem isHopfColeSolution_neg_lam_iff :
    IsHopfColeSolution K D κ (-lam) σ ℱ t₀ W P T Z₀ (-h) ↔
      IsHopfColeSolution K D κ lam σ ℱ t₀ (-W) P T Z₀ h := by
  rw [isHopfColeSolution_neg_noise_iff]
  simpa using isHopfColeSolution_neg_iff (σ := -σ)

/-- **Translation in time.** The solutions after `t₀ + c` driven by the noise translated by `c` are
the solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isHopfColeSolution_translateTime_iff (c : ℝ) :
    IsHopfColeSolution K D κ lam σ ℱ (t₀ + c) (fun φ ↦ W (translateTime ν c φ)) P T Z₀ h ↔
      IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h := by
  simp only [isHopfColeSolution_iff, isWalshMildSolution_translateTime_iff]

namespace IsHopfColeSolution

/-- A Hopf–Cole solution with `κ, λ ≠ 0` is a predictable field. -/
theorem isPredictableField (hh : IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h) (hκ : κ ≠ 0)
    (hlam : lam ≠ 0) : IsPredictableField ℱ h := by
  have := (isPredictableField_iff.1
    (isHopfColeSolution_iff.1 hh).isPredictableField).log.const_mul (κ / lam)
  refine isPredictableField_iff.2 ?_
  convert this using 2 with p
  rw [log_exp]
  field_simp

/-- A solution up to the time `T` is a solution up to every earlier time and on every smaller set of
points. -/
theorem mono (hh : IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h) {S : ℝ≥0} (hS : S ≤ T)
    {D' : Set E} (hD : D' ⊆ D) : IsHopfColeSolution K D' κ lam σ ℱ t₀ W P S Z₀ h :=
  isHopfColeSolution_iff.2 ((isHopfColeSolution_iff.1 hh).mono hS hD)

/-- **Modifications.** Suppose that `(t, y) ↦ K_t(x, y)` is measurable for every `x ∈ D` and that
the noise lives on `D`. Then a predictable field that agrees with a solution almost surely at every
time in `(0, T]` and every point of `D` is a solution. -/
theorem congr [SFinite P] [SFinite ν] (hh : IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h)
    (hK : ∀ x ∈ D, Measurable fun p : ℝ × E ↦ K p.1 x p.2) (hD : ∀ᵐ y ∂ν, y ∈ D)
    (hh' : IsPredictableField ℱ h') (heq : ∀ r ∈ Ioc 0 T, ∀ x ∈ D, h r x =ᵐ[P] h' r x) :
    IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h' :=
  isHopfColeSolution_iff.2 <| (isHopfColeSolution_iff.1 hh).congr hK hD
    (isPredictableField_iff.2 (((isPredictableField_iff.1 hh').const_mul lam).div_const κ).exp)
    fun r hr x hx ↦ (heq r hr x hx).mono fun ω hω ↦ by simp only [hω]

/-- **Random factors of the datum.** Let `κ, λ ≠ 0`, and let `c` be a positive random variable known
at the initial time. If `h` is a solution with initial datum `Z₀`, then `h + (κ/λ) log c` is a
solution with initial datum `c Z₀`. -/
theorem add_log_of_measurable_zero [SFinite ν]
    (hh : IsHopfColeSolution K D κ lam σ ℱ t₀ W P T Z₀ h) (hκ : κ ≠ 0) (hlam : lam ≠ 0)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0} (hc : Measurable[ℱ 0] c)
    (hc₀ : ∀ ω, 0 < c ω) :
    IsHopfColeSolution K D κ lam σ ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω)
      fun r x ω ↦ h r x ω + κ / lam * log (c ω) := by
  have key (a : ℝ) (ω : Ω) :
      exp (lam * (a + κ / lam * log (c ω)) / κ) = c ω * exp (lam * a / κ) := by
    rw [mul_add, add_div, mul_div_mul_div_cancel hκ hlam, exp_add, mul_comm,
      exp_log (NNReal.coe_pos.2 (hc₀ ω))]
  simpa only [isHopfColeSolution_iff, key] using
    (isHopfColeSolution_iff.1 hh).mul_of_measurable_zero hW hc

/-- **Recentring.** Let `a` be a random variable known at the initial time. If `h` is a solution
with the initial profile `h₀`, then `h + a` is a solution with the initial profile `h₀ + a`. The
reference measure `μ` of the profile is arbitrary. If the value `h₀(x₀)` at a point is known at the
initial time, then `a = -h₀(x₀)` recentres the profile at `x₀`. -/
theorem add_of_measurable_zero [SFinite ν] {μ : Measure E} {h₀ : E → Ω → ℝ}
    (hh : IsHopfColeSolution K D κ lam σ ℱ t₀ W P T (hopfColeDatum κ lam μ h₀) h)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {a : Ω → ℝ} (ha : Measurable[ℱ 0] a) :
    IsHopfColeSolution K D κ lam σ ℱ t₀ W P T
      (hopfColeDatum κ lam μ fun y ω ↦ h₀ y ω + a ω) fun r x ω ↦ h r x ω + a ω := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa only [isHopfColeSolution_iff, hopfColeDatum_def, zero_mul] using hh
  rcases eq_or_ne κ 0 with rfl | hκ
  · simpa only [isHopfColeSolution_iff, hopfColeDatum_def, div_zero] using hh
  have hlog := hh.add_log_of_measurable_zero hκ hlam hW
    (((ha.const_mul lam).div_const κ).exp.real_toNNReal) fun ω ↦ Real.toNNReal_pos.2 (exp_pos _)
  have key (ω : Ω) : κ / lam * log (exp (lam * a ω / κ)).toNNReal = a ω := by
    rw [Real.coe_toNNReal _ (exp_pos _).le, log_exp]
    field_simp
  simpa only [← hopfColeDatum_add, key] using hlog

end IsHopfColeSolution

end TauCeti
