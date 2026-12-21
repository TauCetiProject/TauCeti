/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Little-o remainders evaluated along variables bounded in probability

Let `rᵢ → ∞` be rates and let the rescaled deviations `rᵢ (Tᵢ - θ)` be bounded in probability.
If `φ(x) = o(‖x - θ‖ᵏ)` as `x → θ`, then `rᵢᵏ φ(Tᵢ) → 0` in probability. This is the step
`o(‖Tᵢ - θ‖ᵏ) = o_P(rᵢ⁻ᵏ)` of the `o_P`/`O_P` calculus, used to discard Taylor remainders in delta
method arguments.

## Main results

* `TauCeti.tendstoInProbability_pow_smul_of_isLittleO`: if `φ = o(‖x - θ‖ᵏ)` at `θ`, `‖rᵢ‖ → ∞`
  and `rᵢ (Tᵢ - θ)` is bounded in probability, on measure spaces that may vary with `i`, then
  `rᵢᵏ φ(Tᵢ)` tends to `0` in probability.
* `TauCeti.tendstoInMeasure_pow_smul_of_isLittleO`: if `φ = o(‖x - θ‖ᵏ)` at `θ`, `rᵢ → ∞` and
  `rᵢ (Tᵢ - θ)` is bounded in probability, then `rᵢᵏ φ(Tᵢ)` tends to `0` in measure, for real
  rates on one measure space.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 2.12.
-/

public section

open Filter MeasureTheory Asymptotics
open scoped Topology ENNReal NNReal

namespace TauCeti

/-- Let `φ(x) = o(‖x - θ‖ᵏ)` at `θ`, let the rates satisfy `‖rᵢ‖ → ∞`, and let the rescaled
deviations `rᵢ (Tᵢ - θ)`, on measure spaces that may vary with `i`, be bounded in probability: for
every `γ > 0` some radius `R` has `μᵢ {‖rᵢ (Tᵢ - θ)‖ ≥ R} ≤ γ` eventually. Then `rᵢᵏ φ(Tᵢ) → 0` in
probability. The measures need not be finite, and no measurability is required. -/
theorem tendstoInProbability_pow_smul_of_isLittleO {ι 𝕜 E F : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {l : Filter ι} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ι → 𝕜} (hr : Tendsto (fun i ↦ ‖r i‖) l atTop) {T : ∀ i, Ω i → E} {θ : E} {φ : E → F}
    {k : ℕ} (hφ : φ =o[𝓝 θ] fun x ↦ ‖x - θ‖ ^ k)
    (hbdd : ∀ γ : ℝ≥0∞, 0 < γ → ∃ R : ℝ≥0, ∀ᶠ i in l, μ i {ω | R ≤ ‖r i • (T i ω - θ)‖₊} ≤ γ) :
    TendstoInProbability μ (fun i ω ↦ r i ^ k • φ (T i ω)) l 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun γ hγ ↦ ?_
  obtain ⟨R, hR⟩ := hbdd γ hγ
  have hRk : 0 < (R : ℝ) ^ k + 1 := by positivity
  obtain ⟨δ, hδ, hφδ⟩ := Metric.eventually_nhds_iff.1 (hφ.bound (div_pos hε hRk))
  filter_upwards [hR, hr.eventually_gt_atTop (R / δ), hr.eventually_gt_atTop 0]
    with i hi hrR hr0
  refine le_trans (measure_mono fun ω hω ↦ ?_) hi
  -- Off the event `‖rᵢ (Tᵢ - θ)‖ ≥ R`, the point `Tᵢ` is within `δ` of `θ`, where
  -- `‖rᵢᵏ φ(Tᵢ)‖ ≤ η ‖rᵢ (Tᵢ - θ)‖ᵏ ≤ η Rᵏ < ε` for `η = ε / (Rᵏ + 1)`.
  by_contra hlt
  have hlt : ‖r i‖ * ‖T i ω - θ‖ < R := by
    simpa [← NNReal.coe_lt_coe, norm_smul] using hlt
  have hTδ : dist (T i ω) θ < δ := by
    rw [dist_eq_norm]
    rw [div_lt_iff₀ hδ] at hrR
    nlinarith [norm_nonneg (T i ω - θ)]
  have hle := hφδ hTδ
  rw [norm_pow, norm_norm] at hle
  have hω : ε ≤ ‖r i‖ ^ k * ‖φ (T i ω)‖ := by
    simpa [norm_smul] using hω
  have hpow : (‖r i‖ * ‖T i ω - θ‖) ^ k ≤ (R : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hlt.le k
  have hsmall : ‖r i‖ ^ k * ‖φ (T i ω)‖ < ε :=
    calc ‖r i‖ ^ k * ‖φ (T i ω)‖
        ≤ ‖r i‖ ^ k * (ε / ((R : ℝ) ^ k + 1) * ‖T i ω - θ‖ ^ k) := by gcongr
      _ = ε / ((R : ℝ) ^ k + 1) * (‖r i‖ * ‖T i ω - θ‖) ^ k := by ring
      _ ≤ ε / ((R : ℝ) ^ k + 1) * (R : ℝ) ^ k := by gcongr
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hRk]
        nlinarith
  exact absurd hω (not_le.2 hsmall)

/-- If `φ(x) = o(‖x - θ‖ᵏ)` at `θ` and the rescaled deviations `rᵢ (Tᵢ - θ)` are bounded in
probability, with `rᵢ → ∞`, then `rᵢᵏ φ(Tᵢ) → 0` in probability. This is the case of real rates and
one measure space of `TauCeti.tendstoInProbability_pow_smul_of_isLittleO`. -/
theorem tendstoInMeasure_pow_smul_of_isLittleO {ι Ω E F : Type*} {l : Filter ι}
    {_ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {r : ι → ℝ} (hr : Tendsto r l atTop)
    {T : ι → Ω → E} {θ : E} {φ : E → F} {k : ℕ} (hφ : φ =o[𝓝 θ] fun x ↦ ‖x - θ‖ ^ k)
    (hbdd : ∀ γ : ℝ≥0∞, 0 < γ → ∃ R : ℝ≥0, ∀ᶠ i in l, μ {ω | R ≤ ‖r i • (T i ω - θ)‖₊} ≤ γ) :
    TendstoInMeasure μ (fun i ω ↦ r i ^ k • φ (T i ω)) l 0 :=
  tendstoInProbability_iff_tendstoInMeasure.1
    (tendstoInProbability_pow_smul_of_isLittleO (tendsto_norm_atTop_atTop.comp hr) hφ hbdd)

end TauCeti
