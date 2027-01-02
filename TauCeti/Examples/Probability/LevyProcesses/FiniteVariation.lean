/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.InfinitelyDivisible.Gamma
public import TauCeti.Probability.LevyProcesses.FiniteVariation
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.Probability.BrownianMotion.LevyTriplet
import TauCeti.Probability.Distributions.Cauchy.LevyTriplet
import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Subordinator

/-!
# Examples: which Lévy processes have paths of finite variation

The criterion `TauCeti.IsLevyProcess.ae_boundedVariationOn_iff`, which says that almost every path
of a Lévy process with triplet `(b, σ², ν)` has bounded variation on bounded intervals if and only
if `σ² = 0` and `∫ min (1, |x|) dν < ∞`, on three processes.

* The gamma process, with `ν(dx) = a x⁻¹ e^{-r x} dx` on `(0, ∞)`, satisfies both conditions. Its
  paths are nondecreasing, and the variation on `[0, t]` is the value at time `t`.
* Brownian motion with drift, `t ↦ b t + σ B t`, has `ν = 0`, so only the condition `σ² = 0` can
  fail. For `σ ≠ 0` almost every path has unbounded variation on every interval.
* A stable process of index `α` and positive scale has paths of finite variation if and only if
  `α < 1`. For the Cauchy process, `α = 1`, only the condition on `ν` fails: `σ² = 0`,
  `ν(dx) = dx / (π x²)` and `∫ min (1, |x|) dν = ∞`. Almost every path has unbounded variation on
  every interval.

So neither condition of the criterion can be dropped.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 21.9.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.FiniteVariation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-! ### The gamma process -/

/-- The gamma triplet satisfies the two conditions of the criterion. -/
example (a : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (LevyTriplet.gamma a hr).gaussVar = 0 ∧
      ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂(LevyTriplet.gamma a hr).levyMeasure < ∞ := by
  refine ⟨LevyTriplet.gamma_gaussVar a hr, ?_⟩
  rw [LevyTriplet.gamma_levyMeasure]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_)
    (integrable_min_one_gammaLevyMeasure a hr).lintegral_lt_top
  filter_upwards [ae_pos_gammaLevyMeasure a r] with x hx
  rw [abs_of_pos hx]

/-- **The gamma process.** Almost every path is nondecreasing, and its variation on `[0, t]` is the
value `X t`, which is finite. -/
example (hX : IsLevyProcess X P) {a : ℝ≥0} (ha : 0 < a) {r : ℝ} (hr : 0 < r)
    (h1 : P.map (X 1) = gammaMeasure a r) :
    ∀ᵐ ω ∂P, Monotone (X · ω) ∧ ∀ t : ℝ≥0,
      eVariationOn (X · ω) (Icc 0 t) = ENNReal.ofReal (X t ω) ∧
        BoundedVariationOn (X · ω) (Icc 0 t) := by
  have hT : HasLevyTriplet (P.map (X 1)) (.gamma a hr) := h1 ▸ hasLevyTriplet_gammaMeasure ha hr
  have hmono := hX.ae_monotone hT (LevyTriplet.gamma_gaussVar a hr)
    (by simpa using (ae_pos_gammaLevyMeasure a r).mono fun _ ↦ le_of_lt)
    (by simpa using integrable_min_one_gammaLevyMeasure a hr)
    (LevyTriplet.gamma_drift_sub_setIntegral_eq_zero a hr).ge
  filter_upwards [hmono, hX.ae_eval_zero] with ω hω h0
  refine ⟨hω, fun t ↦ ?_⟩
  have hV : eVariationOn (X · ω) (Icc 0 t) = ENNReal.ofReal (X t ω) := by
    have h := (hω.monotoneOn (Icc 0 t)).eVariationOn_eq (left_mem_Icc.2 zero_le)
      (right_mem_Icc.2 zero_le)
    simpa [h0] using h
  exact ⟨hV, by simp [BoundedVariationOn, hV]⟩

/-! ### Brownian motion with drift -/

/-- **Brownian motion with drift.** The paths of `t ↦ b t + σ B t` have almost surely bounded
variation on bounded intervals only in the case `σ = 0` of a pure drift. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (b σ : ℝ) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, BoundedVariationOn (fun s : ℝ≥0 ↦ b * s + σ * B s ω) (Icc 0 t)) ↔
      σ = 0 := by
  rw [((IsLevyProcess.of_isBrownianReal hB hm).affine b σ).ae_boundedVariationOn_iff
    (T := .gaussian b (.mk (σ ^ 2) (sq_nonneg σ)))
    (by simpa using hB.hasLevyTriplet_map_const_add_const_mul b σ)]
  simp [← NNReal.coe_eq_zero]

/-- **Infinite variation.** For `σ ≠ 0`, the process `t ↦ b t + σ B t` has the triplet
`(b, σ², 0)`, whose Lévy measure integrates `min (1, |x|)`, and almost every path has unbounded
variation on every interval. So the condition `σ² = 0` of the criterion cannot be dropped. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (b : ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    let T := LevyTriplet.gaussian b (.mk (σ ^ 2) (sq_nonneg σ))
    HasLevyTriplet (P.map fun ω ↦ b + σ * B 1 ω) T ∧
      ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞ ∧
      ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t →
        ¬ BoundedVariationOn (fun u : ℝ≥0 ↦ b * u + σ * B u ω) (Icc s t) := by
  intro T
  have hT : HasLevyTriplet (P.map fun ω ↦ b + σ * B 1 ω) T :=
    hB.hasLevyTriplet_map_const_add_const_mul b σ
  refine ⟨hT, by simp [T], ?_⟩
  exact ((IsLevyProcess.of_isBrownianReal hB hm).affine b σ).ae_forall_not_boundedVariationOn
    (T := T) (by simpa using hT) fun h ↦ hσ (by simpa [T, ← NNReal.coe_eq_zero] using h.1)

/-! ### Stable processes -/

/-- **Stable processes.** Let `X` be a Lévy process such that `X 1` has a stable law of index `α`
and positive scale. Almost every path has bounded variation on bounded intervals if and only if
`α < 1`. -/
example (hX : IsLevyProcess X P) {α β m : ℝ} {s : ℝ≥0} (hs : s ≠ 0)
    (h1 : P.map (X 1) = stableMeasure α β s m) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, BoundedVariationOn (X · ω) (Icc 0 t)) ↔ α < 1 := by
  obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
  rw [hX.ae_boundedVariationOn_iff hT,
    HasLevyTriplet.gaussVar_eq_zero_and_lintegral_lt_top_iff_of_stableMeasure (h1 ▸ hT) hs]

/-- The standard Cauchy law has a triplet with `σ² = 0`, Lévy measure `ν(dx) = dx / (π x²)` and
`∫ min (1, |x|) dν = ∞`. -/
example : ∃ T : LevyTriplet, HasLevyTriplet (cauchyMeasure 0 1) T ∧ T.gaussVar = 0 ∧
    T.levyMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (1 / (Real.pi * x ^ 2))) ∧
    ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure = ∞ := by
  obtain ⟨T, hT⟩ := exists_hasLevyTriplet_cauchyMeasure 0 1
  exact ⟨T, hT, hT.gaussVar_of_cauchyMeasure, by simpa using hT.levyMeasure_of_cauchyMeasure,
    hT.lintegral_min_one_abs_eq_top_of_cauchyMeasure one_ne_zero⟩

/-- **The Cauchy process.** There is a Lévy process, the coordinate process under a law on the
Skorokhod space, whose value at time `1` is standard Cauchy. Although `σ² = 0`, almost every path
has unbounded variation on every interval. So the condition `∫ min (1, |x|) dν < ∞` of the criterion
cannot be dropped. -/
example : ∃ Q : Measure (Cadlag ℝ), IsLevyProcess Cadlag.coord Q ∧
    Q.map (Cadlag.coord 1) = cauchyMeasure 0 1 ∧
    ∀ᵐ x : Cadlag ℝ ∂Q, ∀ s t : ℝ≥0, s < t → ¬ BoundedVariationOn (fun u ↦ x u) (Icc s t) := by
  obtain ⟨T, hT⟩ := exists_hasLevyTriplet_cauchyMeasure 0 1
  obtain ⟨Q, ⟨hQ, hQ1⟩, -⟩ := hT.isInfinitelyDivisible.existsUnique_levyLaw
  refine ⟨Q, hQ, hQ1, ?_⟩
  simpa only [Cadlag.coord_apply] using hQ.ae_forall_not_boundedVariationOn (hQ1 ▸ hT) fun h ↦
    h.2.ne (hT.lintegral_min_one_abs_eq_top_of_cauchyMeasure one_ne_zero)

end TauCeti.Examples.FiniteVariation
