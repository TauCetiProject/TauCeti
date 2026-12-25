/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.FirstPassage
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Extrema

/-!
# Examples: first passage and running maximum with a Brownian limit

The limit `σ B` is realised on the Skorokhod space as the path `ω ↦ ofContinuous (σ • ω)` under
Wiener measure, the form in which Donsker's theorem gives it. If random càdlàg paths converge in law
to it, for instance rescaled random walks, then:

* the probability that they pass above a level `a > 0` by a time `t > 0` converges to
  `erfc (a / (|σ| √(2 t)))`;
* their running maxima at time `t` converge in law, to a limit with the law of `|σ B t|`.

For `σ = a = 0` the limit is the zero path, at which the first-passage time above `0` is not
continuous; see `TauCeti.Examples.Probability.Process.SkorokhodSpace.FirstPassage`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Cadlag
open scoped NNReal Topology

namespace TauCeti.Examples.BrownianFirstPassage

/-- The multiple `σ ω` of a continuous path, as a càdlàg path. -/
noncomputable def scaledPath (σ : ℝ) (ω : C(ℝ≥0, ℝ)) : Cadlag ℝ := ofContinuous (σ • ω)

@[simp] theorem scaledPath_apply (σ : ℝ) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    scaledPath σ ω t = σ * ω t := by simp [scaledPath]

theorem continuous_scaledPath (σ : ℝ) (ω : C(ℝ≥0, ℝ)) : Continuous (scaledPath σ ω) := by
  rw [scaledPath, coe_ofContinuous]
  exact map_continuous _

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → Cadlag ℝ} {σ : ℝ}

/-- Passage above a level `a > 0` by a time `t > 0`. -/
example (hX : TendstoInDistribution X atTop (scaledPath σ) μ wienerMeasure) (hσ : σ ≠ 0) {a : ℝ}
    (ha : 0 < a) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n ↦ (μ n).real {ω | (X n ω).firstPassage a ≤ t}) atTop
      (𝓝 (Real.erfc (a / (|σ| * √(2 * t))))) :=
  isBrownianReal_eval_wienerMeasure.tendsto_measureReal_firstPassage_le hσ ha.le
    (.of_forall fun _ _ ↦ scaledPath_apply _ _ _) hX ht.ne'

/-- The running maximum at time `t`, with the law of the limit. -/
example (hX : TendstoInDistribution X atTop (scaledPath σ) μ wienerMeasure) (t : ℝ≥0) :
    TendstoInDistribution (fun n ω ↦ (X n ω).runningSup t) atTop
        (fun ω ↦ (scaledPath σ ω).runningSup t) μ wienerMeasure ∧
      HasLaw (fun ω ↦ (scaledPath σ ω).runningSup t) ((gaussianReal 0 t).map fun x ↦ |σ * x|)
        wienerMeasure :=
  ⟨hX.cadlag_runningSup_apply (.of_forall fun ω ↦ (continuous_scaledPath σ ω).continuousAt),
    isBrownianReal_eval_wienerMeasure.hasLaw_runningSup_apply
      (.of_forall fun _ _ ↦ scaledPath_apply _ _ _) t⟩

end TauCeti.Examples.BrownianFirstPassage
