/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Gaussian
public import TauCeti.Probability.LevyProcesses.Triplet

/-!
# Lévy processes with Gaussian marginals

If the law at time `1` of a Lévy process in law is the Gaussian law `N(b, v)`, then its law at
time `t` is `N(t b, t v)`: the triplet `(b, v, 0)` scales to `(t b, t v, 0)`.

The deterministic drift `t ↦ b t` (`TauCeti.IsLevyProcess.drift`) has the triplet `(b, 0, 0)`,
and the zero process the triplet `(0, 0, 0)`: the law at time `1` is the Dirac mass at `b`, the
Gaussian law `N(b, 0)`. These are checked by examples at the end of the file.

## Main results

* `TauCeti.IsLevyProcessInLaw.map_eval_eq_gaussianReal`: if `X 1` has law `N(b, v)`, then `X t`
  has law `N(t b, t v)`.
* `TauCeti.IsLevyProcessInLaw.isPreBrownianReal`: if `X 1` has law `N(0, 1)`, then `X` is a
  pre-Brownian motion.
* `TauCeti.IsLevyProcessInLaw.isPreBrownianReal_sub_div`: if `X 1` has law `N(b, v)` with `v ≠ 0`,
  then `(X t - b t) / √v` is a pre-Brownian motion.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

namespace TauCeti.IsLevyProcessInLaw

/-- If `X 1` has the Gaussian law `N(b, v)`, then `X t` has the Gaussian law `N(t b, t v)`. -/
theorem map_eval_eq_gaussianReal (hX : IsLevyProcessInLaw X P) {b : ℝ} {v : ℝ≥0}
    (h1 : P.map (X 1) = gaussianReal b v) (t : ℝ≥0) :
    P.map (X t) = gaussianReal (t * b) (t * v) := by
  rw [← hasLevyTriplet_gaussian_iff, ← LevyTriplet.smul_gaussian]
  exact hX.hasLevyTriplet_map (h1 ▸ hasLevyTriplet_gaussianReal b v) t

/-- A Lévy process in law whose value at time `1` has the standard Gaussian law is a pre-Brownian
motion. -/
theorem isPreBrownianReal (hX : IsLevyProcessInLaw X P) (h1 : P.map (X 1) = gaussianReal 0 1) :
    IsPreBrownianReal X P :=
  hX.hasIndepIncrements.isPreBrownianReal_of_hasLaw fun t ↦
    ⟨hX.aemeasurable t, by simpa using hX.map_eval_eq_gaussianReal h1 t⟩

/-- **Normalization.** If `X 1` has the Gaussian law `N(b, v)` with `v ≠ 0`, then
`(X t - b t) / √v` is a pre-Brownian motion. -/
theorem isPreBrownianReal_sub_div (hX : IsLevyProcessInLaw X P) {b : ℝ} {v : ℝ≥0}
    (h1 : P.map (X 1) = gaussianReal b v) (hv : v ≠ 0) :
    IsPreBrownianReal (fun t ω ↦ (X t ω - b * t) / √v) P := by
  have hX1 : HasLaw (X 1) (gaussianReal b v) P := ⟨hX.aemeasurable 1, h1⟩
  have hlin (t : ℝ≥0) (ω : Ω) : -(b / √v) * t + (√v)⁻¹ * X t ω = (X t ω - b * t) / √v := by ring
  have hY := hX.affine (-(b / √v)) (√v)⁻¹
  simp_rw [hlin] at hY
  refine hY.isPreBrownianReal ?_
  have h := (gaussianReal_div_const (gaussianReal_sub_const hX1 b) √v).map_eq
  simpa [hv] using h

end TauCeti.IsLevyProcessInLaw

namespace TauCeti

-- The deterministic drift `t ↦ b t` has the triplet `(b, 0, 0)`.
example [IsProbabilityMeasure P] (b : ℝ) :
    HasLevyTriplet (P.map ((fun t (_ : Ω) ↦ b * t) 1)) (LevyTriplet.gaussian b 0) := by
  simp

-- The zero process has the triplet `(0, 0, 0)`.
example [IsProbabilityMeasure P] :
    HasLevyTriplet (P.map ((0 : ℝ≥0 → Ω → ℝ) 1)) (LevyTriplet.gaussian 0 0) := by
  simp [Pi.zero_def]

end TauCeti
