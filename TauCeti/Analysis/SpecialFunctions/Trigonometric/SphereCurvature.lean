/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!

# Large-diameter chord limit

Proves that the chord step `n * sin (a / n)` converges to `a` as `n → ∞`, using `Real.mul_sinc`
and `Real.continuous_sinc`. Implements `TauCetiRoadmap#4632` (`TightBindingAlphaModel`), §2.1
(sphere-diameter curvature limits), which names `sphereChordStep` and
`tendsto_sphereChordStep` as its targets.

## Main results

* `TightBinding.sphereChordStep`: `n * sin (a / n)` (roadmap `TightBindingAlphaModel` §2.1).
* `TightBinding.tendsto_sphereChordStep`: `Tendsto (fun n : ℕ => sphereChordStep n a) atTop (𝓝 a)`.
-/

@[expose] public section

namespace TightBinding

open Real Filter

open scoped Topology

/-- Chord step: `n` times the sine of the `a / n` arc. -/
noncomputable def sphereChordStep (n : ℕ) (a : ℝ) : ℝ := (n : ℝ) * sin (a / (n : ℝ))

/-- The chord step recovers the arc `a` for large `n`. -/
lemma tendsto_sphereChordStep (a : ℝ) :
    Tendsto (fun n : ℕ => sphereChordStep n a) atTop (𝓝 a) := by
  have hdiv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsinc : Tendsto (fun n : ℕ ↦ a * sinc (a / n)) atTop (𝓝 a) := by
    simpa [sinc_zero, mul_one] using
      tendsto_const_nhds.mul ((continuous_sinc.continuousAt).tendsto.comp hdiv)
  refine hsinc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [sphereChordStep]
  rw [← mul_sinc (a / (n : ℝ))]
  field_simp [hn0]

end TightBinding
