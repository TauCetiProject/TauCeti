/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!

# Sphere-diameter curvature limits

Large-diameter spherical geometry limits: normal curvature `2 / n → 0`, Gaussian
curvature `4 / n² → 0`, and the chord step `n * sin (a / n) → a` via `Real.mul_sinc`
and `Real.analyticAt_sinc`.

## Main results

* `TauCeti.TightBinding.sphereNormalCurvature`, `sphereGaussianCurvature`, `sphereChordStep`.
* `TauCeti.TightBinding.tendsto_sphereNormalCurvature`
* `TauCeti.TightBinding.tendsto_sphereGaussianCurvature`
* `TauCeti.TightBinding.tendsto_sphereChordStep`
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real Filter

open scoped Topology

/-! ## Large-diameter sphere curvature limits -/

/-- Principal / normal curvature of a 2-sphere of diameter `n`. -/
noncomputable def sphereNormalCurvature (n : ℕ) : ℝ := 2 / (n : ℝ)

/-- Gaussian curvature of a 2-sphere of diameter `n`. -/
noncomputable def sphereGaussianCurvature (n : ℕ) : ℝ := 4 / (n : ℝ) ^ 2

/-- Chord step: `n` times the sine of the `a / n` arc. -/
noncomputable def sphereChordStep (n : ℕ) (a : ℝ) : ℝ := (n : ℝ) * sin (a / (n : ℝ))

/-- The normal curvature vanishes for large diameter. -/
lemma tendsto_sphereNormalCurvature :
    Tendsto sphereNormalCurvature atTop (𝓝 0) := by
  unfold sphereNormalCurvature
  exact tendsto_const_div_atTop_nhds_zero_nat 2

/-- The Gaussian curvature vanishes for large diameter. -/
lemma tendsto_sphereGaussianCurvature :
    Tendsto sphereGaussianCurvature atTop (𝓝 0) := by
  have hSq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have h1 : (1 : ℝ) ≤ (n : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      calc (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
            le_mul_of_one_le_right (Nat.cast_nonneg n) h1
        _ = (n : ℝ) ^ 2 := (pow_two _).symm
  unfold sphereGaussianCurvature
  exact tendsto_const_nhds.div_atTop hSq

/-- The chord step recovers the arc `a` for large `n`. -/
lemma tendsto_sphereChordStep (a : ℝ) :
    Tendsto (fun n : ℕ => sphereChordStep n a) atTop (𝓝 a) := by
  have hdiv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsinc : Tendsto (fun n : ℕ ↦ a * sinc (a / n)) atTop (𝓝 a) := by
    simpa [sinc_zero, mul_one] using
      tendsto_const_nhds.mul ((analyticAt_sinc 0).continuousAt.tendsto.comp hdiv)
  refine hsinc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [sphereChordStep]
  rw [← mul_sinc (a / (n : ℝ))]
  field_simp [hn0]

end TauCeti.TightBinding
