/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Cylinder
public import TauCeti.Probability.Malliavin.Wick.Power
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Wick powers in orthonormal coordinates

The synthesis map of an orthonormal family preserves norms, so the Hermite formula for
Wick powers commutes with pulling back along the coordinate vector of a linear random field.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti.IsLinearRandomField

variable {Ω H ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ} [Fintype ι]

/-- Along an orthonormal family, the Wick powers of the coordinates of `ℝⁿ` pull back to Wick
powers of `W`. -/
theorem wickPower_inner_wVec_ae_eq (hW : IsLinearRandomField W P) {k : ι → H}
    (hk : Orthonormal ℝ k) (n : ℕ) (u : EuclideanSpace ℝ ι) :
    (fun ω ↦ wickPower (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) n u (wVec W k ω)) =ᵐ[P]
      wickPower W n (∑ i, u i • k i) := by
  have hnorm : ‖∑ i, u i • k i‖ = ‖u‖ := by
    simpa only [Orthonormal.synthesisMapIsometry_apply] using hk.synthesisMapIsometry.norm_map u
  filter_upwards [hW.inner_wVec_ae_eq k u] with ω hω
  rw [wickPower_eq_mul_hermite, wickPower_eq_mul_hermite, hω, hnorm]

end TauCeti.IsLinearRandomField
