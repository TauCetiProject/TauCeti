/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.MeasureTheory.Measure.Haar.ChartVolumeRatio.Basic

/-!
# Chart volume ratio and the image of a transported wedge

Fix a basis `b` of the coordinate space and a Haar measure. Let `L` be a linear
map from the exterior power `⋀[ℝ]^k R` to a normed space `E`. For a tangent frame
`B`, form the wedge `w` of the vectors `B (b i)`. Multiply the chart volume ratio by
`‖L w‖`. This product can depend on `L`, but for each fixed `L` it is invariant
under linear changes of parameters. The exterior power itself needs no norm.

For the homogeneous orbit of a subgroup, the point map is translation,
the map of tangent spaces in right trivializations is the adjoint map,
and the measure on the second orbit is the image probability measure.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 2.15 and 2.17.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {k : ℕ} {V R E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup R] [Module ℝ R] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [MeasurableSpace V] [BorelSpace V]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (m : Measure V) [m.IsAddHaarMeasure] (μ : Measure X)
  (b : Module.Basis (Fin k) ℝ V) (L : (⋀[ℝ]^k R) →ₗ[ℝ] E)
  (e : X ≃ᵐ Y) (T : V ≃ₗ[ℝ] V) (φ : V → X) (ψ : V → Y)
  (A : R →ₗ[ℝ] R) (B D : V →ₗ[ℝ] R)

/-- The new chart volume ratio times the norm of `L` applied to the new wedge
equals the original chart volume ratio times the norm of `L` applied to the wedge
transported by `A`. The determinant factors from `T` cancel. -/
theorem chartVolumeRatio_mul_ofReal_norm_ιMulti_map
    (hφ : ∀ v, ψ (T v) = e (φ v)) (hB : A.comp B = D.comp T.toLinearMap) :
    m.chartVolumeRatio (μ.map e) ψ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (D ∘ b))‖ =
      m.chartVolumeRatio μ φ 0 *
        ENNReal.ofReal ‖L (exteriorPower.map k A (exteriorPower.ιMulti ℝ k (B ∘ b)))‖ := by
  let := Module.Finite.of_basis b
  rw [m.chartVolumeRatio_map μ e T φ ψ hφ, b.map_ιMulti_eq_det_smul_of_comp_eq A B D _ hB, map_smul,
    norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  ac_rfl

/-- A linear change of parameters preserves the product of chart volume ratio
and the norm of `L` applied to the wedge of the tangent frame. -/
theorem chartVolumeRatio_mul_ofReal_norm_ιMulti_eq {ψ' : V → X}
    (hφ : ∀ v, ψ' (T v) = φ v) (hB : B = D.comp T.toLinearMap) :
    m.chartVolumeRatio μ ψ' 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (D ∘ b))‖ =
      m.chartVolumeRatio μ φ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (B ∘ b))‖ := by
  have h := m.chartVolumeRatio_mul_ofReal_norm_ιMulti_map μ b L
    (MeasurableEquiv.refl X) T φ ψ' LinearMap.id B D hφ ((LinearMap.id_comp B).trans hB)
  have hm : μ.map (MeasurableEquiv.refl X) = μ := by
    rw [show ⇑(MeasurableEquiv.refl X) = id from funext (MeasurableEquiv.refl_apply X),
      Measure.map_id]
  rwa [hm, exteriorPower.map_id, LinearMap.id_apply] at h

/-- If `L` sends the initial wedge to a unit vector and the initial chart
volume ratio is positive and finite, the ratio of the two products is the norm
of `L` applied to the wedge transported by `A`. -/
theorem chartVolumeRatio_mul_ofReal_norm_ιMulti_div
    (hφ : ∀ v, ψ (T v) = e (φ v)) (hB : A.comp B = D.comp T.toLinearMap)
    (hu : ‖L (exteriorPower.ιMulti ℝ k (B ∘ b))‖ = 1)
    (hp : m.chartVolumeRatio μ φ 0 ≠ 0) (hf : m.chartVolumeRatio μ φ 0 ≠ ∞) :
    m.chartVolumeRatio (μ.map e) ψ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (D ∘ b))‖ /
      (m.chartVolumeRatio μ φ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (B ∘ b))‖) =
        ENNReal.ofReal ‖L (exteriorPower.map k A (exteriorPower.ιMulti ℝ k (B ∘ b)))‖ := by
  rw [m.chartVolumeRatio_mul_ofReal_norm_ιMulti_map μ b L e T φ ψ A B D hφ hB, hu,
    ENNReal.ofReal_one, mul_one, mul_comm, ENNReal.mul_div_cancel_right hp hf]

end MeasureTheory.Measure
