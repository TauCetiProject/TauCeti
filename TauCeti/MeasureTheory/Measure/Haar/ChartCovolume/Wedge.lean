/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.MeasureTheory.Measure.Haar.ChartCovolume.Basic

/-!
# Chart covolume and the norm of a transported wedge

Fix a coordinate space with a basis and a Haar measure. For a chart with
tangent frame `B`, multiply its covolume by the norm of the wedge of the
columns of `B`. A linear change of parameters leaves this product unchanged.
Under a map of orbits, the product changes by the factor by which the
induced exterior power stretches the initial wedge.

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

/-- The covolume and the norm of the wedge have inverse factors under a
change of parameters. Only the action of `A` on the original wedge remains. -/
theorem chartCovolume_mul_ofReal_norm_ιMulti_map
    (hφ : ∀ v, ψ (T v) = e (φ v)) (hB : A.comp B = D.comp T.toLinearMap) :
    m.chartCovolume (μ.map e) ψ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (D ∘ b))‖ =
      m.chartCovolume μ φ 0 *
        ENNReal.ofReal ‖L (exteriorPower.map k A (exteriorPower.ιMulti ℝ k (B ∘ b)))‖ := by
  let := Module.Finite.of_basis b
  rw [m.chartCovolume_map μ e T φ ψ hφ, b.map_ιMulti_eq_det_smul_of_comp_eq A B D _ hB, map_smul,
    norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc,
    mul_comm (m.chartCovolume μ φ 0)]

/-- The product does not depend on a linear reparametrization of the chart. -/
theorem chartCovolume_mul_ofReal_norm_ιMulti_eq {ψ' : V → X}
    (hφ : ∀ v, ψ' (T v) = φ v) (hB : B = D.comp T.toLinearMap) :
    m.chartCovolume μ ψ' 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (D ∘ b))‖ =
      m.chartCovolume μ φ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (B ∘ b))‖ := by
  have h := m.chartCovolume_mul_ofReal_norm_ιMulti_map μ b L
    (MeasurableEquiv.refl X) T φ ψ' LinearMap.id B D hφ ((LinearMap.id_comp B).trans hB)
  have hm : μ.map (MeasurableEquiv.refl X) = μ := by
    rw [show ⇑(MeasurableEquiv.refl X) = id from funext (MeasurableEquiv.refl_apply X),
      Measure.map_id]
  rwa [hm, exteriorPower.map_id, LinearMap.id_apply] at h

/-- For a unit initial wedge, the ratio of the two products is exactly
the norm of the transported wedge. -/
theorem chartCovolume_mul_ofReal_norm_ιMulti_div
    (hφ : ∀ v, ψ (T v) = e (φ v)) (hB : A.comp B = D.comp T.toLinearMap)
    (hu : ‖L (exteriorPower.ιMulti ℝ k (B ∘ b))‖ = 1)
    (hp : m.chartCovolume μ φ 0 ≠ 0) (hf : m.chartCovolume μ φ 0 ≠ ∞) :
    m.chartCovolume (μ.map e) ψ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (D ∘ b))‖ /
      (m.chartCovolume μ φ 0 * ENNReal.ofReal ‖L (exteriorPower.ιMulti ℝ k (B ∘ b))‖) =
        ENNReal.ofReal ‖L (exteriorPower.map k A (exteriorPower.ιMulti ℝ k (B ∘ b)))‖ := by
  rw [m.chartCovolume_mul_ofReal_norm_ιMulti_map μ b L e T φ ψ A B D hφ hB, hu,
    ENNReal.ofReal_one, mul_one, mul_comm, ENNReal.mul_div_cancel_right hp hf]

end MeasureTheory.Measure
