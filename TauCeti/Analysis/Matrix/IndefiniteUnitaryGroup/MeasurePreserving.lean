/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unitary matrices preserve Haar measure on `ℂ^κ`

For an invertible Gram matrix `A`, every element of `Matrix.unitaryGroupOf A` has a determinant
of norm one (`Matrix.norm_det_eq_one_of_mem_unitaryGroupOf`), so multiplication by it preserves
every additive Haar measure on `κ → ℂ` (`Matrix.unitaryGroupOf.measurePreserving_mulVec`). This
covers both the compact unitary group `U(κ) = unitaryGroupOf 1` and the indefinite unitary groups
`U(p, q)`. For a σ-algebra on the group containing the open sets, the joint action
`(h, ω) ↦ h ω` is measurable (`Matrix.unitaryGroupOf.measurable_mulVec_uncurry`), as needed to
exchange integrals over the group and over `κ → ℂ`.
-/

public section

open MeasureTheory

namespace Matrix

namespace unitaryGroupOf

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Unitary matrices preserve Haar measure on `ℂ^κ`.** For an invertible Gram matrix `A`, every
element of `unitaryGroupOf A` has determinant of norm one, so multiplication by it preserves every
additive Haar measure on `κ → ℂ`. -/
theorem measurePreserving_mulVec {A : Matrix κ κ ℂ} (hA : IsUnit A) (h : unitaryGroupOf A)
    (μ : Measure (κ → ℂ)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun ω : κ → ℂ ↦ ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ ω) μ μ := by
  have h_norm : ‖((h : GL κ ℂ) : Matrix κ κ ℂ).det‖ = 1 :=
    norm_det_eq_one_of_mem_unitaryGroupOf hA h.property
  refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
  rw [TauCeti.map_mulVec_addHaar_eq_smul (GeneralLinearGroup.det_ne_zero (h : GL κ ℂ))]
  simp [h_norm]

/-- The action `(h, ω) ↦ h ω` of `unitaryGroupOf A` on `κ → ℂ` is jointly measurable. -/
theorem measurable_mulVec_uncurry {A : Matrix κ κ ℂ} [MeasurableSpace (unitaryGroupOf A)]
    [OpensMeasurableSpace (unitaryGroupOf A)] :
    Measurable fun p : unitaryGroupOf A × (κ → ℂ) ↦ ((p.1 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ p.2 :=
  ((continuous_val.comp continuous_fst).matrix_mulVec continuous_snd).measurable

end unitaryGroupOf

end Matrix
