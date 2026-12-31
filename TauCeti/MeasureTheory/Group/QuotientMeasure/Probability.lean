/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic

/-!
# Unfolding along a group with an invariant probability measure

Let a group `H` with a right invariant probability measure `ν` act on `X`. The constant function
`1` is then an orbit cutoff, so the correspondence of
`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean` between measures on `H \ X` and
`H`-invariant measures on `X` is the push-forward along the quotient map: an invariant measure `μ`
on `X` is the unfolding of its image in `H \ X`, and a measure on `H \ X` is the image of its
unfolding. This applies to the actions of a compact group with its Haar probability measure. All
results have additive versions.

## Main results

* `MeasureTheory.isOrbitCutoff_one`: the constant function `1` is an orbit cutoff.
* `MeasureTheory.Measure.map_quotient_mk_orbitUnfold`: a measure on the orbit space is the image of
  its unfolding.
* `MeasureTheory.Measure.orbitUnfold_map_quotient_mk`: an invariant measure is the unfolding of its
  image in the orbit space.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSpace X]
  {ν : Measure H} [IsProbabilityMeasure ν]

/-- For a probability measure on the acting group, the constant function `1` is an orbit cutoff. -/
@[to_additive isAddOrbitCutoff_one /-- For a probability measure on the acting additive group, the
constant function `1` is an additive orbit cutoff. -/]
theorem isOrbitCutoff_one : IsOrbitCutoff ν (fun _ : X ↦ (1 : ℝ≥0∞)) where
  measurable := measurable_const
  lintegral_smul _ := by simp only [lintegral_const, measure_univ, mul_one]

namespace Measure

variable [MeasurableMul H] [ν.IsMulRightInvariant] [MeasurableSMul₂ H X]

/-- A measure on the orbit space is the image of its unfolding along a probability measure. -/
@[to_additive map_quotient_mk_addOrbitUnfold /-- A measure on the orbit space is the image of its
unfolding along a probability measure. -/]
theorem map_quotient_mk_orbitUnfold (ρ : Measure (orbitRel.Quotient H X)) :
    (ν.orbitUnfold ρ).map (Quotient.mk (orbitRel H X)) = ρ := by
  simpa only [withDensity_const, one_smul] using map_quotient_mk_withDensity_orbitUnfold
    (isOrbitCutoff_one (ν := ν)) ρ

/-- An invariant measure is the unfolding, along a probability measure, of its image in the orbit
space. -/
@[to_additive addOrbitUnfold_map_quotient_mk /-- An invariant measure is the unfolding, along a
probability measure, of its image in the orbit space. -/]
theorem orbitUnfold_map_quotient_mk (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ] :
    ν.orbitUnfold (μ.map (Quotient.mk (orbitRel H X))) = μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_inv (h : H) : ∫⁻ x, f (h • x) ∂μ = ∫⁻ x, f x ∂μ :=
    (measurePreserving_smul h μ).lintegral_comp hf
  rw [lintegral_orbitUnfold _ hf.aemeasurable,
    lintegral_map hf.lintegral_smul_out measurable_quotient_mk'']
  simp only [lintegral_smul_out]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp only [h_inv, lintegral_const, measure_univ, mul_one]

end Measure

end MeasureTheory
