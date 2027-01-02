/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Group.Convolution.LIntegral

/-!
# Mutual Riesz energies

For measures `μ` and `ν` on a real normed space `E`, the mutual Riesz energy of order `α` is
the double integral of `‖x - y‖ ^ (α - n)` against `μ` and `ν`, where
`n = Module.finrank ℝ E`. This is the bare Riesz kernel when `E` is finite-dimensional. For
infinite-dimensional `E`, `Module.finrank ℝ E = 0`, so the exponent is `α`.
Taking `μ = ν` recovers the existing Riesz `s`-energy `TauCeti.energy s μ` with `s = n - α`.

## Main declarations

* `TauCeti.rieszMutualEnergy`: the mutual energy of two measures.
* `TauCeti.rieszMutualEnergy_eq_lintegral_rieszPotential`: the mutual energy as the integral of a
  potential.
* `TauCeti.rieszMutualEnergy_comm`: mutual energy is symmetric for s-finite measures on a
  second-countable space with a Borel-compatible σ-algebra (`OpensMeasurableSpace`).
* `TauCeti.rieszMutualEnergy_self`: the self-interaction is the corresponding Riesz energy.
* `TauCeti.rieszMutualEnergy_conv_left`: the mutual energy of a convolution, as an integral of
  mutual energies of translates.
* `TauCeti.rieszEnergyDiff`: the energy of the difference `μ₁ - μ₂` of two measures, as a real
  number.
* `TauCeti.rieszEnergyDiff_add_right_cancel`: that energy is unchanged when a common measure is
  added to both arguments.
* `TauCeti.rieszEnergyDiff_restrict_left`: the energy of `μ.restrict A - μ` is the energy of `μ`
  outside `A`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The **mutual Riesz energy** of order `α` of measures `μ` and `ν` on `E` is the iterated
integral of `‖x - y‖ ^ (α - n)` against `ν` and then `μ`, where `n = Module.finrank ℝ E`.
This is the bare Riesz kernel when `E` is finite-dimensional; for infinite-dimensional `E`,
`Module.finrank ℝ E = 0`, so the exponent is `α`. The energy takes values in `ℝ≥0∞`, so no
finiteness hypothesis is needed. -/
noncomputable def rieszMutualEnergy (α : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) ∂ν ∂μ

/-- Unfold `rieszMutualEnergy` into its double integral. -/
theorem rieszMutualEnergy_def (α : ℝ) (μ ν : Measure E) :
    rieszMutualEnergy α μ ν =
      ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ (α - (finrank ℝ E : ℝ)) ∂ν ∂μ := (rfl)

/-- The mutual energy of `μ` and `ν` is the integral against `μ` of the Riesz potential of `ν`. -/
theorem rieszMutualEnergy_eq_lintegral_rieszPotential (α : ℝ) (μ ν : Measure E) :
    rieszMutualEnergy α μ ν = ∫⁻ x, rieszPotential ν α (fun _ : E ↦ (1 : ℝ)) x ∂μ := by
  simp [rieszMutualEnergy_def, rieszPotential_def]

/-- The zero measure has zero mutual energy with every measure. -/
@[simp]
theorem rieszMutualEnergy_zero_left (α : ℝ) (ν : Measure E) :
    rieszMutualEnergy α 0 ν = 0 := by
  simp [rieszMutualEnergy]

/-- Every measure has zero mutual energy with the zero measure. -/
@[simp]
theorem rieszMutualEnergy_zero_right (α : ℝ) (μ : Measure E) :
    rieszMutualEnergy α μ 0 = 0 := by
  simp [rieszMutualEnergy]

/-- Mutual energy is additive in its left measure. -/
@[simp]
theorem rieszMutualEnergy_add_left (α : ℝ) (μ₁ μ₂ ν : Measure E) :
    rieszMutualEnergy α (μ₁ + μ₂) ν =
      rieszMutualEnergy α μ₁ ν + rieszMutualEnergy α μ₂ ν := by
  simp [rieszMutualEnergy]

/-- Scaling the left measure by a constant scales the mutual energy by that constant. -/
@[simp]
theorem rieszMutualEnergy_smul_left (α : ℝ) (μ ν : Measure E) (c : ℝ≥0∞) :
    rieszMutualEnergy α (c • μ) ν = c * rieszMutualEnergy α μ ν := by
  simp [rieszMutualEnergy]

/-- Scaling the right measure by a finite constant scales the mutual energy by that constant. -/
@[simp]
theorem rieszMutualEnergy_smul_right (α : ℝ) (μ ν : Measure E) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    rieszMutualEnergy α μ (c • ν) = c * rieszMutualEnergy α μ ν := by
  simp only [rieszMutualEnergy, lintegral_smul_measure, smul_eq_mul,
    lintegral_const_mul' _ _ hc]

/-- Mutual energy is monotone in both measures. -/
@[gcongr]
theorem rieszMutualEnergy_mono (α : ℝ) {μ₁ μ₂ ν₁ ν₂ : Measure E}
    (hμ : μ₁ ≤ μ₂) (hν : ν₁ ≤ ν₂) :
    rieszMutualEnergy α μ₁ ν₁ ≤ rieszMutualEnergy α μ₂ ν₂ :=
  lintegral_mono' hμ fun _ ↦ lintegral_mono' hν le_rfl

/-- Mutual energy is symmetric for s-finite measures on a second-countable space with a
Borel-compatible σ-algebra (`OpensMeasurableSpace`). -/
theorem rieszMutualEnergy_comm [OpensMeasurableSpace E] [SecondCountableTopology E]
    (α : ℝ) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    rieszMutualEnergy α μ ν = rieszMutualEnergy α ν μ := by
  simpa only [rieszMutualEnergy_eq_lintegral_rieszPotential] using
    lintegral_rieszPotential_comm α μ ν

/-- Mutual energy is additive in its right measure, provided `E` has a Borel-compatible σ-algebra
(`OpensMeasurableSpace`). -/
@[simp]
theorem rieszMutualEnergy_add_right [OpensMeasurableSpace E] (α : ℝ) (μ ν₁ ν₂ : Measure E) :
    rieszMutualEnergy α μ (ν₁ + ν₂) =
      rieszMutualEnergy α μ ν₁ + rieszMutualEnergy α μ ν₂ := by
  simp only [rieszMutualEnergy_eq_lintegral_rieszPotential]
  rw [← lintegral_add_left (measurable_rieszPotential aemeasurable_const)]
  simp only [rieszPotential_def, lintegral_add_measure]

/-- The mutual energy of a convolution `μ ∗ m` with `ν` is the integral against `m` of the mutual
energies of the translates of `μ` with `ν`. -/
theorem rieszMutualEnergy_conv_left [OpensMeasurableSpace E] [MeasurableAdd₂ E] (α : ℝ)
    (μ m ν : Measure E) [SFinite μ] [SFinite m] :
    rieszMutualEnergy α (μ ∗ m) ν = ∫⁻ y, rieszMutualEnergy α (μ.map (· + y)) ν ∂m := by
  have hU : Measurable (rieszPotential ν α fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  simp only [rieszMutualEnergy_eq_lintegral_rieszPotential]
  rw [Measure.lintegral_conv_symm hU.aemeasurable]
  exact lintegral_congr fun y ↦ (lintegral_map hU (measurable_add_const y)).symm

/-- The mutual energy of a measure with itself is its Riesz `(n - α)`-energy. -/
theorem rieszMutualEnergy_self (α : ℝ) (μ : Measure E) :
    rieszMutualEnergy α μ μ = energy ((finrank ℝ E : ℝ) - α) μ := by
  rw [rieszMutualEnergy_def, energy_def]
  simp only [eDist_eq_eNorm_sub, neg_sub]

/-! ### The energy of a difference of two measures -/

/-- The **Riesz energy of the signed measure `μ₁ - μ₂`**, expanded by bilinearity:
`I_α(μ₁ - μ₂) = I_α(μ₁) - 2 I_α(μ₁, μ₂) + I_α(μ₂)`. It is a real number, and it is meant for
measures whose mutual energies are finite: an infinite mutual energy contributes `0`. -/
noncomputable def rieszEnergyDiff (α : ℝ) (μ₁ μ₂ : Measure E) : ℝ :=
  (rieszMutualEnergy α μ₁ μ₁).toReal - 2 * (rieszMutualEnergy α μ₁ μ₂).toReal +
    (rieszMutualEnergy α μ₂ μ₂).toReal

/-- Unfold `rieszEnergyDiff` into mutual energies. -/
theorem rieszEnergyDiff_def (α : ℝ) (μ₁ μ₂ : Measure E) :
    rieszEnergyDiff α μ₁ μ₂ =
      (rieszMutualEnergy α μ₁ μ₁).toReal - 2 * (rieszMutualEnergy α μ₁ μ₂).toReal +
        (rieszMutualEnergy α μ₂ μ₂).toReal := (rfl)

/-- The energy of `μ - μ` is zero. -/
@[simp]
theorem rieszEnergyDiff_self (α : ℝ) (μ : Measure E) : rieszEnergyDiff α μ μ = 0 := by
  rw [rieszEnergyDiff_def]
  ring

/-- The energy of `μ - 0` is the energy of `μ`. -/
@[simp]
theorem rieszEnergyDiff_zero_right (α : ℝ) (μ : Measure E) :
    rieszEnergyDiff α μ 0 = (energy ((finrank ℝ E : ℝ) - α) μ).toReal := by
  simp [rieszEnergyDiff_def, rieszMutualEnergy_self]

/-- The energy of `0 - μ` is the energy of `μ`. -/
@[simp]
theorem rieszEnergyDiff_zero_left (α : ℝ) (μ : Measure E) :
    rieszEnergyDiff α 0 μ = (energy ((finrank ℝ E : ℝ) - α) μ).toReal := by
  simp [rieszEnergyDiff_def, rieszMutualEnergy_self]

/-- The energies of `μ₁ - μ₂` and `μ₂ - μ₁` agree, for s-finite measures on a second-countable
space with a Borel-compatible σ-algebra (`OpensMeasurableSpace`). -/
theorem rieszEnergyDiff_comm [OpensMeasurableSpace E] [SecondCountableTopology E]
    (α : ℝ) (μ₁ μ₂ : Measure E) [SFinite μ₁] [SFinite μ₂] :
    rieszEnergyDiff α μ₁ μ₂ = rieszEnergyDiff α μ₂ μ₁ := by
  rw [rieszEnergyDiff_def, rieszEnergyDiff_def, rieszMutualEnergy_comm α μ₁ μ₂]
  ring

/-- Scaling both measures by `c` scales the energy of their difference by `c ^ 2`. For `c = ∞`
both sides are `0`. -/
@[simp]
theorem rieszEnergyDiff_smul (α : ℝ) (μ₁ μ₂ : Measure E) (c : ℝ≥0∞) :
    rieszEnergyDiff α (c • μ₁) (c • μ₂) = c.toReal ^ 2 * rieszEnergyDiff α μ₁ μ₂ := by
  by_cases hc : c = ∞
  · simp [rieszEnergyDiff_def, hc]
  · simp only [rieszEnergyDiff_def, rieszMutualEnergy_smul_left,
      rieszMutualEnergy_smul_right _ _ _ hc, ENNReal.toReal_mul]
    ring

/-- Adding a common measure `ν` to both arguments does not change the energy of their difference,
when all the mutual energies of `μ₁`, `μ₂` and `ν` are finite: `rieszEnergyDiff α μ₁ μ₂` depends
only on the signed measure `μ₁ - μ₂`. -/
theorem rieszEnergyDiff_add_right_cancel [OpensMeasurableSpace E] [SecondCountableTopology E]
    {α : ℝ} {μ₁ μ₂ ν : Measure E} [SFinite μ₁] [SFinite μ₂] [SFinite ν]
    (h₁ : rieszMutualEnergy α μ₁ μ₁ ≠ ∞) (h₂ : rieszMutualEnergy α μ₂ μ₂ ≠ ∞)
    (hν : rieszMutualEnergy α ν ν ≠ ∞) (h₁₂ : rieszMutualEnergy α μ₁ μ₂ ≠ ∞)
    (h₁ν : rieszMutualEnergy α μ₁ ν ≠ ∞) (h₂ν : rieszMutualEnergy α μ₂ ν ≠ ∞) :
    rieszEnergyDiff α (μ₁ + ν) (μ₂ + ν) = rieszEnergyDiff α μ₁ μ₂ := by
  simp only [rieszEnergyDiff_def, rieszMutualEnergy_add_left, rieszMutualEnergy_add_right,
    rieszMutualEnergy_comm α ν μ₁, rieszMutualEnergy_comm α ν μ₂]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  ring

/-- The energy of the difference between a restriction `μ.restrict A` and `μ` is the energy of `μ`
outside `A`, for an s-finite measure `μ` of finite energy. -/
theorem rieszEnergyDiff_restrict_left [OpensMeasurableSpace E] [SecondCountableTopology E]
    {α : ℝ} {μ : Measure E} [SFinite μ] (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) {A : Set E}
    (hA : NullMeasurableSet A μ) :
    rieszEnergyDiff α (μ.restrict A) μ =
      (energy ((finrank ℝ E : ℝ) - α) (μ.restrict Aᶜ)).toReal := by
  rw [← rieszMutualEnergy_self] at h
  have hfin {ν₁ ν₂ : Measure E} (h₁ : ν₁ ≤ μ) (h₂ : ν₂ ≤ μ) : rieszMutualEnergy α ν₁ ν₂ ≠ ∞ :=
    ne_top_of_le_ne_top h (rieszMutualEnergy_mono α h₁ h₂)
  have hA₁ : μ.restrict A ≤ μ := Measure.restrict_le_self
  have hA₂ : μ.restrict Aᶜ ≤ μ := Measure.restrict_le_self
  calc rieszEnergyDiff α (μ.restrict A) μ
      = rieszEnergyDiff α (0 + μ.restrict A) (μ.restrict Aᶜ + μ.restrict A) := by
        rw [zero_add, add_comm, Measure.restrict_add_restrict_compl₀ hA]
    _ = rieszEnergyDiff α 0 (μ.restrict Aᶜ) :=
        rieszEnergyDiff_add_right_cancel (by simp) (hfin hA₂ hA₂) (hfin hA₁ hA₁) (by simp)
          (by simp) (hfin hA₂ hA₁)
    _ = _ := rieszEnergyDiff_zero_left α _

end TauCeti
