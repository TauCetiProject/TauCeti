/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The invariant measure of the billiard phase cylinder

The billiard ball map of a convex table of perimeter `ℓ` acts on the phase cylinder
`A = AddCircle ℓ × (0, π)` in the coordinates `(s, δ)` and preserves the measure
`μ_A = ds ⊗ sin δ dδ` (Tabachnikov's invariant area form `sin δ dδ ∧ ds`). This file defines it
on `AddCircle ℓ × ℝ`:

* `TauCeti.sinAngleMeasure`: Lebesgue measure on `(0, π)` with density `sin δ`, of total mass `2`
  (`TauCeti.sinAngleMeasure_univ`);
* `TauCeti.phaseMeasure ℓ`: the product of the Haar measure `volume` of `AddCircle ℓ` with
  `TauCeti.sinAngleMeasure`.

API:

* `μ_A` has total mass `2ℓ` (`TauCeti.phaseMeasure_univ`), is finite and is concentrated on `A`
  (`TauCeti.phaseMeasure_compl_phaseCylinder`);
* its image under `(s, δ) ↦ (s, cos δ)` is `volume ⊗ Lebesgue` on `AddCircle ℓ × (−1, 1)`
  (`TauCeti.map_cos_phaseMeasure`), the measure that the billiard map in the coordinate
  `v = cos δ` preserves, because `d(cos δ) = −sin δ dδ`;
* it is invariant under the time reversal `(s, δ) ↦ (s, π − δ)`
  (`TauCeti.map_pi_sub_phaseMeasure`), since `sin (π − δ) = sin δ`, and under the rotations
  `(s, δ) ↦ (s + c, δ)` (`TauCeti.map_add_phaseMeasure`).

## References

* Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American
  Mathematical Society, 2005, Chapter 3.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Lebesgue measure on `(0, π)` with density `sin δ`. -/
def sinAngleMeasure : Measure ℝ :=
  (volume.restrict (Ioo 0 Real.pi)).withDensity fun δ => ENNReal.ofReal (Real.sin δ)

theorem sinAngleMeasure_def :
    sinAngleMeasure =
      (volume.restrict (Ioo 0 Real.pi)).withDensity fun δ => ENNReal.ofReal (Real.sin δ) :=
  (rfl)

theorem sinAngleMeasure_apply {S : Set ℝ} (hS : MeasurableSet S) :
    sinAngleMeasure S = ∫⁻ δ in S ∩ Ioo 0 Real.pi, ENNReal.ofReal (Real.sin δ) := by
  rw [sinAngleMeasure_def, withDensity_apply _ hS, Measure.restrict_restrict hS]

/-- The measure `sin δ dδ` on `(0, π)` has total mass `∫₀^π sin δ dδ = 2`. -/
@[simp]
theorem sinAngleMeasure_univ : sinAngleMeasure univ = 2 := by
  rw [sinAngleMeasure_apply MeasurableSet.univ, univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  · exact (Real.continuous_sin.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set
      Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun δ hδ =>
      (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).le)

instance instIsFiniteMeasureSinAngleMeasure : IsFiniteMeasure sinAngleMeasure :=
  ⟨by rw [sinAngleMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

/-- The measure `sin δ dδ` is concentrated on `(0, π)`. -/
theorem sinAngleMeasure_compl_Ioo : sinAngleMeasure (Ioo 0 Real.pi)ᶜ = 0 := by
  rw [sinAngleMeasure_apply measurableSet_Ioo.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- **Change of variables `v = cos δ`.** The image of `sin δ dδ` on `(0, π)` under the cosine is
Lebesgue measure on `(−1, 1)`. -/
theorem map_cos_sinAngleMeasure :
    sinAngleMeasure.map Real.cos = volume.restrict (Ioo (-1) 1) := by
  ext S hS
  rw [Measure.map_apply Real.continuous_cos.measurable hS, sinAngleMeasure_apply
    (Real.continuous_cos.measurable hS), Measure.restrict_apply hS]
  set A := Real.cos ⁻¹' S ∩ Ioo 0 Real.pi
  have hA : MeasurableSet A := (Real.continuous_cos.measurable hS).inter measurableSet_Ioo
  have himage : Real.cos '' A = S ∩ Ioo (-1) 1 := by
    ext v
    constructor
    · rintro ⟨δ, ⟨hδS, hδ⟩, rfl⟩
      exact ⟨hδS, Real.mapsTo_cos_Ioo hδ⟩
    · rintro ⟨hvS, hv⟩
      refine ⟨Real.arccos v, ⟨?_, Real.arccos_pos.2 hv.2, Real.arccos_lt_pi.2 hv.1⟩, ?_⟩
      · rw [mem_preimage, Real.cos_arccos hv.1.le hv.2.le]
        exact hvS
      · exact Real.cos_arccos hv.1.le hv.2.le
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hA
    (fun δ _ => (Real.hasDerivAt_cos δ).hasDerivWithinAt)
    (Real.injOn_cos.mono fun δ hδ => Ioo_subset_Icc_self hδ.2) fun _ => 1
  rw [himage, setLIntegral_one] at h
  rw [h]
  refine setLIntegral_congr_fun hA fun δ hδ => ?_
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hδ.2.1 hδ.2.2), mul_one]

/-- The measure `sin δ dδ` on `(0, π)` is invariant under `δ ↦ π − δ`. -/
theorem map_pi_sub_sinAngleMeasure :
    sinAngleMeasure.map (fun δ => Real.pi - δ) = sinAngleMeasure := by
  have hf : Measurable fun δ : ℝ => Real.pi - δ := by fun_prop
  ext S hS
  rw [Measure.map_apply hf hS, sinAngleMeasure_apply (hf hS), sinAngleMeasure_apply hS]
  set A := (fun δ : ℝ => Real.pi - δ) ⁻¹' S ∩ Ioo 0 Real.pi
  have hA : MeasurableSet A := (hf hS).inter measurableSet_Ioo
  have himage : (fun δ : ℝ => Real.pi - δ) '' A = S ∩ Ioo 0 Real.pi := by
    ext x
    constructor
    · rintro ⟨δ, ⟨hδS, hδ⟩, rfl⟩
      exact ⟨hδS, by linarith [hδ.2], by linarith [hδ.1]⟩
    · rintro ⟨hxS, hx⟩
      refine ⟨Real.pi - x, ⟨?_, by linarith [hx.2], by linarith [hx.1]⟩, sub_sub_cancel _ _⟩
      simpa using hxS
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun δ : ℝ => Real.pi - δ)
    (f' := fun _ => -1) hA (fun δ _ => ((hasDerivAt_id' δ).const_sub Real.pi).hasDerivWithinAt)
    (fun a _ b _ hab => sub_right_injective hab) fun δ => ENNReal.ofReal (Real.sin δ)
  rw [himage] at h
  rw [h]
  refine setLIntegral_congr_fun hA fun δ _ => ?_
  rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, Real.sin_pi_sub]

/-! ### The phase measure -/

variable (ℓ : ℝ) [Fact (0 < ℓ)]

/-- The **invariant measure of the phase cylinder** `μ_A = ds ⊗ sin δ dδ` on `AddCircle ℓ × ℝ`:
the product of the Haar measure of `AddCircle ℓ` with Lebesgue measure on `(0, π)` with density
`sin δ`. -/
def phaseMeasure : Measure (AddCircle ℓ × ℝ) :=
  (volume : Measure (AddCircle ℓ)).prod sinAngleMeasure

theorem phaseMeasure_def :
    phaseMeasure ℓ = (volume : Measure (AddCircle ℓ)).prod sinAngleMeasure :=
  (rfl)

/-- The phase measure has total mass `μ_A(A) = ℓ · ∫₀^π sin δ dδ = 2ℓ`. -/
@[simp]
theorem phaseMeasure_univ : phaseMeasure ℓ univ = ENNReal.ofReal (2 * ℓ) := by
  rw [phaseMeasure_def, ← univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ,
    sinAngleMeasure_univ, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]

instance instIsFiniteMeasurePhaseMeasure : IsFiniteMeasure (phaseMeasure ℓ) :=
  ⟨by rw [phaseMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The phase measure is concentrated on the phase cylinder `A = AddCircle ℓ × (0, π)`. -/
theorem phaseMeasure_compl_phaseCylinder : phaseMeasure ℓ (univ ×ˢ Ioo 0 Real.pi)ᶜ = 0 := by
  rw [compl_prod_eq_union, Set.compl_univ, empty_prod, empty_union, phaseMeasure_def,
    Measure.prod_prod, sinAngleMeasure_compl_Ioo, mul_zero]

/-- **The phase measure in the coordinate `v = cos δ`.** Its image under `(s, δ) ↦ (s, cos δ)` is
the product of the Haar measure of `AddCircle ℓ` with Lebesgue measure on `(−1, 1)`. -/
theorem map_cos_phaseMeasure :
    (phaseMeasure ℓ).map (Prod.map id Real.cos) =
      (volume : Measure (AddCircle ℓ)).prod (volume.restrict (Ioo (-1) 1)) := by
  rw [phaseMeasure_def, ← Measure.map_prod_map _ _ measurable_id Real.continuous_cos.measurable,
    Measure.map_id, map_cos_sinAngleMeasure]

/-- **The phase measure is invariant under the time reversal** `(s, δ) ↦ (s, π − δ)`. -/
theorem map_pi_sub_phaseMeasure :
    (phaseMeasure ℓ).map (Prod.map id fun δ => Real.pi - δ) = phaseMeasure ℓ := by
  have hf : Measurable fun δ : ℝ => Real.pi - δ := by fun_prop
  rw [phaseMeasure_def, ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id,
    map_pi_sub_sinAngleMeasure]

/-- **The phase measure is invariant under the rotations** `(s, δ) ↦ (s + c, δ)`. -/
theorem map_add_phaseMeasure (c : AddCircle ℓ) :
    (phaseMeasure ℓ).map (Prod.map (· + c) id) = phaseMeasure ℓ := by
  rw [phaseMeasure_def, ← Measure.map_prod_map _ _ (measurable_add_const c) measurable_id,
    Measure.map_id, (measurePreserving_add_right volume c).map_eq]

end TauCeti
