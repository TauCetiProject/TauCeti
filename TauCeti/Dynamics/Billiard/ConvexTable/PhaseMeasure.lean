/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# The invariant measure of the billiard phase cylinder

The billiard ball map of a convex table of perimeter `ℓ` acts on the phase cylinder
`A = AddCircle ℓ × (0, π)` in the coordinates `(s, δ)` and preserves the measure
`μ_A = ds ⊗ sin δ dδ` (Tabachnikov's invariant area form `sin δ dδ ∧ ds`). This file defines it
on `AddCircle ℓ × ℝ`:

* `TauCeti.sinAngleMeasure`: Lebesgue measure on `(0, π)` with density `sin δ`, giving `(a, b)`
  the mass `cos a - cos b` (`TauCeti.sinAngleMeasure_Ioo`) and of total mass `2`
  (`TauCeti.sinAngleMeasure_univ`); on `ℝ × ℝ`, `ds ⊗ sin δ dδ` is Lebesgue measure on the strip
  `ℝ × (0, π)` with density `sin δ` (`TauCeti.volume_prod_sinAngleMeasure`,
  `TauCeti.volume_prod_sinAngleMeasure_apply`); the change of height `y = −cos δ` carries
  `sin δ dδ` to Lebesgue measure on `(−1, 1)` (`TauCeti.map_neg_cos_sinAngleMeasure`) and
  `ds ⊗ sin δ dδ` to Lebesgue measure on `ℝ × (−1, 1)`
  (`TauCeti.measurePreserving_prodMap_neg_cos`), with inverse `δ = arccos(−y)`
  (`TauCeti.map_arccos_neg_volume`, `TauCeti.measurePreserving_prodMap_arccos_neg`);
* `TauCeti.phaseMeasure ℓ`: the product of the Haar measure `volume` of `AddCircle ℓ` with
  `TauCeti.sinAngleMeasure`.

API:

* integrals against `sin δ dδ` and `μ_A` as integrals against Lebesgue measure on `(0, π)`
  (`TauCeti.lintegral_sinAngleMeasure`, `TauCeti.lintegral_phaseMeasure`);
* `μ_A(s × t) = |s| · ∫_{t ∩ (0, π)} sin δ dδ` (`TauCeti.phaseMeasure_prod`), so the band
  `AddCircle ℓ × (a, b)` has mass `ℓ (cos a - cos b)` (`TauCeti.phaseMeasure_univ_prod_Ioo`);
* `μ_A` has total mass `2ℓ` (`TauCeti.phaseMeasure_univ`), is finite and is concentrated on `A`
  (`TauCeti.phaseMeasure_compl_univ_prod_Ioo`);
* `μ_A` has full support on `A`: it charges every open set meeting `A`
  (`TauCeti.phaseMeasure_pos_of_isOpen`), so its support is the closed cylinder
  `AddCircle ℓ × [0, π]` (`TauCeti.support_phaseMeasure`);
* its image under `(s, δ) ↦ (s, cos δ)` is `volume ⊗ Lebesgue` on `AddCircle ℓ × (−1, 1)`
  (`TauCeti.map_cos_phaseMeasure`), the measure that the billiard map in the coordinate
  `v = cos δ` preserves, because `d(cos δ) = −sin δ dδ`;
* it is invariant under the time reversal `(s, δ) ↦ (s, π − δ)`
  (`TauCeti.map_pi_sub_phaseMeasure`), since `sin (π − δ) = sin δ`, and under the rotations
  `(s, δ) ↦ (s + c, δ)` (`TauCeti.map_add_right_phaseMeasure`). Each of these three maps also
  comes as a `MeasurePreserving` statement (`TauCeti.measurePreserving_cos_phaseMeasure` and its
  siblings);
* `TauCeti.phaseMeasureOn ℓ`: the phase measure read on `A` itself, with the value
  `TauCeti.phaseMeasureOn_prod` on rectangles; the inclusion of `A` carries it to `μ_A`
  (`TauCeti.measurePreserving_prodMap_val_phaseMeasureOn`); it is finite and charges every
  nonempty open subset of `A` (`TauCeti.instIsOpenPosMeasurePhaseMeasureOn`).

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

/-- The measure `ds ⊗ sin δ dδ` on `ℝ × ℝ` is Lebesgue measure on the open strip `ℝ × (0, π)`
with density `sin δ`. -/
theorem volume_prod_sinAngleMeasure :
    (volume : Measure ℝ).prod sinAngleMeasure =
      (volume.restrict (univ ×ˢ Ioo 0 Real.pi)).withDensity
        fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.2) := by
  rw [sinAngleMeasure_def, prod_withDensity_right (by fun_prop),
    ← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict,
    Measure.restrict_univ, ← Measure.volume_eq_prod]

/-- The measure `ds ⊗ sin δ dδ` of a measurable set `B ⊆ ℝ × ℝ` is the integral of `sin δ` over
its part in the open strip. -/
theorem volume_prod_sinAngleMeasure_apply {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (volume : Measure ℝ).prod sinAngleMeasure B =
      ∫⁻ p in B ∩ univ ×ˢ Ioo 0 Real.pi, ENNReal.ofReal (Real.sin p.2) := by
  rw [volume_prod_sinAngleMeasure, withDensity_apply _ hB, Measure.restrict_restrict hB]

/-- Integrating against `sin δ dδ` is integrating `sin δ · f δ` over `(0, π)`. -/
theorem lintegral_sinAngleMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ δ, f δ ∂sinAngleMeasure = ∫⁻ δ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin δ) * f δ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) f

/-- The measure `sin δ dδ` is concentrated on `(0, π)`. -/
@[simp]
theorem sinAngleMeasure_compl_Ioo : sinAngleMeasure (Ioo 0 Real.pi)ᶜ = 0 := by
  rw [sinAngleMeasure_apply measurableSet_Ioo.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- The measure `sin δ dδ` gives a subinterval `(a, b)` of `[0, π]` the mass
`∫ₐᵇ sin δ dδ = cos a - cos b`. -/
theorem sinAngleMeasure_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    sinAngleMeasure (Ioo a b) = ENNReal.ofReal (Real.cos a - Real.cos b) := by
  rw [sinAngleMeasure_apply measurableSet_Ioo, Ioo_inter_Ioo, max_eq_left ha, min_eq_left hb,
    ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_sin]
  · exact Real.continuous_sin.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun δ hδ =>
      Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans hδ.1.le) (hδ.2.le.trans hb))

/-- The measure `sin δ dδ` on `(0, π)` has total mass `∫₀^π sin δ dδ = 2`. -/
@[simp]
theorem sinAngleMeasure_univ : sinAngleMeasure univ = 2 := by
  rw [← measure_congr (ae_eq_univ.2 sinAngleMeasure_compl_Ioo),
    sinAngleMeasure_Ioo le_rfl Real.pi_pos.le le_rfl]
  norm_num

instance instIsFiniteMeasureSinAngleMeasure : IsFiniteMeasure sinAngleMeasure :=
  ⟨by rw [sinAngleMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

/-- **Change of variables `v = cos δ`.** The image of `sin δ dδ` on `(0, π)` under the cosine is
Lebesgue measure on `(−1, 1)`. -/
@[simp]
theorem map_cos_sinAngleMeasure :
    sinAngleMeasure.map Real.cos = volume.restrict (Ioo (-1) 1) := by
  have himage : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 :=
    Real.cosPartialHomeomorph.image_source_eq_target
  rw [← himage, sinAngleMeasure_def, ← map_withDensity_abs_det_fderiv_eq_addHaar volume
    measurableSet_Ioo.nullMeasurableSet
    (fun δ _ => (Real.hasDerivAt_cos δ).hasFDerivAt.hasFDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine congrArg _ (withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
    (.of_forall fun δ hδ => ?_)))
  simp [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2)]

/-- The cosine carries `sin δ dδ` on `(0, π)` to Lebesgue measure on `(−1, 1)`. -/
theorem measurePreserving_cos_sinAngleMeasure :
    MeasurePreserving Real.cos sinAngleMeasure (volume.restrict (Ioo (-1) 1)) :=
  ⟨Real.continuous_cos.measurable, map_cos_sinAngleMeasure⟩

/-- **Change of variables `y = −cos δ`.** The image of `sin δ dδ` on `(0, π)` under `−cos` is
Lebesgue measure on `(−1, 1)`. -/
@[simp]
theorem map_neg_cos_sinAngleMeasure :
    sinAngleMeasure.map (fun δ => -Real.cos δ) = volume.restrict (Ioo (-1) 1) := by
  have h : (fun δ => -Real.cos δ) = Neg.neg ∘ Real.cos := rfl
  rw [h, ← Measure.map_map measurable_neg Real.continuous_cos.measurable,
    map_cos_sinAngleMeasure]
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  have hI : Neg.neg ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1) 1 := by simp
  rw [Measure.restrict_map measurable_neg measurableSet_Ioo, hI]

/-- The map `−cos` carries `sin δ dδ` on `(0, π)` to Lebesgue measure on `(−1, 1)`. -/
theorem measurePreserving_neg_cos_sinAngleMeasure :
    MeasurePreserving (fun δ => -Real.cos δ) sinAngleMeasure (volume.restrict (Ioo (-1) 1)) :=
  ⟨Real.continuous_cos.neg.measurable, map_neg_cos_sinAngleMeasure⟩

/-- **The inverse change of variables `δ = arccos(−y)`.** The image of Lebesgue measure on
`(−1, 1)` under `y ↦ arccos(−y)` is `sin δ dδ` on `(0, π)`. -/
@[simp]
theorem map_arccos_neg_volume :
    (volume.restrict (Ioo (-1) 1)).map (fun y => Real.arccos (-y)) = sinAngleMeasure := by
  have hg : Measurable fun y : ℝ => Real.arccos (-y) :=
    Real.continuous_arccos.measurable.comp measurable_neg
  have hf : Measurable fun δ : ℝ => -Real.cos δ := Real.continuous_cos.neg.measurable
  rw [← map_neg_cos_sinAngleMeasure, Measure.map_map hg hf]
  refine (Measure.map_congr ?_).trans Measure.map_id
  rw [sinAngleMeasure_def]
  refine (ae_withDensity_iff (by fun_prop)).2 ((ae_restrict_iff' measurableSet_Ioo).2
    (.of_forall fun δ hδ _ => ?_))
  simpa using Real.arccos_cos hδ.1.le hδ.2.le

/-- The map `y ↦ arccos(−y)` carries Lebesgue measure on `(−1, 1)` to `sin δ dδ` on `(0, π)`. -/
theorem measurePreserving_arccos_neg_volume :
    MeasurePreserving (fun y => Real.arccos (-y)) (volume.restrict (Ioo (-1) 1))
      sinAngleMeasure :=
  ⟨(Real.continuous_arccos.comp continuous_neg).measurable, map_arccos_neg_volume⟩

/-- The change of coordinates `(s, δ) ↦ (s, −cos δ)` carries `ds ⊗ sin δ dδ` to Lebesgue measure
on the open strip `ℝ × (−1, 1)`. -/
theorem measurePreserving_prodMap_neg_cos :
    MeasurePreserving (Prod.map id fun δ : ℝ => -Real.cos δ)
      ((volume : Measure ℝ).prod sinAngleMeasure)
      ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (-1) 1)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (MeasurePreserving.id volume).prod measurePreserving_neg_cos_sinAngleMeasure

/-- The change of coordinates `(s, y) ↦ (s, arccos(−y))` carries Lebesgue measure on the open strip
`ℝ × (−1, 1)` to `ds ⊗ sin δ dδ`. -/
theorem measurePreserving_prodMap_arccos_neg :
    MeasurePreserving (Prod.map id fun y : ℝ => Real.arccos (-y))
      ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (-1) 1))
      ((volume : Measure ℝ).prod sinAngleMeasure) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (MeasurePreserving.id volume).prod measurePreserving_arccos_neg_volume

/-- The measure `sin δ dδ` on `(0, π)` is invariant under `δ ↦ π − δ`. -/
@[simp]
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

/-- The reflection `δ ↦ π − δ` preserves `sin δ dδ` on `(0, π)`. -/
theorem measurePreserving_pi_sub_sinAngleMeasure :
    MeasurePreserving (fun δ => Real.pi - δ) sinAngleMeasure sinAngleMeasure :=
  ⟨by fun_prop, map_pi_sub_sinAngleMeasure⟩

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

/-- Integrating against the phase measure is integrating `sin δ · f (s, δ)` over `(0, π)` and then
over `AddCircle ℓ`. -/
theorem lintegral_phaseMeasure {f : AddCircle ℓ × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (phaseMeasure ℓ)) :
    ∫⁻ p, f p ∂phaseMeasure ℓ =
      ∫⁻ s, ∫⁻ δ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin δ) * f (s, δ) := by
  simp_rw [phaseMeasure_def, lintegral_prod f hf, lintegral_sinAngleMeasure]

/-- The phase measure of a rectangle `s × t` is `|s| · ∫_{t ∩ (0, π)} sin δ dδ`. -/
@[simp]
theorem phaseMeasure_prod (s : Set (AddCircle ℓ)) (t : Set ℝ) :
    phaseMeasure ℓ (s ×ˢ t) = volume s * sinAngleMeasure t :=
  Measure.prod_prod s t

/-- The phase measure gives the band `AddCircle ℓ × (a, b)`, for `0 ≤ a ≤ b ≤ π`, the mass
`ℓ · ∫ₐᵇ sin δ dδ = ℓ (cos a - cos b)`. -/
theorem phaseMeasure_univ_prod_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    phaseMeasure ℓ (univ ×ˢ Ioo a b) = ENNReal.ofReal (ℓ * (Real.cos a - Real.cos b)) := by
  rw [phaseMeasure_prod, AddCircle.measure_univ, sinAngleMeasure_Ioo ha hab hb,
    ENNReal.ofReal_mul (Fact.out : 0 < ℓ).le]

/-- The phase measure has total mass `μ_A(A) = ℓ · ∫₀^π sin δ dδ = 2ℓ`. -/
@[simp]
theorem phaseMeasure_univ : phaseMeasure ℓ univ = ENNReal.ofReal (2 * ℓ) := by
  rw [← univ_prod_univ, phaseMeasure_prod]
  simp [ENNReal.ofReal_mul', mul_comm]

instance instIsFiniteMeasurePhaseMeasure : IsFiniteMeasure (phaseMeasure ℓ) :=
  ⟨by rw [phaseMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The phase measure is concentrated on the phase cylinder `A = AddCircle ℓ × (0, π)`. -/
@[simp]
theorem phaseMeasure_compl_univ_prod_Ioo : phaseMeasure ℓ (univ ×ˢ Ioo 0 Real.pi)ᶜ = 0 := by
  simp [compl_prod_eq_union]

/-- **The phase measure has full support on the phase cylinder.** It gives positive mass to every
open set meeting `A = AddCircle ℓ × (0, π)`. -/
theorem phaseMeasure_pos_of_isOpen {U : Set (AddCircle ℓ × ℝ)} (hU : IsOpen U)
    (hA : (U ∩ univ ×ˢ Ioo 0 Real.pi).Nonempty) : 0 < phaseMeasure ℓ U := by
  obtain ⟨⟨a, δ₀⟩, hpU, -, hδ₀⟩ := hA
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (hU.mem_nhds hpU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  -- A small interval `(δ₀, δ₀ + ε)` of angles inside `W ∩ (0, π)` has positive `sin δ dδ` mass.
  set b := min (δ₀ + ε / 2) Real.pi
  have hb : δ₀ < b := lt_min (by linarith) hδ₀.2
  have hsub : Ioo δ₀ b ⊆ W := fun x hx => hball (by
    have h₁ : x < δ₀ + ε / 2 := hx.2.trans_le (min_le_left _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith⟩)
  have hW' : 0 < sinAngleMeasure (Ioo δ₀ b) := by
    rw [sinAngleMeasure_Ioo hδ₀.1.le hb.le (min_le_right _ _), ENNReal.ofReal_pos, sub_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ₀.1.le (min_le_right _ _) hb
  have hV' : 0 < (volume : Measure (AddCircle ℓ)) (interior V) :=
    isOpen_interior.measure_pos _ ⟨a, mem_interior_iff_mem_nhds.2 hV⟩
  calc 0 < phaseMeasure ℓ (interior V ×ˢ Ioo δ₀ b) := by
        rw [phaseMeasure_prod]
        exact ENNReal.mul_pos hV'.ne' hW'.ne'
    _ ≤ phaseMeasure ℓ U :=
        measure_mono ((prod_mono interior_subset hsub).trans hVW)

/-- **The support of the phase measure** is the closed cylinder `AddCircle ℓ × [0, π]`, the
closure of the phase cylinder `A`. -/
@[simp]
theorem support_phaseMeasure : (phaseMeasure ℓ).support = univ ×ˢ Icc 0 Real.pi := by
  have hcl : closure (univ ×ˢ Ioo 0 Real.pi : Set (AddCircle ℓ × ℝ)) = univ ×ˢ Icc 0 Real.pi := by
    rw [closure_prod_eq, closure_univ, closure_Ioo Real.pi_pos.ne]
  refine (Measure.support_subset_of_isClosed (isClosed_univ.prod isClosed_Icc) ?_).antisymm ?_
  · refine measure_mono_null (compl_subset_compl.2 (prod_mono subset_rfl Ioo_subset_Icc_self))
      (phaseMeasure_compl_univ_prod_Ioo ℓ)
  · rw [← hcl]
    refine Measure.isClosed_support.closure_subset_iff.2 fun p hp => ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
    exact (phaseMeasure_pos_of_isOpen ℓ hV ⟨p, hpV, hp⟩).trans_le (measure_mono hVU)

/-- **The phase measure in the coordinate `v = cos δ`.** Its image under `(s, δ) ↦ (s, cos δ)` is
the product of the Haar measure of `AddCircle ℓ` with Lebesgue measure on `(−1, 1)`. -/
@[simp]
theorem map_cos_phaseMeasure :
    (phaseMeasure ℓ).map (Prod.map id Real.cos) =
      (volume : Measure (AddCircle ℓ)).prod (volume.restrict (Ioo (-1) 1)) := by
  rw [phaseMeasure_def, ← Measure.map_prod_map _ _ measurable_id Real.continuous_cos.measurable,
    Measure.map_id, map_cos_sinAngleMeasure]

/-- The map `(s, δ) ↦ (s, cos δ)` carries the phase measure to the product of the Haar measure of
`AddCircle ℓ` with Lebesgue measure on `(−1, 1)`. -/
theorem measurePreserving_cos_phaseMeasure :
    MeasurePreserving (Prod.map id Real.cos) (phaseMeasure ℓ)
      ((volume : Measure (AddCircle ℓ)).prod (volume.restrict (Ioo (-1) 1))) :=
  ⟨measurable_id.prodMap Real.continuous_cos.measurable, map_cos_phaseMeasure ℓ⟩

/-- **The phase measure is invariant under the time reversal** `(s, δ) ↦ (s, π − δ)`. -/
@[simp]
theorem map_pi_sub_phaseMeasure :
    (phaseMeasure ℓ).map (Prod.map id fun δ => Real.pi - δ) = phaseMeasure ℓ := by
  have hf : Measurable fun δ : ℝ => Real.pi - δ := by fun_prop
  rw [phaseMeasure_def, ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id,
    map_pi_sub_sinAngleMeasure]

/-- The time reversal `(s, δ) ↦ (s, π − δ)` preserves the phase measure. -/
theorem measurePreserving_pi_sub_phaseMeasure :
    MeasurePreserving (Prod.map id fun δ => Real.pi - δ) (phaseMeasure ℓ) (phaseMeasure ℓ) :=
  ⟨measurable_id.prodMap (by fun_prop), map_pi_sub_phaseMeasure ℓ⟩

/-- **The phase measure is invariant under the rotations** `(s, δ) ↦ (s + c, δ)`. -/
@[simp]
theorem map_add_right_phaseMeasure (c : AddCircle ℓ) :
    (phaseMeasure ℓ).map (Prod.map (· + c) id) = phaseMeasure ℓ := by
  rw [phaseMeasure_def, ← Measure.map_prod_map _ _ (measurable_add_const c) measurable_id,
    Measure.map_id, (measurePreserving_add_right volume c).map_eq]

/-- The rotation `(s, δ) ↦ (s + c, δ)` preserves the phase measure. -/
theorem measurePreserving_add_right_phaseMeasure (c : AddCircle ℓ) :
    MeasurePreserving (Prod.map (· + c) id) (phaseMeasure ℓ) (phaseMeasure ℓ) :=
  ⟨(measurable_add_const c).prodMap measurable_id, map_add_right_phaseMeasure ℓ c⟩

/-! ### The phase measure on the phase cylinder -/

/-- The phase measure `μ_A = ds ⊗ sin δ dδ` read on the phase cylinder
`A = AddCircle ℓ × (0, π)`: the product of the Haar measure of `AddCircle ℓ` with the pullback of
`TauCeti.sinAngleMeasure` to `(0, π)`. -/
def phaseMeasureOn : Measure (AddCircle ℓ × Ioo 0 Real.pi) :=
  (volume : Measure (AddCircle ℓ)).prod (sinAngleMeasure.comap Subtype.val)

theorem phaseMeasureOn_def :
    phaseMeasureOn ℓ = (volume : Measure (AddCircle ℓ)).prod (sinAngleMeasure.comap Subtype.val) :=
  (rfl)

/-- The phase measure on the phase cylinder of a rectangle `s × t` is `|s| · ∫_t sin δ dδ`. -/
@[simp]
theorem phaseMeasureOn_prod (s : Set (AddCircle ℓ)) (t : Set (Ioo 0 Real.pi)) :
    phaseMeasureOn ℓ (s ×ˢ t) = volume s * sinAngleMeasure (Subtype.val '' t) := by
  rw [phaseMeasureOn_def, Measure.prod_prod,
    (MeasurableEmbedding.subtypeVal measurableSet_Ioo).comap_apply]

/-- The inclusion of the phase cylinder carries `TauCeti.phaseMeasureOn ℓ` to the phase measure
`μ_A`, which is concentrated on it. -/
theorem measurePreserving_prodMap_val_phaseMeasureOn :
    MeasurePreserving (Prod.map id Subtype.val) (phaseMeasureOn ℓ) (phaseMeasure ℓ) := by
  have h := measurePreserving_prodMap_subtype_coe (volume : Measure (AddCircle ℓ))
    sinAngleMeasure (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi))
  rwa [← phaseMeasure_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)] at h
  exact phaseMeasure_compl_univ_prod_Ioo ℓ

/-- The phase measure on the phase cylinder is finite, of total mass `2ℓ`. -/
instance instIsFiniteMeasurePhaseMeasureOn : IsFiniteMeasure (phaseMeasureOn ℓ) := by
  rw [phaseMeasureOn_def]
  infer_instance

/-- **The phase measure on the phase cylinder has full support**: it charges every nonempty open
subset of `A = AddCircle ℓ × (0, π)`. -/
instance instIsOpenPosMeasurePhaseMeasureOn : (phaseMeasureOn ℓ).IsOpenPosMeasure := by
  have he : Topology.IsOpenEmbedding (Prod.map id (Subtype.val : Ioo 0 Real.pi → ℝ)) :=
    (Topology.IsOpenEmbedding.id (X := AddCircle ℓ)).prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  refine ⟨fun U hU ⟨x, hx⟩ => ?_⟩
  have hV := he.isOpenMap U hU
  rw [← he.injective.preimage_image U,
    (measurePreserving_prodMap_val_phaseMeasureOn ℓ).measure_preimage hV.nullMeasurableSet]
  exact (phaseMeasure_pos_of_isOpen ℓ hV ⟨_, mem_image_of_mem _ hx, mem_univ _, x.2.property⟩).ne'

end TauCeti
