/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Quotient measures of proper actions

Let a locally compact group `H` act on a second countable locally compact Hausdorff space `X`.
`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean` relates measures on the orbit space
`H \ X` and on `X`. This file shows that both directions respect finiteness on compact sets, and
that compactly supported continuous functions are enough to determine the quotient measure.

## Main results

* `MulAction.borelSpace_orbitRel_quotient`: the quotient σ-algebra on the orbit space of a proper
  action is the Borel σ-algebra.
* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_quotientMeasure`,
  `MeasureTheory.Measure.isFiniteMeasureOnCompacts_orbitUnfold`: finiteness on compact sets.
* `MeasureTheory.Measure.regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient`: such measures on
  the orbit space of a proper action are regular.
* `MeasureTheory.Measure.eq_quotientMeasure_of_integral_eq`: a measure on `H \ X`, finite on compact
  sets, for which the integration formula holds for compactly supported continuous real functions is
  the quotient measure.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

variable {H X : Type*} [Group H] [MulAction H X] [TopologicalSpace H] [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- The quotient σ-algebra on the orbit space of a proper action on a second countable locally
compact Hausdorff space is the Borel σ-algebra. -/
instance MulAction.borelSpace_orbitRel_quotient [ProperSMul H X] :
    BorelSpace (orbitRel.Quotient H X) := by
  have : SecondCountableTopology (Quotient (orbitRel H X)) :=
    ContinuousConstSMul.secondCountableTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  exact Quotient.borelSpace

namespace MeasureTheory.Measure

variable [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
  [ν.IsMulRightInvariant] [SFinite ν] [MeasurableSMul₂ H X] {μ : Measure X}

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- The quotient measure of a measure finite on compact sets is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_quotientMeasure [LocallyCompactSpace H] [ContinuousSMul H X]
    [WeaklyLocallyCompactSpace X] [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ) :
    IsFiniteMeasureOnCompacts (ν.quotientMeasure μ) := by
  refine ⟨fun C hC ↦ ?_⟩
  -- Lift `C` to a compact set `L`, and thicken `L` along the orbits to `D = V • L`, for a compact
  -- neighbourhood `V` of the identity. Orbits in `C` meet `D` in a set of mass at least `ν V`.
  obtain ⟨L, hL, hCL⟩ :=
    (isOpenMap_quotient_mk'_mul (Γ := H) (T := X)).exists_isCompact_subset_image
      hC fun q _ ↦ Quotient.mk_surjective q
  obtain ⟨V, hV, hV_one⟩ := exists_compact_mem_nhds (1 : H)
  have hD : IsCompact ((fun p : H × X ↦ p.1 • p.2) '' V ×ˢ L) :=
    (hV.prod hL).image continuous_smul
  set D : Set X := (fun p : H × X ↦ p.1 • p.2) '' V ×ˢ L
  have h_ind : Measurable (D.indicator (1 : X → ℝ≥0∞)) :=
    measurable_one.indicator hD.measurableSet
  have h_le : C ⊆ {q | ν V ≤ ∫⁻ h, D.indicator 1 (h • q.out) ∂ν} := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := hCL hq
    -- `Quotient.mk'`, from the quotient map of the topology, is `Quotient.mk` by definition.
    change ν V ≤ ∫⁻ h, D.indicator 1 (h • (Quotient.mk (orbitRel H X) x).out) ∂ν
    rw [lintegral_smul_out (D.indicator (1 : X → ℝ≥0∞))]
    calc ν V ≤ ν {h | h • x ∈ D} := measure_mono fun h hh ↦ ⟨(h, x), ⟨hh, hx⟩, rfl⟩
      _ = ∫⁻ h, {h : H | h • x ∈ D}.indicator 1 h ∂ν :=
          (lintegral_indicator_one (measurable_smul_const x hD.measurableSet)).symm
      -- The indicator of a preimage is a composite by definition.
      _ = ∫⁻ h, D.indicator 1 (h • x) ∂ν := rfl
  refine ENNReal.lt_top_of_mul_ne_top_right (a := ν V) (ne_top_of_le_ne_top
    (hD.measure_lt_top (μ := μ)).ne ?_) (measure_pos_of_mem_nhds ν hV_one).ne'
  calc ν V * ν.quotientMeasure μ C
      ≤ ν V * ν.quotientMeasure μ {q | ν V ≤ ∫⁻ h, D.indicator 1 (h • q.out) ∂ν} := by gcongr
    _ ≤ ∫⁻ q, ∫⁻ h, D.indicator 1 (h • q.out) ∂ν ∂ν.quotientMeasure μ :=
        mul_meas_ge_le_lintegral h_ind.lintegral_smul_out _
    _ = μ D := by
        rw [lintegral_quotientMeasure_lintegral hμ h_ind, lintegral_indicator_one hD.measurableSet]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- For a proper action, a measure on the orbit space that is finite on compact sets unfolds to a
measure finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_orbitUnfold [ProperSMul H X] [IsFiniteMeasureOnCompacts ν]
    (ρ : Measure (orbitRel.Quotient H X)) [IsFiniteMeasureOnCompacts ρ] :
    IsFiniteMeasureOnCompacts (ν.orbitUnfold ρ) := by
  refine ⟨fun K hK ↦ ?_⟩
  -- Every orbit through `K` meets `K` in a set of mass at most `ν S`, with `S` compact.
  have hS : IsCompact {h : H | ((h • ·) '' K ∩ K).Nonempty} :=
    ProperSMul.isCompact_setOfPred_inter_nonempty hK hK
  set S : Set H := {h : H | ((h • ·) '' K ∩ K).Nonempty}
  have h_ind : Measurable (K.indicator (1 : X → ℝ≥0∞)) :=
    measurable_one.indicator hK.measurableSet
  have h_le (q : orbitRel.Quotient H X) : ∫⁻ h, K.indicator 1 (h • q.out) ∂ν ≤
      (Quotient.mk (orbitRel H X) '' K).indicator (fun _ ↦ ν S) q := by
    by_cases hq : q ∈ Quotient.mk (orbitRel H X) '' K
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [indicator_of_mem (mem_image_of_mem _ hx), lintegral_smul_out (K.indicator 1)]
      -- The first step: a composite with an indicator is by definition that of the preimage.
      calc ∫⁻ h, K.indicator 1 (h • x) ∂ν = ∫⁻ h, {h : H | h • x ∈ K}.indicator 1 h ∂ν := rfl
        _ = ν {h : H | h • x ∈ K} :=
            lintegral_indicator_one (measurable_smul_const x hK.measurableSet)
        _ ≤ ν S := measure_mono fun h hh ↦ ⟨h • x, mem_image_of_mem _ hx, hh⟩
    · have h_zero (h : H) : K.indicator (1 : X → ℝ≥0∞) (h • q.out) = 0 :=
        indicator_of_notMem (fun hh ↦ hq ⟨_, hh,
          (Quotient.sound (mem_orbit q.out h)).trans q.out_eq⟩) _
      simp [h_zero]
  calc ν.orbitUnfold ρ K = ∫⁻ q, ∫⁻ h, K.indicator 1 (h • q.out) ∂ν ∂ρ := by
        rw [← lintegral_orbitUnfold ρ h_ind, lintegral_indicator_one hK.measurableSet]
    _ ≤ ∫⁻ q, (Quotient.mk (orbitRel H X) '' K).indicator (fun _ ↦ ν S) q ∂ρ :=
        lintegral_mono h_le
    _ ≤ ν S * ρ (Quotient.mk (orbitRel H X) '' K) := lintegral_indicator_const_le _ _
    _ < ∞ := ENNReal.mul_lt_top hS.measure_lt_top (hK.image continuous_quotient_mk').measure_lt_top

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [MeasurableSMul₂ H X] in
/-- On the orbit space of a proper action, a measure that is finite on compact sets is regular, so
it is a Radon measure. -/
theorem regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient [ProperSMul H X]
    (ρ : Measure (orbitRel.Quotient H X)) [IsFiniteMeasureOnCompacts ρ] : ρ.Regular := by
  have h_quot : IsOpenQuotientMap (Quotient.mk (orbitRel H X)) := isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace (orbitRel.Quotient H X) := h_quot.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient H X) :=
    ContinuousConstSMul.secondCountableTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (orbitRel.Quotient H X)
  infer_instance

/-- **Uniqueness of the quotient measure, for compactly supported continuous functions.** Let `ρ`
be a measure on the orbit space of a proper action, finite on compact sets, with
`∫_{H \ X} ∫_H f (h • x) dν(h) dρ = ∫_X f dμ` for every compactly supported continuous
`f : X → ℝ`. Then `ρ` is the quotient measure of `μ`. -/
theorem eq_quotientMeasure_of_integral_eq [ProperSMul H X] [IsFiniteMeasureOnCompacts ν]
    [HasOrbitCutoff ν X] [IsFiniteMeasureOnCompacts μ] {ρ : Measure (orbitRel.Quotient H X)}
    [IsFiniteMeasureOnCompacts ρ]
    (hρ : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      ∫ q, ∫ h, f (h • q.out) ∂ν ∂ρ = ∫ x, f x ∂μ) :
    ρ = ν.quotientMeasure μ := by
  have := isFiniteMeasureOnCompacts_orbitUnfold (ν := ν) ρ
  suffices h : ν.orbitUnfold ρ = μ by rw [← h, quotientMeasure_orbitUnfold]
  refine ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := (map_continuous f).measurable.coe_nnreal_ennreal
  have h_int : Integrable (fun x ↦ (f x : ℝ)) (ν.orbitUnfold ρ) :=
    (NNReal.continuous_coe.comp (map_continuous f)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left NNReal.coe_zero)
  have h_fin : ∫⁻ q, ∫⁻ h, (f (h • q.out) : ℝ≥0∞) ∂ν ∂ρ ≠ ∞ := by
    rw [← lintegral_orbitUnfold ρ hf]
    simpa only [NNReal.eNorm_eq] using (hasFiniteIntegral_iff_eNorm.1 h_int.2).ne
  rw [← hρ (fun x ↦ (f x : ℝ)) (NNReal.continuous_coe.comp (map_continuous f))
    (f.hasCompactSupport.comp_left NNReal.coe_zero)]
  -- Both sides are the real value of the same iterated lower integral.
  have h_orbit : ∀ᵐ q ∂ρ, ∫⁻ h, (f (h • q.out) : ℝ≥0∞) ∂ν < ∞ :=
    ae_lt_top hf.lintegral_smul_out h_fin
  calc ∫ x, (f x : ℝ) ∂ν.orbitUnfold ρ = (∫⁻ x, (f x : ℝ≥0∞) ∂ν.orbitUnfold ρ).toReal :=
        integral_toReal hf.aemeasurable (.of_forall fun _ ↦ ENNReal.coe_lt_top)
    _ = (∫⁻ q, ∫⁻ h, (f (h • q.out) : ℝ≥0∞) ∂ν ∂ρ).toReal := by rw [lintegral_orbitUnfold ρ hf]
    _ = ∫ q, (∫⁻ h, (f (h • q.out) : ℝ≥0∞) ∂ν).toReal ∂ρ :=
        (integral_toReal hf.lintegral_smul_out.aemeasurable h_orbit).symm
    _ = ∫ q, ∫ h, (f (h • q.out) : ℝ) ∂ν ∂ρ := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        exact (integral_toReal (hf.comp (measurable_smul_const q.out)).aemeasurable
          (.of_forall fun _ ↦ ENNReal.coe_lt_top)).symm

end MeasureTheory.Measure
