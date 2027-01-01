/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Quotient measures of proper actions

Let a locally compact group `H` act on a second countable locally compact Hausdorff space `X`.
`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean` relates measures on the orbit space `H \ X`
and on `X`. This file shows that both directions respect finiteness on compact sets: the quotient
measure under the unfolding hypothesis of that file, and the unfolding if the action is proper. If a
proper action has an orbit cutoff for the measure `ν` on `H`, which it does whenever `ν ≠ 0`
(`MeasureTheory.hasOrbitCutoff_of_properSMul`), and the measure on `X` is finite on compact sets,
then the integration formula for compactly supported continuous functions determines the quotient
measure among the measures finite on compact sets. A measure on `H \ X` that is finite on compact
sets is then regular
(`MeasureTheory.Measure.regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient`).

## Main results

* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_quotientMeasure`,
  `MeasureTheory.Measure.isFiniteMeasureOnCompacts_orbitUnfold`: finiteness on compact sets.
* `MeasureTheory.Measure.cutoffMeasure_lt_top_of_forall_exists_smul_mem`: a set whose points have
  orbits meeting a fixed compact set has finite volume in the quotient.
* `MeasureTheory.Measure.exists_setLIntegral_orbitUnfold_comp_mk_le`: integrals over a compact
  subset of `X` of functions on the orbit space, for the unfolded measure, are bounded by a constant
  times integrals over the orbit space.
* `MeasureTheory.Measure.eq_quotientMeasure_of_integral_eq`: if a proper action has an orbit cutoff
  and `μ` is finite on compact sets, then a measure on `H \ X`, finite on compact sets, for which
  the integration formula holds for compactly supported continuous real functions is the quotient
  measure of `μ`.

Each result has an additive version.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

variable {H X : Type*} [Group H] [MulAction H X] [TopologicalSpace H] [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

namespace MeasureTheory.Measure

variable [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
  [ν.IsMulRightInvariant] [SFinite ν] [MeasurableSMul₂ H X] {μ : Measure X}

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Let `ν` be positive on nonempty open sets. If `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν`
to `μ`, and `μ` is finite on compact sets, then the quotient measure of `μ` is finite on compact
sets. -/
@[to_additive /-- Let `ν` be positive on nonempty open sets. If `(x, h) ↦ h +ᵥ x` carries
`ν.addCutoffMeasure μ × ν` to `μ`, and `μ` is finite on compact sets, then the quotient measure of
`μ` is finite on compact sets. -/]
theorem isFiniteMeasureOnCompacts_quotientMeasure [LocallyCompactSpace H] [ContinuousSMul H X]
    [WeaklyLocallyCompactSpace X] [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ) :
    IsFiniteMeasureOnCompacts (ν.quotientMeasure μ) := by
  refine ⟨fun C hC ↦ ?_⟩
  -- Lift `C` to a compact set `L`, and thicken `L` along the orbits to `D = V • L`, for a compact
  -- neighbourhood `V` of the identity. Orbits in `C` meet `D` in a set of mass at least `ν V`.
  obtain ⟨L, hL, hCL⟩ :=
    (isOpenQuotientMap_quotientMk (Γ := H) (T := X)).isOpenMap.exists_isCompact_subset_image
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
    rw [mem_ofPred_eq, lintegral_smul_out (D.indicator (1 : X → ℝ≥0∞))]
    calc ν V ≤ ν {h | h • x ∈ D} := measure_mono fun h hh ↦ ⟨(h, x), ⟨hh, hx⟩, rfl⟩
      _ = ∫⁻ h, {h : H | h • x ∈ D}.indicator 1 h ∂ν :=
          (lintegral_indicator_one (measurable_smul_const x hD.measurableSet)).symm
      _ = ∫⁻ h, D.indicator 1 (h • x) ∂ν :=
          lintegral_congr fun h ↦ indicator_comp_right (g := (1 : X → ℝ≥0∞)) (· • x)
  refine ENNReal.lt_top_of_mul_ne_top_right (a := ν V) (ne_top_of_le_ne_top
    (hD.measure_lt_top (μ := μ)).ne ?_) (measure_pos_of_mem_nhds ν hV_one).ne'
  calc ν V * ν.quotientMeasure μ C
      ≤ ν V * ν.quotientMeasure μ {q | ν V ≤ ∫⁻ h, D.indicator 1 (h • q.out) ∂ν} := by gcongr
    _ ≤ ∫⁻ q, ∫⁻ h, D.indicator 1 (h • q.out) ∂ν ∂ν.quotientMeasure μ :=
        mul_meas_ge_le_lintegral h_ind.lintegral_smul_out _
    _ = μ D := by
        rw [lintegral_quotientMeasure_lintegral hμ h_ind.aemeasurable,
          lintegral_indicator_one hD.measurableSet]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- **Sets that are compact modulo `H` have finite volume in `H \ X`.** If the orbit of every point
of `S` meets the compact set `C`, then `S` has finite mass for the measure on `X` which computes
integrals over `H \ X`. -/
@[to_additive addCutoffMeasure_lt_top_of_forall_exists_vadd_mem /-- **Sets that are compact modulo
`H` have finite volume in `H \ X`.** If the orbit of every point of `S` meets the compact set `C`,
then `S` has finite mass for the measure on `X` which computes integrals over `H \ X`. -/]
theorem cutoffMeasure_lt_top_of_forall_exists_smul_mem [LocallyCompactSpace H] [ContinuousSMul H X]
    [WeaklyLocallyCompactSpace X] [ν.IsOpenPosMeasure] [ν.IsInvInvariant] [HasOrbitCutoff ν X]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] [SMulInvariantMeasure H X μ] {C S : Set X}
    (hC : IsCompact C) (hS : ∀ x ∈ S, ∃ h : H, h • x ∈ C) : ν.cutoffMeasure μ S < ∞ := by
  have := isFiniteMeasureOnCompacts_quotientMeasure
    (measurePreserving_cutoffMeasure (ν := ν) (μ := μ))
  have hsub : S ⊆ Quotient.mk (orbitRel H X) ⁻¹' (Quotient.mk (orbitRel H X) '' C) := fun x hx ↦ by
    obtain ⟨h, hh⟩ := hS x hx
    exact ⟨h • x, hh, Quotient.sound (mem_orbit x h)⟩
  calc ν.cutoffMeasure μ S
      ≤ ν.cutoffMeasure μ (Quotient.mk (orbitRel H X) ⁻¹' (Quotient.mk (orbitRel H X) '' C)) :=
        measure_mono hsub
    _ ≤ ν.quotientMeasure μ (Quotient.mk (orbitRel H X) '' C) := by
        rw [quotientMeasure_def]
        exact le_map_apply measurable_quotient_mk''.aemeasurable _
    _ < ∞ := (hC.image isOpenQuotientMap_quotientMk.continuous).measure_lt_top

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- For a proper action and a compact set `K` in `X`, there is a constant `c` such that the
integral over `K`, for the unfolding of `ρ`, of the pullback of a measurable function `F ≥ 0` on the
orbit space is at most `c` times the integral of `F` over the image of `K`. The constant depends
neither on `F` nor on `ρ`. -/
@[to_additive exists_setLIntegral_addOrbitUnfold_comp_mk_le /-- For a proper additive action and a
compact set `K` in `X`, there is a constant `c` such that the integral over `K`, for the unfolding
of `ρ`, of the pullback of a measurable function `F ≥ 0` on the orbit space is at most `c` times the
integral of `F` over the image of `K`. The constant depends neither on `F` nor on `ρ`. -/]
theorem exists_setLIntegral_orbitUnfold_comp_mk_le [ProperSMul H X] [IsFiniteMeasureOnCompacts ν]
    {K : Set X} (hK : IsCompact K) :
    ∃ c : ℝ≥0, ∀ (ρ : Measure (orbitRel.Quotient H X)) {F : orbitRel.Quotient H X → ℝ≥0∞},
      Measurable F → ∫⁻ x in K, F (Quotient.mk (orbitRel H X) x) ∂ν.orbitUnfold ρ ≤
        c * ∫⁻ q in Quotient.mk (orbitRel H X) '' K, F q ∂ρ := by
  -- Every orbit through `K` meets `K` in a set of mass at most `ν S`, with `S` compact.
  have hS : IsCompact {h : H | ((h • ·) '' K ∩ K).Nonempty} :=
    ProperSMul.isCompact_setOfPred_inter_nonempty hK hK
  set S : Set H := {h : H | ((h • ·) '' K ∩ K).Nonempty}
  refine ⟨(ν S).toNNReal, fun ρ F hF ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hS.measure_lt_top.ne]
  have h_le (q : orbitRel.Quotient H X) : ν {h : H | h • q.out ∈ K} * F q ≤
      (Quotient.mk (orbitRel H X) '' K).indicator (fun q ↦ ν S * F q) q := by
    by_cases hq : q ∈ Quotient.mk (orbitRel H X) '' K
    · obtain ⟨x, hx, rfl⟩ := hq
      obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
      rw [indicator_of_mem (mem_image_of_mem _ hx), ← measure_preimage_mul_right ν a]
      gcongr
      refine fun h hh ↦ ⟨h • x, mem_image_of_mem _ hx, ?_⟩
      rwa [mem_preimage, mem_ofPred_eq, mul_smul, ha] at hh
    · have h_empty : {h : H | h • q.out ∈ K} = ∅ := eq_empty_of_forall_notMem fun h hh ↦
        hq ⟨_, hh, (Quotient.sound (mem_orbit q.out h)).trans q.out_eq⟩
      rw [h_empty, measure_empty, zero_mul]
      exact zero_le
  have hFK : Measurable (K.indicator fun x ↦ F (Quotient.mk (orbitRel H X) x)) :=
    (hF.comp measurable_quotient_mk'').indicator hK.measurableSet
  calc ∫⁻ x in K, F (Quotient.mk (orbitRel H X) x) ∂ν.orbitUnfold ρ
      = ∫⁻ q, ν {h : H | h • q.out ∈ K} * F q ∂ρ := by
        rw [← lintegral_indicator hK.measurableSet, lintegral_orbitUnfold ρ hFK.aemeasurable]
        refine lintegral_congr fun q ↦ ?_
        have hq (h : H) : K.indicator (fun x ↦ F (Quotient.mk (orbitRel H X) x)) (h • q.out) =
            {h : H | h • q.out ∈ K}.indicator (fun _ ↦ F q) h := by
          have : Quotient.mk (orbitRel H X) (h • q.out) = q :=
            (Quotient.sound (mem_orbit q.out h)).trans q.out_eq
          classical simp only [indicator_apply, mem_ofPred_eq, this]
        have hm : MeasurableSet {h : H | h • q.out ∈ K} :=
          measurable_smul_const q.out hK.measurableSet
        simp only [hq, lintegral_indicator_const hm, mul_comm (F q)]
    _ ≤ ∫⁻ q, (Quotient.mk (orbitRel H X) '' K).indicator (fun q ↦ ν S * F q) q ∂ρ :=
        lintegral_mono h_le
    _ ≤ ∫⁻ q in Quotient.mk (orbitRel H X) '' K, ν S * F q ∂ρ := lintegral_indicator_le _ _
    _ = ν S * ∫⁻ q in Quotient.mk (orbitRel H X) '' K, F q ∂ρ := lintegral_const_mul _ hF

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- For a proper action, a measure on the orbit space that is finite on compact sets unfolds to a
measure finite on compact sets. -/
@[to_additive isFiniteMeasureOnCompacts_addOrbitUnfold /-- For a proper additive action, a measure
on the orbit space that is finite on compact sets unfolds to a measure finite on compact sets. -/]
instance isFiniteMeasureOnCompacts_orbitUnfold [ProperSMul H X] [IsFiniteMeasureOnCompacts ν]
    (ρ : Measure (orbitRel.Quotient H X)) [IsFiniteMeasureOnCompacts ρ] :
    IsFiniteMeasureOnCompacts (ν.orbitUnfold ρ) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_setLIntegral_orbitUnfold_comp_mk_le (ν := ν) hK
  have h := hc ρ (F := 1) measurable_one
  simp only [Pi.one_apply, setLIntegral_one] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (hK.image isOpenQuotientMap_quotientMk.continuous).measure_lt_top)

omit [OpensMeasurableSpace X] in
/-- **Uniqueness of the quotient measure, for compactly supported continuous functions.** Let the
action be proper, with an orbit cutoff for `ν`, and let `μ` be finite on compact sets. Let `ρ` be a
measure on the orbit space, finite on compact sets, with
`∫_{H \ X} ∫_H f (h • x) dν(h) dρ = ∫_X f dμ` for every compactly supported continuous
`f : X → ℝ`. Then `ρ` is the quotient measure of `μ`. A proper action has an orbit cutoff whenever
`ν ≠ 0` (`MeasureTheory.hasOrbitCutoff_of_properSMul`). -/
@[to_additive /-- **Uniqueness of the quotient measure, for compactly supported continuous
functions.** Let the additive action be proper, with an additive orbit cutoff for `ν`, and let `μ`
be finite on compact sets. Let `ρ` be a measure on the orbit space, finite on compact sets, with
`∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) dρ = ∫_X f dμ` for every compactly supported continuous `f : X → ℝ`.
Then `ρ` is the quotient measure of `μ`. A proper additive action has an additive orbit cutoff
whenever `ν ≠ 0` (`MeasureTheory.hasAddOrbitCutoff_of_properVAdd`). -/]
theorem eq_quotientMeasure_of_integral_eq [BorelSpace X] [ProperSMul H X]
    [IsFiniteMeasureOnCompacts ν] [HasOrbitCutoff ν X] [IsFiniteMeasureOnCompacts μ]
    {ρ : Measure (orbitRel.Quotient H X)} [IsFiniteMeasureOnCompacts ρ]
    (hρ : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      ∫ q, ∫ h, f (h • q.out) ∂ν ∂ρ = ∫ x, f x ∂μ) :
    ρ = ν.quotientMeasure μ := by
  suffices h : ν.orbitUnfold ρ = μ by rw [← h, quotientMeasure_orbitUnfold]
  refine ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  have hf : Continuous fun x ↦ (f x : ℝ) := NNReal.continuous_coe.comp (map_continuous f)
  have hfc : HasCompactSupport fun x ↦ (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
  rw [integral_orbitUnfold (hf.integrable_of_hasCompactSupport hfc), hρ _ hf hfc]

end MeasureTheory.Measure
