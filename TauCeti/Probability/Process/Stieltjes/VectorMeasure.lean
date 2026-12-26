/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.Probability.Process.Variation
public import Mathlib.Probability.Process.Adapted
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.Topology.Order.Cadlag

/-!
# Stieltjes vector measures of the paths of processes

For strongly adapted processes valued in a complete normed group with BV paths on a finite
horizon, fixed-set evaluations of the finite-horizon Stieltjes vector measure
`BoundedVariationOn.vectorMeasureIcc` are strongly measurable at the horizon. The time order may
have gaps, as in `ℕ`. This supplies finite-variation integrators without assuming that the original
path is increasing or globally BV. The open initial endpoint excludes an initial atom.

For continuous real paths, the predictable variation parts from
`MeasureTheory.StronglyAdapted.exists_stieltjesFunction_sub_stieltjesFunction` identify it with
the difference of the parts' restricted Stieltjes measures via
`BoundedVariationOn.vectorMeasureIcc_eq_toSignedMeasure_sub`.

For a process with right-continuous paths on a time index with a bottom element, possibly with gaps,
the Stieltjes vector measures of the paths of finite total variation form a random vector measure,
dominated by the Stieltjes measures of the variation process
(`MeasureTheory.exists_randomVectorMeasure_eq_stieltjesMeasure`).
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory.StronglyAdapted

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [CompactIccSpace R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {ℱ : Filtration R m} {X : R → Ω → E} {a b : R}

/-- Every fixed-set evaluation of the finite-horizon Stieltjes vector measure of a strongly
adapted process with BV paths on that horizon is strongly measurable at the horizon.
No moments or path regularity outside the horizon are required. -/
theorem stronglyMeasurable_vectorMeasureIcc_apply (hX : StronglyAdapted ℱ X)
    (hab : a ≤ b)
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set R) :
    StronglyMeasurable[ℱ b] (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  let : MeasurableSpace Ω := ℱ b
  exact BoundedVariationOn.stronglyMeasurable_vectorMeasureIcc_apply hab
    (fun _ ht => hX.stronglyMeasurable_le ht.2) hv s

/-- Every fixed-set evaluation of the finite-horizon Stieltjes vector measure of an
adapted process in a second-countable Borel space with BV paths on that horizon is measurable
at the horizon. No moments or path regularity outside the horizon are required. -/
theorem _root_.MeasureTheory.Adapted.measurable_vectorMeasureIcc_apply
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hX : Adapted ℱ X) (hab : a ≤ b)
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set R) :
    Measurable[ℱ b] (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  let : MeasurableSpace Ω := ℱ b
  exact BoundedVariationOn.measurable_vectorMeasureIcc_apply hab
    (fun _ ht => hX.measurable_le ht.2) hv s

end MeasureTheory.StronglyAdapted

/-! ### Paths of finite total variation -/

namespace MeasureTheory

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup F] [CompleteSpace F] {A : ι → Ω → F}

/-- **The Stieltjes vector measures of the paths of a process.** Let `A` be a process with strongly
measurable values and right-continuous paths, on a time index which may have gaps. There is a random
vector measure `μ` such that, for every `ω` for which the path of `A` has finite total variation,
`μ ω` is the Stieltjes vector measure of that path. For these `ω`, the mass of `(a, b]` is
`A b ω - A a ω`, and `μ ω` is dominated by the Stieltjes measure of the path of the variation
process of `A`. -/
theorem exists_randomVectorMeasure_eq_stieltjesMeasure
    (hA : ∀ t, StronglyMeasurable (A t)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    ∃ μ : Ω → VectorMeasure ι F, (∀ s, StronglyMeasurable fun ω ↦ μ ω s) ∧
      ∀ ω (h : BoundedVariationOn (A · ω) univ),
        μ ω = h.stieltjesMeasure ∧
        (∀ a b, a ≤ b → μ ω (Ioc a b) = A b ω - A a ω) ∧
        ∀ s, ‖μ ω s‖ₑ ≤ stieltjesMeasureOfMono (variationProcess A ⊥ · ω) s := by
  classical
  have h_lim (ω : Ω) : (A · ω).rightLim = (A · ω) := (hA_rc ω).rightLim_eq
  let μ (ω : Ω) : VectorMeasure ι F :=
    if h : BoundedVariationOn (A · ω) univ then h.stieltjesMeasure else 0
  have hμ {ω : Ω} (h : BoundedVariationOn (A · ω) univ) : μ ω = h.stieltjesMeasure := dite_eq_left h
  have hμ_Ioc {ω : Ω} (h : BoundedVariationOn (A · ω) univ) {a b : ι} (hab : a ≤ b) :
      μ ω (Ioc a b) = A b ω - A a ω := by
    rw [hμ h, h.stieltjesMeasure_Ioc hab, h_lim]
  -- the total variation is measurable, so it suffices to evaluate the measures where it is finite
  have hN : MeasurableSet {ω | BoundedVariationOn (A · ω) univ} :=
    ((measurable_eVariationOn_of_isRightContinuousOn (s := univ) (fun t _ ↦ hA t)
      fun ω ↦ (hA_rc ω).isRightContinuousOn) (measurableSet_singleton ∞)).compl
  have hμ_Iic (b : ι) : StronglyMeasurable fun ω ↦ μ ω (Iic b) := by
    convert ((hA b).sub (hA ⊥)).indicator hN using 1
    ext ω
    by_cases h : BoundedVariationOn (A · ω) univ
    · rw [indicator_of_mem h, ← Icc_bot, ← insert_left_Ioc bot_le, insert_eq,
        VectorMeasure.of_union (by simp) (measurableSet_singleton ⊥) measurableSet_Ioc,
        hμ_Ioc h bot_le, hμ h, h.stieltjesMeasure_singleton_of_isBot isBot_bot, h_lim]
      simp
    · rw [indicator_of_notMem h]
      simp [μ, h]
  refine ⟨μ, VectorMeasure.stronglyMeasurable_apply_of_isPiSystem μ
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ι)) isPiSystem_Iic ?_ ?_,
    fun ω h ↦ ⟨hμ h, fun a b hab ↦ hμ_Ioc h hab, fun s ↦ ?_⟩⟩
  · obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    have h_univ : ⋃ n, Iic (u n) = univ := iUnion_eq_univ_iff.2 fun x ↦
      (hu.eventually_ge_atTop x).exists
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hμ_Iic (u n))
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    rw [← h_univ]
    exact (μ ω).tendsto_vectorMeasure_iUnion_atTop_nat (monotone_Iic.comp hu_mono)
      fun n ↦ measurableSet_Iic
  · rintro _ ⟨b, rfl⟩
    exact hμ_Iic b
  · rw [hμ h]
    refine (VectorMeasure.eNorm_measure_le_variation _ _).trans_eq ?_
    simp only [h.variation_stieltjesMeasure_of_isRightContinuous (hA_rc ω) ⊥,
      variationProcess_apply]

end MeasureTheory
