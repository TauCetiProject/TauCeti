/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.HittingTime

import TauCeti.Probability.Independence.Stopping
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.HittingTime.Shift
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Version

/-!
# Exit kernels of processes with continuous paths

Let `W` be a process on an s-finite measure space, with values in a space `E` with a continuous
addition. Suppose that every `W t` is almost everywhere strongly measurable and that the paths are
almost surely continuous, and let `D` be an open subset of `E`. For a starting point `x`, the exit
time of the path `t ↦ x + W t` from `D` is the infimum of the times `t ≥ 0` with `x + W t ∉ D`, and
it is infinite if there is no such time. If the path is continuous and its exit time is finite, then
the path is outside `D` at this time. The *exit kernel* of `D` (`TauCeti.Probability.exitKernel`)
sends `x` to the law of the position at the exit time, restricted to the event that this time is
finite. It depends measurably on `x`, its total mass is the measure of the event that the path
leaves `D`, and it gives no mass to `D` itself.

Let `E` be a commutative topological group, and let the measure be finite. If the increments of
`W` after each fixed time are independent of the past and distributed like `W`, then exit kernels of
nested domains compose: to leave `D ⊇ U`, first leave `U` and then leave `D` from the point reached.
In terms of exit laws, `κ_D(x, A) = ∫ κ_D(y, A) κ_U(x, dy)`. This is the strong Markov property at
the exit time from `U`.

## Main results

* `TauCeti.Probability.exitKernel`: the exit kernel of an open set.
* `TauCeti.Probability.exitKernel_apply_univ`: its mass is the measure of the event of
  leaving the set.
* `TauCeti.Probability.exitKernel_apply_self`: it gives no mass to the set.
* `TauCeti.Probability.exitKernel_apply_of_notMem`: if `W 0 = 0` almost surely, a path started
  outside `D` almost surely exits at its starting point.
* `TauCeti.Probability.exitKernel_comp_exitKernel`: for a finite measure and open sets `U ⊆ D`, if
  `t ↦ W (s + t) - W s` is distributed like `W` and independent of `(W u)_{u ≤ s}` for all `s`, then
  `κ_D ∘ₖ κ_U = κ_D`.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, §2.2 and §3.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W V : ℝ≥0 → Ω → E} {U D : Set E}

section Auxiliary

/-- The pairs of a starting point and a sample point for which the translated path leaves `D`, and
does so at a point of `A`. -/
private def exitEvent {Ω E : Type*} [Add E] (W : ℝ≥0 → Ω → E) (D A : Set E) : Set (E × Ω) :=
  {p | Function.hittingAfter (fun t ↦ p.1 + W t p.2) Dᶜ 0 ≠ ⊤ ∧
    p.1 + W (Function.hittingAfter (fun t ↦ p.1 + W t p.2) Dᶜ 0).untopA p.2 ∈ A}

/-- The path of `ω`, as a point of the path space, leaves `D` from `y` at a point of `A` exactly
when the process does so at `ω`. -/
private theorem prodMk_path_mem_exitEvent_iff [Add E] (V : ℝ≥0 → Ω → E) (D A : Set E) (y : E)
    (ω : Ω) :
    (y, fun t ↦ V t ω) ∈ exitEvent (fun t (w : ℝ≥0 → E) ↦ w t) D A ↔ (y, ω) ∈ exitEvent V D A := by
  simp only [exitEvent, mem_ofPred_eq]

/-- For indistinguishable processes, the measures that define the exit kernels at `x` are equal.
This is an equality of images in the sense of `Measure.map`; they are the laws of the exit positions
if the exit positions are almost everywhere measurable. -/
private theorem exit_congr [Add E] [MeasurableSpace E] (h : W ≡ᵐ[P] V) (D : Set E) (x : E) :
    (P.restrict {ω | Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤}).map
        (stoppedValue (fun t ω ↦ x + W t ω)
          fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) =
      (P.restrict {ω | Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0 ≠ ⊤}).map
        (stoppedValue (fun t ω ↦ x + V t ω)
          fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0) :=
  (h.fun_comp (x + ·)).map_restrict_stoppedValue_hittingAfter_eq Dᶜ 0

variable [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [SecondCountableTopology E] [Add E] [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E]

/-- For a measurable process with continuous paths, exit from an open set at a point of a Borel set
is measurable jointly in the starting point and the sample point. -/
private theorem measurableSet_exitEvent {Ω : Type*} {_ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → E}
    (hW : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous (W · ω)) (hD : IsOpen D) {A : Set E}
    (hA : MeasurableSet A) : MeasurableSet (exitEvent W D A) := by
  have hm (t : ℝ≥0) : Measurable fun p : E × Ω ↦ p.1 + W t p.2 :=
    measurable_fst.add ((hW t).comp measurable_snd)
  have hc' (p : E × Ω) : Continuous fun t ↦ p.1 + W t p.2 := continuous_const.add (hc p.2)
  have hT := measurable_hittingAfter_of_isClosed hm hc' hD.isClosed_compl 0
  convert (hT (measurableSet_singleton ⊤)).compl.inter
    ((stronglyMeasurable_stoppedValue_of_continuous (fun t ↦ (hm t).stronglyMeasurable) hc'
      hT).measurable hA) using 1
  ext p
  simp [exitEvent, stoppedValue]

/-- The exit law of a measurable process with continuous paths, as the measure of the slice of the
exit event at the starting point. -/
private theorem map_exit_apply (hW : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous (W · ω))
    (hD : IsOpen D) (x : E) {A : Set E} (hA : MeasurableSet A) :
    (P.restrict {ω | Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤}).map
        (stoppedValue (fun t ω ↦ x + W t ω)
          fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) A =
      P (Prod.mk x ⁻¹' exitEvent W D A) := by
  have hm (t : ℝ≥0) : Measurable fun ω ↦ x + W t ω := (hW t).const_add x
  have hc' (ω : Ω) : Continuous fun t ↦ x + W t ω := continuous_const.add (hc ω)
  have hS := (stronglyMeasurable_stoppedValue_of_continuous (fun t ↦ (hm t).stronglyMeasurable)
    hc' (measurable_hittingAfter_of_isClosed hm hc' hD.isClosed_compl 0)).measurable
  rw [Measure.map_apply hS hA, Measure.restrict_apply (hS hA), inter_comm]
  exact congrArg P (Set.ext fun ω ↦ by simp [exitEvent, stoppedValue])

end Auxiliary

section Kernel

variable [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [SecondCountableTopology E] [Add E] [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E]

/-- The **exit kernel** of an open set `D` for a process `W` on an s-finite measure space, with
almost everywhere strongly measurable values `W t` and almost surely continuous paths: it sends a
starting point `x` to the law of the position of `x + W` at its exit time from `D`, restricted to
the event that this time is finite. The exit time is the infimum of the times at which the path is
outside `D`. -/
noncomputable def exitKernel [SFinite P] (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) : Kernel E E where
  toFun x := (P.restrict {ω | Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤}).map
    (stoppedValue (fun t ω ↦ x + W t ω)
      fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0)
  measurable' := by
    obtain ⟨V, hVm, hVc, hVW⟩ := exists_stronglyMeasurable_continuous_indist hW hc
    simp only [exit_congr hVW.symm]
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [map_exit_apply (fun t ↦ (hVm t).measurable) hVc hD _ hA]
    exact measurable_measure_prodMk_left
      (measurableSet_exitEvent (fun t ↦ (hVm t).measurable) hVc hD hA)

section SFinite

variable [SFinite P]

/-- The exit kernel at `x` is the law of the exit position of `x + W` on the event of exit. -/
theorem exitKernel_apply (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) (x : E) :
    exitKernel hW hc hD x =
      (P.restrict {ω | Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤}).map
        (stoppedValue (fun t ω ↦ x + W t ω)
          fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) :=
  (rfl)

/-- Indistinguishable processes have the same exit kernel. -/
theorem _root_.ProbabilityTheory.Indistinguishable.exitKernel_congr (h : W ≡ᵐ[P] V)
    (hW : ∀ t, AEStronglyMeasurable (W t) P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hV : ∀ t, AEStronglyMeasurable (V t) P) (hVc : ∀ᵐ ω ∂P, Continuous (V · ω)) (hD : IsOpen D) :
    exitKernel hW hc hD = exitKernel hV hVc hD :=
  Kernel.ext fun x ↦ by rw [exitKernel_apply, exitKernel_apply, exit_congr h]

/-- The mass of a Borel set under the exit kernel is the measure of the event that the path leaves
`D`, and does so at a point of this set. -/
theorem exitKernel_apply' (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) (x : E) {A : Set E} (hA : MeasurableSet A) :
    exitKernel hW hc hD x A = P {ω | Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤ ∧
      stoppedValue (fun t ω ↦ x + W t ω)
        (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) ω ∈ A} := by
  obtain ⟨V, hVm, hVc, hVW⟩ := exists_stronglyMeasurable_continuous_indist hW hc
  rw [exitKernel_apply, exit_congr hVW.symm,
    map_exit_apply (fun t ↦ (hVm t).measurable) hVc hD x hA]
  exact measure_congr (eventuallyEqSet_iff.2 (hVW.mono fun ω hω ↦ by
    simp [exitEvent, stoppedValue, hω]))

/-- The total mass of the exit kernel at `x` is the measure of the event that `x + W` leaves `D`. -/
theorem exitKernel_apply_univ (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) (x : E) :
    exitKernel hW hc hD x univ =
      P {ω | Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤} := by
  simp [exitKernel_apply' hW hc hD x .univ]

/-- The exit kernel of an open set `D` gives no mass to `D`: almost every path that leaves `D` is
continuous, and a continuous path is outside `D` at a finite exit time. -/
@[simp]
theorem exitKernel_apply_self (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) (x : E) :
    exitKernel hW hc hD x D = 0 := by
  rw [exitKernel_apply' hW hc hD x hD.measurableSet, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hc] with ω hω ⟨hfin, hmem⟩
  rw [stoppedValue] at hmem
  exact hD.isClosed_compl.hittingAfter_mem_set_of_isRightContinuous_of_ne_top
    (X := fun t ω ↦ x + W t ω) (continuous_const.add hω).isRightContinuous hfin hmem

end SFinite

/-- The exit kernel of a process on a finite measure space is a finite kernel. -/
instance isFiniteKernel_exitKernel [IsFiniteMeasure P] (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) : IsFiniteKernel (exitKernel hW hc hD) :=
  ⟨⟨P univ, measure_lt_top P univ, fun x ↦
    (exitKernel_apply_univ hW hc hD x).trans_le (measure_mono (subset_univ _))⟩⟩

/-- If `P` is a probability measure and from every starting point the path leaves `D` almost surely,
the exit kernel is a Markov kernel. -/
theorem isMarkovKernel_exitKernel [IsProbabilityMeasure P]
    (hW : ∀ t, AEStronglyMeasurable (W t) P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D)
    (h : ∀ x, ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 ≠ ⊤) :
    IsMarkovKernel (exitKernel hW hc hD) :=
  ⟨fun x ↦ ⟨by
    rw [exitKernel_apply_univ, measure_of_measure_compl_eq_zero (h x), measure_univ]⟩⟩

end Kernel

/-- If `W 0 = 0` almost surely and `x` is outside `D`, then the exit kernel at `x` is the point mass
at `x`, multiplied by the total mass of `P`: almost every path from `x` exits at `x`. -/
theorem exitKernel_apply_of_notMem [SFinite P] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [AddZeroClass E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E]
    (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hD : IsOpen D) (h0 : W 0 =ᵐ[P] 0) {x : E} (hx : x ∉ D) :
    exitKernel hW hc hD x = P univ • .dirac x := by
  have h : ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0 = (0 : ℝ≥0) :=
    h0.mono fun ω hω ↦ Function.hittingAfter_eq_start (by simpa [hω] using hx)
  rw [exitKernel_apply, Measure.restrict_eq_self_of_ae_mem (h.mono fun ω hω ↦ by simp [hω])]
  exact (hasLaw_smul_dirac_of_ae_eq (by
    filter_upwards [h, h0] with ω hω hω0; simp [stoppedValue, hω, hω0])).map_eq

section Composition

variable [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [SecondCountableTopology E] [AddCommGroup E] [IsTopologicalAddGroup E] [MeasurableSpace E]
  [BorelSpace E]

/-- Exit from an open set at a point of a Borel set is an event for a starting point and a path. On
the continuous paths it agrees with a set that is measurable for the product σ-algebra. -/
private theorem exists_measurableSet_exitEvent (hD : IsOpen D) {A : Set E} (hA : MeasurableSet A) :
    ∃ G : Set (E × (ℝ≥0 → E)), MeasurableSet G ∧ ∀ (y : E) (w : ℝ≥0 → E), Continuous w →
      ((y, w) ∈ G ↔ (y, w) ∈ exitEvent (fun t w ↦ w t) D A) := by
  have h := measurableSet_exitEvent (W := fun t (w : {w : ℝ≥0 → E // Continuous w}) ↦ w.val t)
    (fun t ↦ (measurable_pi_apply t).comp measurable_subtypeVal) (fun w ↦ w.property) hD hA
  have hcomap : (inferInstance : MeasurableSpace (E × {w : ℝ≥0 → E // Continuous w})) =
      .comap (Prod.map id Subtype.val) (inferInstance : MeasurableSpace (E × (ℝ≥0 → E))) := by
    rw [Prod.instMeasurableSpace, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_id, Subtype.instMeasurableSpace]
  obtain ⟨G, hG, hGe⟩ := hcomap.le _ h
  refine ⟨G, hG, fun y w hw ↦ ?_⟩
  have hy := Set.ext_iff.1 hGe (y, ⟨w, hw⟩)
  rwa [mem_preimage, Prod.map_apply, id_eq, ← prodMk_path_mem_exitEvent_iff] at hy

omit [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
  [IsTopologicalAddGroup E] [MeasurableSpace E] [BorelSpace E] in
/-- Let `U ⊆ D`. The path from `x` leaves `D` at a point of `A` exactly when it leaves `U` and the
restarted path, from the position at the exit from `U`, leaves `D` at a point of `A`. -/
private theorem exitEvent_restart_iff (hUD : U ⊆ D) {A : Set E} (x : E) (ω : Ω) :
    (stoppedValue (fun t ω ↦ x + V t ω)
          (fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0) ω,
        fun t : ℝ≥0 ↦
          stoppedValue V (fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0 + t) ω -
            stoppedValue V (fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0) ω) ∈
          exitEvent (fun t w ↦ w t) D A ∧
        Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0 ≠ ⊤ ↔
      Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0 ≠ ⊤ ∧
        stoppedValue (fun t ω ↦ x + V t ω)
          (fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0) ω ∈ A := by
  have hle : Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0 ≤
      Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0 :=
    Function.hittingAfter_set_antitone _ 0 (compl_subset_compl.2 hUD)
  simp only [exitEvent, mem_ofPred_eq, stoppedValue]
  cases hr : Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0 with
  | top =>
    simp [top_unique (hr.ge.trans hle)]
  | coe r =>
    have hadd (t : ℝ≥0) : x + V r ω + (V (r + t) ω - V r ω) = x + V (t + r) ω := by
      rw [add_add_sub_cancel, add_comm r t]
    simp only [← WithTop.coe_add, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
      hadd, ne_eq, WithTop.coe_ne_top, not_false_eq_true, and_true]
    have hrD : ((0 + r : ℝ≥0) : WithTop ℝ≥0) ≤ Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0 := by
      rwa [zero_add, ← hr]
    exact Function.hittingAfter_shift_ne_top_and_apply_mem_iff zero_le hrD

/-- The composition rule for exit kernels, for a measurable process all of whose paths are
continuous. -/
private theorem exitKernel_comp_exitKernel_of_continuous [IsFiniteMeasure P]
    (hV : ∀ t, Measurable (V t)) (hc : ∀ ω, Continuous (V · ω))
    (hlaw : ∀ s, P.map (fun ω t ↦ V (s + t) ω - V s ω) = P.map fun ω t ↦ V t ω)
    (hind : ∀ s, IndepFun (fun ω t ↦ V (s + t) ω - V s ω) (fun ω (u : Iic s) ↦ V u ω) P)
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D) :
    exitKernel (P := P) (fun t ↦ (hV t).aestronglyMeasurable) (.of_forall hc) hD ∘ₖ
        exitKernel (P := P) (fun t ↦ (hV t).aestronglyMeasurable) (.of_forall hc) hU =
      exitKernel (P := P) (fun t ↦ (hV t).aestronglyMeasurable) (.of_forall hc) hD := by
  let : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  let ℱ := Filtration.naturalOfMeasurable V hV
  have had : Adapted ℱ V := (Filtration.naturalOfMeasurable_le_iff V hV ℱ).1 le_rfl
  have hind' (s : ℝ≥0) :
      Indep (.comap (fun ω t ↦ V (s + t) ω - V s ω) inferInstance) (ℱ s) P := by
    rw [Filtration.naturalOfMeasurable_eq_comap]
    exact (IndepFun_iff_Indep _ _ _).1 (hind s)
  have hlaw' (s : ℝ≥0) : HasLaw (fun ω t ↦ V (s + t) ω - V s ω) (P.map fun ω t ↦ V t ω) P :=
    ⟨(measurable_shift_sub hV s).aemeasurable, hlaw s⟩
  ext x A hA
  have hXa : Adapted ℱ fun t ω ↦ x + V t ω := fun t ↦ (had t).const_add x
  have hXc (ω : Ω) : Continuous fun t ↦ x + V t ω := continuous_const.add (hc ω)
  have hτ := hXa.isStoppingTime_hittingAfter_compl_of_isOpen hXc hU 0
  have hZ := measurable_stoppedValue
    ((stronglyAdapted_iff_adapted.2 hXa).isStronglyProgressive_of_continuous hXc) hτ
  have hS : MeasurableSet {ω | Function.hittingAfter (fun t ↦ x + V t ω) Uᶜ 0 ≠ ⊤} :=
    hτ.measurableSet_eq_top.compl
  -- the event that a path from a given point leaves `D` at a point of `A`, on the path space
  obtain ⟨G, hG, hGc⟩ := exists_measurableSet_exitEvent hD hA
  have hκ (y : E) :
      exitKernel (P := P) (fun t ↦ (hV t).aestronglyMeasurable) (.of_forall hc) hD y A =
      P.map (fun ω t ↦ V t ω) (Prod.mk y ⁻¹' G) := by
    rw [Measure.map_apply (measurable_pi_iff.2 hV) (measurable_prodMk_left hG), exitKernel_apply,
      map_exit_apply hV hc hD y hA]
    refine congrArg P (Set.ext fun ω ↦ ?_)
    rw [mem_preimage, mem_preimage, mem_preimage, hGc y _ (hc ω), prodMk_path_mem_exitEvent_iff]
  -- the position at the exit from `U` and the restarted path have a product law
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (V · ω) := .of_forall fun ω ↦ (hc ω).isRightContinuous
  have hjoint := hτ.map_restrict_prodMk_stoppedValue_add_const_sub_stoppedValue_eq_prod hrc hlaw'
    hind' hZ .univ
  have hpath := hτ.hasLaw_restrict_stoppedValue_add_const_sub_stoppedValue hrc hlaw' hind' .univ
  rw [univ_inter] at hjoint hpath
  rw [Kernel.comp_apply' _ _ _ hA, lintegral_congr hκ, exitKernel_apply, ← Measure.prod_apply hG,
    ← hjoint, exitKernel_apply' _ _ hD x hA, Measure.map_apply_of_aemeasurable
      ((hZ.mono hτ.measurableSpace_le le_rfl).aemeasurable.prodMk hpath.aemeasurable) hG,
    Measure.restrict_apply' hS]
  congr 1
  ext ω
  exact (and_congr_left' (hGc _ _ (continuous_stoppedValue_add_const_sub_stoppedValue _
    (hc ω)))).trans (exitEvent_restart_iff hUD x ω)

/-- **Exit kernels of nested domains compose.** Let the measure be finite, and suppose that for
every time `s` the increments `t ↦ W (s + t) - W s` are distributed like `W` and independent of
`(W u)_{u ≤ s}`. To leave an open set `D` from `x`, the path first leaves the smaller open set `U`,
and then leaves `D` from the point reached: `κ_D(x, A) = ∫ κ_D(y, A) κ_U(x, dy)`. Neither exit has
to happen almost surely. -/
theorem exitKernel_comp_exitKernel [IsFiniteMeasure P] (hW : ∀ t, AEStronglyMeasurable (W t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hlaw : ∀ s, P.map (fun ω t ↦ W (s + t) ω - W s ω) = P.map fun ω t ↦ W t ω)
    (hind : ∀ s, IndepFun (fun ω t ↦ W (s + t) ω - W s ω) (fun ω (u : Iic s) ↦ W u ω) P)
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D) :
    exitKernel hW hc hD ∘ₖ exitKernel hW hc hU = exitKernel hW hc hD := by
  obtain ⟨V, hVm, hVc, hVW⟩ := exists_stronglyMeasurable_continuous_indist hW hc
  have hV (t : ℝ≥0) : Measurable (V t) := (hVm t).measurable
  have hinc (s : ℝ≥0) : (fun ω t ↦ W (s + t) ω - W s ω) =ᵐ[P] fun ω t ↦ V (s + t) ω - V s ω :=
    hVW.symm.ae_eq.fun_comp fun w t ↦ w (s + t) - w s
  simp only [hVW.symm.exitKernel_congr hW hc (fun t ↦ (hV t).aestronglyMeasurable)
    (.of_forall hVc)]
  refine exitKernel_comp_exitKernel_of_continuous hV hVc (fun s ↦ ?_) (fun s ↦ ?_) hU hD hUD
  · rw [← Measure.map_congr (hinc s), hlaw s]
    exact Measure.map_congr hVW.symm.ae_eq
  · exact (hind s).congr (hinc s) (hVW.symm.ae_eq.fun_comp fun w (u : Iic s) ↦ w u)

end Composition

end TauCeti.Probability
