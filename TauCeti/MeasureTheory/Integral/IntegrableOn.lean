/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Integrability on pieces of a space

Let `G` be a topological space with a measurable structure in which open sets are measurable. A
function that agrees on an open set `U` of finite measure with `Φ ∘ π`, for a locally constant map
`π : U → R` to a finite type, is a simple function on `U` for the pulled-back measure, hence
integrable on `U` (`MeasureTheory.integrableOn_of_eq_comp`).

An almost everywhere finitely strongly measurable function, on an arbitrary measure space, is
integrable on each piece of a countable measurable partition of a set off which it vanishes almost
everywhere (`MeasureTheory.AEFinStronglyMeasurable.exists_pairwise_disjoint_integrableOn`). This
reduces statements about such functions to statements about integrable ones, piece by piece.

A map into a Borel space that is continuous at almost every point is almost everywhere measurable,
with no measurability hypothesis (`TauCeti.aemeasurable_of_ae_continuousAt`): its continuity set has
full measure, hence is null-measurable, and Mathlib's `ContinuousOn.aemeasurable₀` applies. This is
what lets the mapping theorem of weak convergence push laws forward along maps that are only
continuous at almost every point of the limit law.

On a linear order, the truncation `φ (max x a)` of an integrable function `φ` is integrable if the
ray `(-∞, a)` is null measurable and the constant `φ a` is integrable on it
(`MeasureTheory.Integrable.comp_max`).
-/

public section

open Function Set

namespace MeasureTheory

variable {G R E : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup E]
  [TopologicalSpace G] [OpensMeasurableSpace G]

/-- In a space whose open sets are measurable, a function that agrees on an open set `U` of finite
measure with a function of a locally constant map `π : U → R` to a finite type is integrable on
`U`. -/
theorem integrableOn_of_eq_comp [Finite R] {U : Set G} (hU : IsOpen U) (hμU : μ U ≠ ⊤)
    {π : U → R} (hπ : IsLocallyConstant π) {f : G → E} {Φ : R → E}
    (hf : ∀ x : U, f x = Φ (π x)) : IntegrableOn f U μ := by
  have : IsFiniteMeasure (μ.comap Subtype.val) :=
    ⟨by
      rw [comap_subtypeVal_apply hU.measurableSet, Set.image_univ, Subtype.range_coe]
      exact hμU.lt_top⟩
  -- `π` is a simple function on `U`: its fibres are open and its range is finite
  let p : SimpleFunc U R := ⟨π, fun r ↦ (hπ.isOpen_fiber r).measurableSet, Set.toFinite _⟩
  have hp : ⇑p = π := SimpleFunc.coe_mk _ _ _
  have hfp : f ∘ Subtype.val = p.map Φ := by
    rw [SimpleFunc.coe_map, hp]
    exact funext hf
  rw [integrableOn_iff_comap_subtypeVal hU.measurableSet, hfp]
  exact (p.map Φ).integrable_of_isFiniteMeasure

/-- An almost everywhere finitely strongly measurable function vanishes almost everywhere off the
union of a sequence of pairwise disjoint measurable sets, on each of which it is integrable. The
measure is arbitrary. -/
theorem AEFinStronglyMeasurable.exists_pairwise_disjoint_integrableOn {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {f : α → E} (hf : AEFinStronglyMeasurable f ν) :
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      f =ᵐ[ν.restrict (⋃ n, D n)ᶜ] 0 ∧ ∀ n, IntegrableOn f (D n) ν := by
  obtain ⟨t, ht, hft, htσ⟩ := hf.exists_set_sigmaFinite
  have hg := hf.finStronglyMeasurable_mk.stronglyMeasurable
  -- Spanning sets of finite `ν.restrict t`-measure on which a representative is bounded by `n`.
  obtain ⟨s, hs, hsU⟩ := exists_spanning_measurableSet_le hg.nnNorm.measurable (ν.restrict t)
  set P : ℕ → Set α := fun n ↦ t ∩ s n
  have hPm : ∀ n, MeasurableSet (P n) := fun n ↦ ht.inter (hs n).1
  have hPt : ⋃ n, P n = t := by rw [← inter_iUnion, hsU, inter_univ]
  refine ⟨disjointed P, MeasurableSet.disjointed hPm, disjoint_disjointed P, by
    rwa [iUnion_disjointed, hPt], fun n ↦ (IntegrableOn.mono_set ?_ (disjointed_subset P n))⟩
  -- Each piece has finite measure, and `f` is bounded by `n` almost everywhere on it.
  refine Measure.integrableOn_of_bounded (M := n) ?_
    (hg.aestronglyMeasurable.congr hf.ae_eq_mk.symm) ?_
  · rw [show P n = s n ∩ t from inter_comm _ _, ← Measure.restrict_apply (hs n).1]
    exact (hs n).2.1.ne
  · filter_upwards [ae_restrict_of_ae hf.ae_eq_mk, ae_restrict_mem (hPm n)] with a ha haP
    exact ha ▸ NNReal.coe_le_coe.2 ((hs n).2.2 a haP.2)

/-- For `φ` integrable under a measure `ρ` on a linear order, and a null measurable ray `(-∞, a)`
on which the constant `φ a` is integrable (the ray has finite mass or `φ a = 0`), the truncation
`x ↦ φ (max x a)` is integrable. -/
theorem Integrable.comp_max {α E : Type*} [LinearOrder α] [MeasurableSpace α]
    [NormedAddCommGroup E] {ρ : Measure α} {φ : α → E} (hφρ : Integrable φ ρ) {a : α}
    (hm : NullMeasurableSet (Iio a) ρ) (ha : IntegrableOn (fun _ : α ↦ φ a) (Iio a) ρ) :
    Integrable (fun x ↦ φ (max x a)) ρ := by
  classical
  -- The truncation is constant on `(-∞, a)` and equal to `φ` on the complement.
  have h : (fun x ↦ φ (max x a)) = (Iio a).piecewise (fun _ ↦ φ a) φ := by
    ext x
    rcases lt_or_ge x a with hx | hx
    · rw [piecewise_eq_of_mem _ _ _ (mem_Iio.2 hx), max_eq_right hx.le]
    · rw [piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hx), max_eq_left hx]
  rw [h]
  exact Integrable.piecewise hm ha hφρ.integrableOn

end MeasureTheory

open MeasureTheory Metric in
/-- A function continuous on a compact closed ball is integrable on the corresponding open ball
for any measure finite on compact sets. -/
theorem ContinuousOn.integrableOn_ball {X E : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} {x : X} {r : ℝ} (hf : ContinuousOn f (closedBall x r)) :
    IntegrableOn f (ball x r) μ :=
  hf.integrableOn_of_subset_isCompact (isCompact_closedBall x r) measurableSet_ball
    ball_subset_closedBall measure_ball_ne_top

namespace TauCeti

open MeasureTheory

/-- A map into a Borel space that is continuous at almost every point is almost everywhere
measurable. -/
theorem aemeasurable_of_ae_continuousAt {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {f : X → Y} (hf : ∀ᵐ x ∂μ, ContinuousAt f x) : AEMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {x | ContinuousAt f x}) hf]
  have hs : NullMeasurableSet {x | ContinuousAt f x} μ := by
    simpa only [Set.compl_ofPred, not_not] using (NullMeasurableSet.of_null (ae_iff.1 hf)).compl
  exact (continuousOn_of_forall_continuousAt fun _ hx ↦ hx).aemeasurable₀ hs

end TauCeti
