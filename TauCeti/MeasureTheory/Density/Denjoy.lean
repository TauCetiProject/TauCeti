/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Density.ApproximateContinuity

/-!
# Density points and Denjoy's theorem

A set `s` has density `0` at `x` (`TauCeti.HasDensityZeroAt`) when it has density `0` there in
the sense of `TauCeti.HasDensityAt` (closed balls, outer measure), and `x` is a density point of
`s` (`TauCeti.IsDensityPoint`) when `sᶜ` has density `0` at `x`. By Lebesgue's density theorem a
set is null-measurable exactly when almost every point of it is a density point of it. Applied to
the preimages of open sets this gives Denjoy's theorem: a function is almost everywhere measurable
exactly when it is approximately continuous (`TauCeti.ApproximatelyContinuousAt`) almost
everywhere.

## Main results

* `TauCeti.nullMeasurableSet_iff_ae_isDensityPoint`: a set is null-measurable iff almost every
  point of it is a density point of it;
* `AEMeasurable.ae_approximatelyContinuousAt`,
  `TauCeti.aemeasurable_of_ae_approximatelyContinuousAt` and
  `TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`: **Denjoy's theorem**, a function
  into a second-countable metric space is almost everywhere measurable iff it is approximately
  continuous almost everywhere, for a locally finite measure on a second-countable metric space
  with the Besicovitch covering property (Lebesgue measure on `ℝ`, for instance).

The density-point definitions and the forward half of Denjoy's theorem are adapted from
`CKMA.ApproximatelyContinuousAt` and `CKMA.ae_approximatelyContinuousAt` in the file
`CKMA/Analysis/Real/ApproximateContinuity.lean` of B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), rebased on Tau Ceti's `TauCeti.HasDensityAt`, its
Lebesgue density theorem `TauCeti.ae_hasDensityAt_indicator` and its
`TauCeti.ApproximatelyContinuousAt`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994,
  Chapter II, §5, Theorem 5.2 (Denjoy), p. 19.
-/

public section

open Filter Metric MeasureTheory Set Topology

namespace TauCeti

section DensityPoint

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α} {s : Set α}
  {x : α}

/-- `s` has **density `0`** at `x` with respect to `μ` (by default the volume):
`TauCeti.HasDensityAt μ s x 0`, for outer measure and centred closed balls. -/
abbrev HasDensityZeroAt (s : Set α) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  HasDensityAt μ s x 0

/-- `x` is a **density point** of `s` with respect to `μ` (by default the volume): the
complement of `s` has density `0` at `x`. -/
def IsDensityPoint (s : Set α) (x : α) (μ : Measure α := by volume_tac) : Prop :=
  HasDensityZeroAt sᶜ x μ

theorem isDensityPoint_iff : IsDensityPoint s x μ ↔ HasDensityAt μ sᶜ x 0 :=
  Iff.rfl

/-- `x` is a density point of `s` iff it lies in the essential exterior of `sᶜ`. -/
theorem isDensityPoint_iff_mem_essentialExterior :
    IsDensityPoint s x μ ↔ x ∈ essentialExterior μ sᶜ :=
  mem_essentialExterior.symm

/-- Density zero passes to subsets up to null sets. -/
theorem HasDensityZeroAt.mono {t : Set α} (h : HasDensityZeroAt t x μ) (hst : s ≤ᵐ[μ] t) :
    HasDensityZeroAt s x μ :=
  mem_essentialExterior.1 (essentialExterior_anti_ae hst (mem_essentialExterior.2 h))

/-- A density point of `s` is a density point of any set containing `s` up to a null set. -/
theorem IsDensityPoint.mono {t : Set α} (h : IsDensityPoint s x μ) (hst : s ≤ᵐ[μ] t) :
    IsDensityPoint t x μ :=
  HasDensityZeroAt.mono h hst.compl

end DensityPoint

section Denjoy

variable {α Y : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
  [PseudoMetricSpace Y] {f : α → Y} {s : Set α}

/-- **Lebesgue's density theorem** for density points: almost every point of a null-measurable
set is a density point of it. -/
theorem _root_.MeasureTheory.NullMeasurableSet.ae_isDensityPoint (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s → IsDensityPoint s x μ := by
  filter_upwards [ae_hasDensityAt_indicator hs.compl] with x hx hxs
  rwa [indicator_of_notMem (not_not.2 hxs)] at hx

/-- A set is null-measurable if almost every point of it is a density point of it. -/
theorem nullMeasurableSet_of_ae_isDensityPoint (h : ∀ᵐ x ∂μ, x ∈ s → IsDensityPoint s x μ) :
    NullMeasurableSet s μ := by
  set G := toMeasurable μ sᶜ
  have hG (x : α) (hx : IsDensityPoint s x μ) : HasDensityAt μ G x 0 :=
    (isDensityPoint_iff.1 hx).toMeasurable
  have hnull : μ (s ∩ G) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h, ae_hasDensityAt_indicator
      (measurableSet_toMeasurable μ sᶜ).nullMeasurableSet] with x hx hd hxG
    rw [indicator_of_mem hxG.2, Pi.one_apply] at hd
    exact zero_ne_one ((hG x (hx hxG.1)).unique hd)
  have hGs : Gᶜ ⊆ s := compl_subset_comm.1 (subset_toMeasurable μ sᶜ)
  have hs : s = Gᶜ ∪ (s ∩ G) := by
    rw [union_comm, ← inter_eq_self_of_subset_right hGs, inter_union_compl]
  rw [hs]
  exact (measurableSet_toMeasurable μ sᶜ).compl.nullMeasurableSet.union (.of_null hnull)

/-- A set is null-measurable iff almost every point of it is a density point of it. -/
theorem nullMeasurableSet_iff_ae_isDensityPoint :
    NullMeasurableSet s μ ↔ ∀ᵐ x ∂μ, x ∈ s → IsDensityPoint s x μ :=
  ⟨NullMeasurableSet.ae_isDensityPoint, nullMeasurableSet_of_ae_isDensityPoint⟩

/-- **Denjoy's theorem, forward half.** An almost everywhere measurable function into a
second-countable metric space is approximately continuous almost everywhere. -/
theorem _root_.AEMeasurable.ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x := by
  have key (g : α → Y) (hg : Measurable g) : ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ g x := by
    have hall : ∀ᵐ x ∂μ, ∀ U ∈ TopologicalSpace.countableBasis Y,
        x ∈ g ⁻¹' U → IsDensityPoint (g ⁻¹' U) x μ :=
      (ae_ball_iff (TopologicalSpace.countable_countableBasis Y)).2 fun U hU ↦
        ((TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet.preimage
          hg).nullMeasurableSet.ae_isDensityPoint
    filter_upwards [hall] with x hx
    refine approximatelyContinuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨U, hU, hxU, hUball⟩ :=
      (TopologicalSpace.isBasis_countableBasis Y).mem_nhds_iff.1 (ball_mem_nhds (g x) hε)
    have hsub : {y | ε ≤ dist (g y) (g x)} ⊆ (g ⁻¹' U)ᶜ := fun y hy hyU ↦
      not_lt.2 hy (mem_ball.1 (hUball hyU))
    exact HasDensityZeroAt.mono (hx U hU hxU) hsub.eventuallySubset
  filter_upwards [key _ hf.measurable_mk, hf.ae_eq_mk] with x hx hfx
  exact hx.congr_ae hf.ae_eq_mk.symm hfx.symm

/-- **Denjoy's theorem, backward half.** A function into a second-countable metric space that is
approximately continuous almost everywhere is almost everywhere measurable. -/
theorem aemeasurable_of_ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (h : ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x) :
    AEMeasurable f μ := by
  refine NullMeasurable.aemeasurable (μ := μ) ?_
  refine measurable_of_isOpen fun U hU ↦ ?_
  -- a measurable set for the completed σ-algebra is a null-measurable set
  have hU' : NullMeasurableSet (f ⁻¹' U) μ :=
    nullMeasurableSet_of_ae_isDensityPoint (h.mono fun x hx hxU ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
      have hsub : (f ⁻¹' U)ᶜ ⊆ {y | ε ≤ dist (f y) (f x)} := fun y hy ↦
        not_lt.1 fun hlt ↦ hy (hball (mem_ball.2 hlt))
      exact HasDensityZeroAt.mono (hx.hasDensityAt hε) hsub.eventuallySubset)
  exact hU'

/-- **Denjoy's theorem** (Bruckner, Chapter II, Theorem 5.2): a function into a second-countable
metric space is almost everywhere measurable iff it is approximately continuous almost
everywhere. -/
theorem aemeasurable_iff_ae_approximatelyContinuousAt [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    AEMeasurable f μ ↔ ∀ᵐ x ∂μ, ApproximatelyContinuousAt μ f x :=
  ⟨AEMeasurable.ae_approximatelyContinuousAt, aemeasurable_of_ae_approximatelyContinuousAt⟩

end Denjoy

end TauCeti
