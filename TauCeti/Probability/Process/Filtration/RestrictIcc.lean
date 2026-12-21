/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Interval.Set.Bot
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.Predictable.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.Basic

/-!
# Restriction of a filtration to an interval `[⊥, b]`

For a filtration `ℱ` on a time set `ι` with a least element and `b : ι`, the filtration
`MeasureTheory.Filtration.restrictIcc ℱ b` is indexed by `Set.Icc ⊥ b`, with the σ-algebra `ℱ t` at
time `t`. The interval has a last time, so that results which need one, such as the Doob–Meyer
decomposition of a submartingale of class D, apply to the restricted processes.

The file has the dictionary between processes on `[⊥, b]` and processes on `ι`. A process on `ι` is
restricted along the inclusion `Set.Icc ⊥ b → ι`. A process `Y` on `[⊥, b]` is extended to `ι` by
`Set.IccExtend bot_le Y`, which is `Y` read at `min b t`: after `b` it keeps the value `Y b`.

* The restricted filtration satisfies the usual conditions when `ℱ` does. Completeness passes to
  every sampled filtration (`MeasureTheory.Filtration.isComplete_comp`), and right continuity to the
  restriction of `ℱ` to any order-connected set of times
  (`MeasureTheory.Filtration.isRightContinuous_comp_subtypeVal`).
* A stopping time of the restricted filtration is a stopping time of `ℱ`
  (`MeasureTheory.IsStoppingTime.map_subtypeVal_restrictIcc`).
* The restriction of a strongly predictable process is strongly predictable
  (`MeasureTheory.IsStronglyPredictable.restrictIcc`), and so is the extension of a strongly
  predictable process on `[⊥, b]` (`MeasureTheory.IsStronglyPredictable.IccExtend`).

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/DoobMeyerClassDL.lean` by Rémy Degenne, declarations
`Filtration.restrictIcc` and its two instances, `IsStronglyPredictable.restrictIcc`,
`IsStronglyPredictable.comp_minIcc`, and the stopping time part of `ClassDL.classD_restrictIcc`.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

namespace Filtration

/-- The restriction of a right-continuous filtration to an order-connected set of times is
right-continuous. -/
instance isRightContinuous_comp_subtypeVal [LinearOrder ι] (ℱ : Filtration ι mΩ)
    [ℱ.IsRightContinuous] {s : Set ι} [s.OrdConnected] (hs : Monotone (Subtype.val : s → ι)) :
    (ℱ.comp hs).IsRightContinuous := by
  let := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  refine ⟨fun t ↦ ?_⟩
  by_cases hne : (𝓝[>] t).NeBot
  · -- some `u ∈ s` is after `t`, and `t` is not isolated on the right in `ι` either
    obtain ⟨u, hu⟩ : (Ioi t).Nonempty := hne.nonempty_of_mem self_mem_nhdsWithin
    have hne' : (𝓝[>] (t : ι)).NeBot :=
      (continuous_subtypeVal.continuousWithinAt.tendsto_nhdsWithin
        (s := Ioi t) (t := Ioi (t : ι)) fun _ h ↦ Subtype.coe_lt_coe.2 h).neBot
    have hrc : ℱ (t : ι) = ⨅ j > (t : ι), ℱ j :=
      (congrArg (· (t : ι)) (IsRightContinuous.eq (𝓕 := ℱ))).symm.trans
        (rightCont_eq_of_neBot_nhdsGT ℱ (t : ι))
    rw [rightCont_eq_of_neBot_nhdsGT, comp_apply, hrc]
    refine le_iInf₂ fun j hj ↦ ?_
    -- `min j u` is in `s`, after `t`
    have hmem : min j u ∈ s := Set.OrdConnected.out ‹_› t.property u.property
      ⟨le_min hj.le (Subtype.coe_le_coe.2 hu.le), min_le_right _ _⟩
    refine iInf₂_le_of_le ⟨min j u, hmem⟩ (Subtype.coe_lt_coe.1 (lt_min hj hu)) ?_
    exact (comp_apply ..).le.trans (ℱ.mono (min_le_left _ _))
  · rw [rightCont_eq_of_nhdsGT_eq_bot _ (not_neBot.1 hne)]

/-- The restriction of a filtration to the interval `[⊥, b]`: the σ-algebra at time `t ≤ b` is
`ℱ t`. -/
abbrev restrictIcc [Preorder ι] [OrderBot ι] (ℱ : Filtration ι mΩ) (b : ι) :
    Filtration (Icc ⊥ b) mΩ :=
  ℱ.comp (Subtype.val_monotone (· ∈ Icc ⊥ b))

end Filtration

/-- A stopping time of the filtration restricted to `[⊥, b]`, read in `ι`, is a stopping time. It
takes the value `⊤` where the original one does. -/
theorem IsStoppingTime.map_subtypeVal_restrictIcc [LinearOrder ι] [OrderBot ι]
    {ℱ : Filtration ι mΩ} {b : ι} {σ : Ω → WithTop (Icc ⊥ b)}
    (hσ : IsStoppingTime (ℱ.restrictIcc b) σ) :
    IsStoppingTime ℱ (fun ω ↦ (σ ω).map Subtype.val) := by
  intro i
  have he : {ω | (σ ω).map Subtype.val ≤ (i : WithTop ι)} =
      {ω | σ ω ≤ ((⟨min i b, bot_le, min_le_right i b⟩ : Icc ⊥ b) : WithTop (Icc ⊥ b))} := by
    ext ω
    cases h : σ ω with
    | top => simp [h]
    | coe x => simp [h, ← Subtype.coe_le_coe, x.property.2]
  have h := hσ ⟨min i b, bot_le, min_le_right i b⟩
  rw [Filtration.measurableSet_comp_iff] at h
  rw [he]
  exact ℱ.mono (min_le_left i b) _ h

section Predictable

variable [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι mΩ} {b : ι}

/-- The inclusion of `[⊥, b] × Ω` in `ι × Ω` is measurable for the predictable σ-algebras. -/
theorem Filtration.measurable_subtypeVal_predictable (ℱ : Filtration ι mΩ) (b : ι) :
    Measurable[(ℱ.restrictIcc b).predictable, ℱ.predictable]
      (fun p : Icc ⊥ b × Ω ↦ ((p.1 : ι), p.2)) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun s A hA ↦ ?_) <;>
    rw [MeasurableSpace.map_def]
  · have he : (fun p : Icc ⊥ b × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ A := by
      ext p
      simp only [mem_preimage, mem_prod, mem_singleton_iff, Subtype.ext_iff, Icc.coe_bot]
    rw [he]
    exact measurableSet_predictable_singleton_bot_prod (by simpa using hA)
  · by_cases hsb : s ≤ b
    · have he : (fun p : Icc ⊥ b × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' (Ioi s ×ˢ A) =
          Ioi ⟨s, bot_le, hsb⟩ ×ˢ A := by
        ext p
        simp [← Subtype.coe_lt_coe]
      rw [he]
      exact measurableSet_predictable_Ioi_prod (by simpa using hA)
    · have he : (fun p : Icc ⊥ b × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' (Ioi s ×ˢ A) = ∅ := by
        ext p
        simpa using fun h ↦ absurd (h.le.trans p.1.property.2) hsb
      rw [he]
      exact @MeasurableSet.empty _ (ℱ.restrictIcc b).predictable

/-- The projection of `ι × Ω` onto `[⊥, b] × Ω`, which reads times after `b` at `b`, is measurable
for the predictable σ-algebras. -/
theorem Filtration.measurable_projIcc_predictable (ℱ : Filtration ι mΩ) (b : ι) :
    Measurable[ℱ.predictable, (ℱ.restrictIcc b).predictable]
      (fun p : ι × Ω ↦ (projIcc ⊥ b bot_le p.1, p.2)) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun s A hA ↦ ?_) <;>
    rw [MeasurableSpace.map_def]
  · replace hA : MeasurableSet[ℱ ⊥] A := by simpa using hA
    obtain rfl | hb := eq_or_ne b ⊥
    · have he : (fun p : ι × Ω ↦ (projIcc ⊥ ⊥ bot_le p.1, p.2)) ⁻¹' ({⊥} ×ˢ A) = univ ×ˢ A := by
        ext p
        simp [Subtype.ext_iff, coe_projIcc]
      rw [he]
      exact measurableSet_predictable_univ_prod hA
    · have he : (fun p : ι × Ω ↦ (projIcc ⊥ b bot_le p.1, p.2)) ⁻¹' ({⊥} ×ˢ A) = {⊥} ×ˢ A := by
        ext p
        simp [Subtype.ext_iff, coe_projIcc, hb]
      rw [he]
      exact measurableSet_predictable_singleton_bot_prod hA
  · replace hA : MeasurableSet[ℱ s] A := by simpa using hA
    have he : (fun p : ι × Ω ↦ (projIcc ⊥ b bot_le p.1, p.2)) ⁻¹' (Ioi s ×ˢ A) =
        if (s : ι) < b then Ioi (s : ι) ×ˢ A else ∅ := by
      ext p
      split_ifs with hsb <;> simp [← Subtype.coe_lt_coe, coe_projIcc, hsb]
    rw [he]
    split_ifs
    · exact measurableSet_predictable_Ioi_prod hA
    · exact @MeasurableSet.empty _ ℱ.predictable

variable [TopologicalSpace E]

/-- The restriction of a strongly predictable process to `[⊥, b]` is strongly predictable for the
restricted filtration. -/
theorem IsStronglyPredictable.restrictIcc {X : ι → Ω → E} (hX : IsStronglyPredictable ℱ X) (b : ι) :
    IsStronglyPredictable (ℱ.restrictIcc b) (fun t : Icc ⊥ b ↦ X t) :=
  StronglyMeasurable.comp_measurable hX (ℱ.measurable_subtypeVal_predictable b)

/-- A strongly predictable process on `[⊥, b]`, extended by its value at `b` after `b`, is strongly
predictable. -/
theorem IsStronglyPredictable.IccExtend {Y : Icc ⊥ b → Ω → E}
    (hY : IsStronglyPredictable (ℱ.restrictIcc b) Y) :
    IsStronglyPredictable ℱ (Set.IccExtend bot_le Y) :=
  StronglyMeasurable.comp_measurable hY (ℱ.measurable_projIcc_predictable b)

/-- A strongly predictable process frozen at a fixed date `w`, `t ↦ X (min w t)`, is strongly
predictable. -/
theorem IsStronglyPredictable.const_min {X : ι → Ω → E} (hX : IsStronglyPredictable ℱ X) (w : ι) :
    IsStronglyPredictable ℱ (fun t ↦ X (min w t)) := by
  convert (hX.restrictIcc w).IccExtend using 2 with t
  simp [Set.IccExtend_apply]

end Predictable

end MeasureTheory
