/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.BoundedOrder.Basic
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.Predictable.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Order.LatticeIntervals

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

For paths, the extension of a càdlàg path on `[⊥, b]` is càdlàg: this is `IsCadlag.IccExtend`, in
`TauCeti/Topology/Order/Cadlag.lean`.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/DoobMeyerClassDL.lean` by Rémy Degenne, declarations
`Filtration.restrictIcc`, `IsStronglyPredictable.restrictIcc`, `IsStronglyPredictable.comp_minIcc`,
and the stopping time part of `ClassDL.classD_restrictIcc`.
-/

public section

open Set

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

namespace Filtration

/-- The restriction of a filtration to the interval `[⊥, b]`: the σ-algebra at time `t ≤ b` is
`ℱ t`. -/
abbrev restrictIcc [Preorder ι] [OrderBot ι] (ℱ : Filtration ι mΩ) (b : ι) :
    Filtration (Icc ⊥ b) mΩ :=
  ℱ.comp (Subtype.val_monotone (· ∈ Icc ⊥ b))

end Filtration

/-- A stopping time of the filtration restricted to `[⊥, b]`, read in `ι`, is a stopping time. It
takes the value `⊤` where the original one does. -/
theorem IsStoppingTime.map_subtypeVal_restrictIcc [SemilatticeInf ι] [OrderBot ι]
    {ℱ : Filtration ι mΩ} {b : ι} {σ : Ω → WithTop (Icc ⊥ b)}
    (hσ : IsStoppingTime (ℱ.restrictIcc b) σ) :
    IsStoppingTime ℱ (fun ω ↦ (σ ω).map Subtype.val) := by
  intro i
  have he : {ω | (σ ω).map Subtype.val ≤ (i : WithTop ι)} =
      {ω | σ ω ≤ ((⟨i ⊓ b, bot_le, inf_le_right⟩ : Icc ⊥ b) : WithTop (Icc ⊥ b))} := by
    ext ω
    cases h : σ ω with
    | top => simp [h]
    | coe x => simp [h, ← Subtype.coe_le_coe, x.property.2]
  have h := hσ ⟨i ⊓ b, bot_le, inf_le_right⟩
  rw [Filtration.measurableSet_comp_iff] at h
  rw [he]
  exact ℱ.mono inf_le_left _ h

section Inclusion

variable [Preorder ι] [OrderBot ι] {ℱ : Filtration ι mΩ}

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
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, by simpa using hA, rfl⟩)
  · by_cases hsb : s ≤ b
    · have he : (fun p : Icc ⊥ b × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' (Ioi s ×ˢ A) =
          Ioi ⟨s, bot_le, hsb⟩ ×ˢ A := by
        ext p
        simp [← Subtype.coe_lt_coe]
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨⟨s, bot_le, hsb⟩, A, by simpa using hA, rfl⟩)
    · have he : (fun p : Icc ⊥ b × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' (Ioi s ×ˢ A) = ∅ := by
        ext p
        simpa using fun h ↦ absurd (h.le.trans p.1.property.2) hsb
      rw [he]
      exact @MeasurableSet.empty _ (ℱ.restrictIcc b).predictable

/-- The restriction of a strongly predictable process to `[⊥, b]` is strongly predictable for the
restricted filtration. -/
theorem IsStronglyPredictable.restrictIcc [TopologicalSpace E] {X : ι → Ω → E}
    (hX : IsStronglyPredictable ℱ X) (b : ι) :
    IsStronglyPredictable (ℱ.restrictIcc b) (fun t : Icc ⊥ b ↦ X t) :=
  -- `IsStronglyPredictable` is by definition strong measurability of the uncurried process, and the
  -- uncurried restriction is by definition `uncurry X` composed with the inclusion.
  StronglyMeasurable.comp_measurable hX (ℱ.measurable_subtypeVal_predictable b)

end Inclusion

section Projection

variable [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι mΩ} {b : ι}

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

/-- A strongly predictable process on `[⊥, b]`, extended by its value at `b` after `b`, is strongly
predictable. -/
theorem IsStronglyPredictable.IccExtend {Y : Icc ⊥ b → Ω → E}
    (hY : IsStronglyPredictable (ℱ.restrictIcc b) Y) :
    IsStronglyPredictable ℱ (Set.IccExtend bot_le Y) :=
  -- `IsStronglyPredictable` is by definition strong measurability of the uncurried process, and the
  -- uncurried extension is by definition `uncurry Y` composed with the projection.
  StronglyMeasurable.comp_measurable hY (ℱ.measurable_projIcc_predictable b)

end Projection

end MeasureTheory
