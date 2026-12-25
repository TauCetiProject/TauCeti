/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.ClassD

import TauCeti.Data.Set.FiniteExhaustion
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.DoobMeyer.Grid.Cadlag
import TauCeti.Probability.Martingale.DoobMeyer.RestrictIcc
import TauCeti.Probability.Martingale.RestrictIcc
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# Submartingales of class DL as martingales plus nondecreasing processes

Assume the usual conditions. This file proves that a real submartingale `S` of class DL with càdlàg
paths is the sum `S = M + A` of a martingale `M` with càdlàg paths and of an adapted process `A`
with càdlàg nondecreasing paths and `A ⊥ = 0`. Since `A = S - M` is then adapted with càdlàg paths,
the statement is about `M` only: `M ⊥ = S ⊥`, and all paths of `S - M` are nondecreasing.

This decomposition exhibits `S` as a martingale plus an adapted process of finite variation. It is
not unique in general. The Doob–Meyer theorem asserts in addition that `A` can be chosen
predictable, and then the decomposition is unique up to indistinguishability; predictability is not
addressed here.

## Main results

* `TauCeti.IsClassDL.exists_isCadlag_martingale_monotone_sub`: the decomposition, on a time set
  with a first time, and possibly without last time.

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [ℱ.IsComplete P] {S : ι → Ω → ℝ}

/-- The decomposition on a time set with a last time. -/
private theorem IsClassD.exists_isCadlag_martingale_monotone_sub [BoundedOrder ι]
    (hSD : IsClassD S ℱ P) (hS : Submartingale S ℱ P) (hSc : ∀ ω, IsCadlag (S · ω)) :
    ∃ M : ι → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧ M ⊥ = S ⊥ ∧
      ∀ ω, Monotone fun t ↦ S t ω - M t ω := by
  classical
  obtain ⟨D, hDc, hD, hDi⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  obtain ⟨g, N, hg, hg0, hgN, hgD⟩ :=
    hDc.exists_monotone_grid_exhaustion_of_subset_Icc bot_le fun t _ ↦ ⟨bot_le, le_top⟩
  obtain ⟨M, -, hM, hMc, hM0, hMS, -⟩ :=
    hSD.exists_isCadlag_martingale_ae_tendsto_gridPredictablePart hS
      (.of_forall fun ω ↦ (hSc ω).isRightContinuous) hg hg0 hgN hD hDi
      fun t ht ↦ eventually_atTop.2 (hgD t ht)
  -- replace `M` by `S` on the null set of the sample points at which it does not have the property
  let G : Set Ω := {ω | M ⊥ ω = S ⊥ ω ∧ Monotone fun t ↦ S t ω - M t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hM0.and hMS
  have hGm (t : ι) : MeasurableSet[ℱ t] G :=
    (Filtration.IsComplete.measurableSet_of_null (μ := P) (mem_ae_iff.1 hG) t).of_compl
  refine ⟨fun t ↦ G.piecewise (M t) (S t), hM.congr (fun t ↦ ?_) fun t ↦ ?_, fun ω ↦ ?_, ?_,
    fun ω ↦ ?_⟩
  · exact (hM.stronglyAdapted t).piecewise (hGm t) (hS.stronglyAdapted t)
  · filter_upwards [hG] with ω hω using (piecewise_eq_of_mem _ _ _ hω).symm
  · by_cases hω : ω ∈ G <;> simp [hω, hMc ω, hSc ω]
  · ext ω
    by_cases hω : ω ∈ G
    · simpa [hω] using hω.1
    · simp [hω]
  · by_cases hω : ω ∈ G
    · simpa [hω] using hω.2
    · simp [hω, monotone_const]

/-- **A submartingale of class DL is a martingale plus a nondecreasing process.** Assume the usual
conditions, and let `S` be a submartingale of class DL with càdlàg paths. There is a martingale `M`
with càdlàg paths and `M ⊥ = S ⊥` such that all paths of `S - M` are nondecreasing.

The adapted càdlàg process `S - M` is not claimed to be predictable, and `M` is not unique in
general. -/
theorem IsClassDL.exists_isCadlag_martingale_monotone_sub [OrderBot ι] (hSD : IsClassDL S ℱ P)
    (hS : Submartingale S ℱ P) (hSc : ∀ ω, IsCadlag (S · ω)) :
    ∃ M : ι → Ω → ℝ, Martingale M ℱ P ∧ (∀ ω, IsCadlag (M · ω)) ∧ M ⊥ = S ⊥ ∧
      ∀ ω, Monotone fun t ↦ S t ω - M t ω := by
  refine exists_martingale_monotone_sub_iff_forall_restrictIcc.2 fun b ↦ ?_
  have hmono : Monotone (Subtype.val : Icc ⊥ b → ι) := Subtype.val_monotone _
  simpa using (hSD.isClassD_restrictIcc b).exists_isCadlag_martingale_monotone_sub (hS.comp hmono)
    fun ω ↦ (hSc ω).comp_monotone hmono continuous_subtypeVal

end TauCeti
