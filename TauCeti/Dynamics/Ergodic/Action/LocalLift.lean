/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Lindelof

/-!
# Support and recurrence in the domain of a map

A lift is essential if each of its neighborhoods in the set has an image of positive
measure. Almost every fiber consists entirely of essential lifts. The proof uses the
countable intersection property of the pullback of the almost everywhere filter.

For a conservative transformation, returns to the images of a countable basis lift to
returns near every point of almost every fiber. This permits the study of recurrence
in a closed subset of a group before projection to a homogeneous space.

See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace X]
  (π : G → X) (ν : Measure X) (M : Set G)

/-- Points of the set that are visible in every neighborhood under projection. -/
def essentialLifts : Set G :=
  {a ∈ M | ∀ V ∈ 𝓝 a, ν (π '' (M ∩ V)) ≠ 0}

variable [HereditarilyLindelofSpace G]

/-- In almost every fiber, every point of the set is an essential lift. -/
theorem ae_mem_essentialLifts :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ essentialLifts π ν M := by
  let B := M \ essentialLifts π ν M
  have h : Bᶜ ∈ comap π (ae ν) := by
    apply (HereditarilyLindelofSpace.isLindelof B).compl_mem_sets_of_nhdsWithin
    rintro x ⟨hx, hn⟩
    have h : ¬ ∀ V ∈ 𝓝 x, ν (π '' (M ∩ V)) ≠ 0 := fun h ↦ hn ⟨hx, h⟩
    push Not at h
    obtain ⟨V, hV, hzero⟩ := h
    have hM : M ∈ 𝓝[B] x := mem_of_superset self_mem_nhdsWithin sdiff_subset
    refine ⟨M ∩ V, inter_mem hM (mem_nhdsWithin_of_mem_nhds hV), ?_⟩
    exact ⟨(π '' (M ∩ V))ᶜ, compl_mem_ae_iff.mpr hzero, fun a ha hb ↦ ha ⟨a, hb, rfl⟩⟩
  obtain ⟨S, hS, hs⟩ := h
  filter_upwards [hS] with x hx a ha he
  exact by_contra fun hn ↦ hs (show π a ∈ S from he.symm ▸ hx) ⟨ha, hn⟩

/-- A positive projected set has an essential lift. -/
theorem essentialLifts_nonempty (h : ν (π '' M) ≠ 0) :
    (essentialLifts π ν M).Nonempty := by
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := (frequently_ae_iff.mpr h).and_eventually
    (ae_mem_essentialLifts π ν M) |>.exists
  exact ⟨a, he _ ha rfl⟩

omit [HereditarilyLindelofSpace G] in
/-- A closed property of almost every lifted fiber holds at every
essential lift. -/
theorem mem_of_ae_of_mem_essentialLifts {S : Set G} (hs : IsClosed S)
    (he : ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ S)
    {a : G} (ha : a ∈ essentialLifts π ν M) : a ∈ S := by
  by_contra hn
  apply ha.2 Sᶜ (hs.isOpen_compl.mem_nhds hn)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [he] with x hx
  rintro ⟨b, ⟨hb, hbs⟩, hbx⟩
  exact hbs (hx b hb hbx)

variable {π M ν}

omit [HereditarilyLindelofSpace G] in
/-- A continuous image of a σ-compact set in a Hausdorff space is measurable
if all open sets are measurable. -/
theorem _root_.IsSigmaCompact.measurableSet_image [TopologicalSpace X] [T2Space X]
    [OpensMeasurableSpace X] (hM : IsSigmaCompact M) (hπ : ContinuousOn π M) :
    MeasurableSet (π '' M) := by
  obtain ⟨K, hK, hk⟩ := hM.image_of_continuousOn hπ
  rw [← hk]
  exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet

omit [HereditarilyLindelofSpace G] in
/-- Almost every fiber returns to the set arbitrarily close to each of
its original lifts. The return times tend to infinity. -/
theorem Conservative.ae_exists_lift_return [SecondCountableTopology G]
    (hπ : ∀ V, IsOpen V → NullMeasurableSet (π '' (M ∩ V)) ν)
    {T : X → X} (hT : Conservative T ν) :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x →
      ∃ (n : ℕ → ℕ) (b : ℕ → G), Tendsto n atTop atTop ∧ Tendsto b atTop (𝓝 a) ∧
        ∀ i, b i ∈ M ∧ π (b i) = T^[n i] x := by
  have h : ∀ᵐ x ∂ν, ∀ W ∈ countableBasis G,
      x ∈ π '' (M ∩ W) → ∃ᶠ n in atTop, T^[n] x ∈ π '' (M ∩ W) := by
    rw [ae_ball_iff (countable_countableBasis G)]
    exact fun W hW ↦ hT.ae_mem_imp_frequently_image_mem
      (hπ W (isOpen_of_mem_countableBasis hW))
  filter_upwards [h] with x hx a ha he
  obtain ⟨V, hv⟩ := (𝓝 a).exists_antitone_basis
  have step (i : ℕ) : ∃ n b, i ≤ n ∧ b ∈ V i ∧ b ∈ M ∧ π b = T^[n] x := by
    obtain ⟨W, hW, haw, hwv⟩ := (isBasis_countableBasis G).mem_nhds_iff.mp (hv.mem i)
    obtain ⟨n, hn, b, ⟨hb, hbw⟩, hbe⟩ :=
      frequently_atTop.mp (hx W hW ⟨a, ⟨ha, haw⟩, he⟩) i
    exact ⟨n, b, hn, hwv hbw, hb, hbe⟩
  choose n b hn hb hm using step
  exact ⟨n, b, tendsto_atTop_mono hn tendsto_id, hv.tendsto hb, hm⟩

end MeasureTheory
