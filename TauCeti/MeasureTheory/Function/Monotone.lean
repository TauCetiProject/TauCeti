/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Order.Monotone

/-!
# Measurability and almost-everywhere rigidity of partially monotone functions

This file gives measurability criteria for partially monotone functions between linearly ordered
spaces: functions that are monotone on an open interval and constant away from its endpoints (such
as quantile functions), and compositions `x ↦ g (f x)` where `g` is monotone on a set containing the
values of a measurable map `f`.

A function of a real variable, with values in an order-closed partially ordered space, that is
monotone on an open interval and agrees almost everywhere there with a continuous function agrees
with it everywhere on the interval
(`MonotoneOn.eqOn_of_ae_eq`, `AntitoneOn.eqOn_of_ae_eq`): a monotone function has no removable
discontinuities.

For linearly ordered spaces with the order topology and second-countable codomain,
`MonotoneOn.ae_continuousWithinAt` and `AntitoneOn.ae_continuousWithinAt` give almost-everywhere
continuity within a null-measurable set for a function monotone or antitone on that set, whenever
the measure restricted to that set has null singletons.
-/

public section

open MeasureTheory Set

/-- A monotone function on a null-measurable set is continuous within that set almost everywhere
when the restricted measure has null singletons, provided the domain and codomain are linearly
ordered spaces with the order topology and the codomain is second countable. -/
theorem MonotoneOn.ae_continuousWithinAt {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] {s : Set α} {f : α → β} (hf : MonotoneOn f s)
    (ρ : Measure α) [NullSingletonClass (ρ.restrict s)] (hs : NullMeasurableSet s ρ) :
    ∀ᵐ u ∂(ρ.restrict s), ContinuousWithinAt f s u := by
  filter_upwards [ae_restrict_mem₀ hs,
    hf.countable_not_continuousWithinAt.ae_notMem (ρ.restrict s)] with u hu hg
  by_contra hc
  exact hg ⟨hu, hc⟩

/-- An antitone function on a null-measurable set is continuous within that set almost everywhere
when the restricted measure has null singletons, provided the domain and codomain are linearly
ordered spaces with the order topology and the codomain is second countable. -/
theorem AntitoneOn.ae_continuousWithinAt {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] {s : Set α} {f : α → β} (hf : AntitoneOn f s)
    (ρ : Measure α) [NullSingletonClass (ρ.restrict s)] (hs : NullMeasurableSet s ρ) :
    ∀ᵐ u ∂(ρ.restrict s), ContinuousWithinAt f s u :=
  hf.dual_right.ae_continuousWithinAt ρ hs

variable {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [LinearOrder α]
  [OrderTopology α] [SecondCountableTopology α] [TopologicalSpace β] [MeasurableSpace β]
  [OpensMeasurableSpace β] [LinearOrder β] [OrderClosedTopology β]

/-- A function that is monotone on an open interval and equal to a fixed constant strictly
outside the closed interval is measurable. No relation between the endpoints is required, and
the values at the endpoints are arbitrary. -/
theorem MonotoneOn.measurable_of_eq_const {f : β → α} {a b : β} {c : α}
    (hf : MonotoneOn f (Ioo a b)) (hconst : ∀ x, x < a ∨ b < x → f x = c) :
    Measurable f := by
  refine measurable_of_Iic fun x ↦ ?_
  obtain ⟨u, hu, hIoo⟩ := ordConnected_Iic.preimage_monotoneOn (s := Iic x) hf
  have hcover : f ⁻¹' Iic x = (Ioo a b ∩ u) ∪ (f ⁻¹' Iic x ∩ {a, b}) ∪
      ({_y | c ≤ x} ∩ (Iio a ∪ Ioi b)) := by
    rw [← hIoo]
    ext y
    grind [not_lt]
  rw [hcover]
  exact ((ordConnected_Ioo.inter hu).measurableSet.union
    ((toFinite _).subset inter_subset_right).measurableSet).union
    ((MeasurableSet.const _).inter (measurableSet_Iio.union measurableSet_Ioi))

/-- Composing a function that is monotone on `t` with a measurable function taking values in `t`
produces a measurable function. No measurability or order-connectedness assumption on `t` is
needed. -/
theorem MonotoneOn.measurable_comp {γ : Type*} [MeasurableSpace γ] {g : β → α} {t : Set β}
    (hg : MonotoneOn g t) {f : γ → β} (hf : Measurable f) (hft : ∀ x, f x ∈ t) :
    Measurable fun x ↦ g (f x) := by
  refine measurable_of_Iic fun a ↦ ?_
  obtain ⟨u, hu, htu⟩ := ordConnected_Iic.preimage_monotoneOn (s := Iic a) hg
  have hpre : (fun x ↦ g (f x)) ⁻¹' Iic a = f ⁻¹' u := by
    ext x
    have hmem : f x ∈ t ∩ g ⁻¹' Iic a ↔ f x ∈ t ∩ u := by rw [htu]
    simpa [hft x] using hmem
  exact hpre ▸ hf hu.measurableSet

section Real

open MeasureTheory Filter Topology

/-- The set where two functions disagree almost everywhere on `Ioo a b` contains no open
interval inside `Ioo a b`. -/
private theorem not_Ioo_subset_of_ae_eq {γ : Type*} {f g : ℝ → γ} {a b l r : ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) (hlr : l < r) (hsub : Ioo l r ⊆ Ioo a b) :
    ¬ Ioo l r ⊆ {s | ¬ (s ∈ Ioo a b ∧ f s = g s)} := by
  intro hc
  have h0 : volume ({s | f s ≠ g s} ∩ Ioo a b) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioo]
    exact ae_iff.1 h
  have hsub' : Ioo l r ⊆ {s | f s ≠ g s} ∩ Ioo a b :=
    fun s hs ↦ ⟨fun hfg ↦ hc hs ⟨hsub hs, hfg⟩, hsub hs⟩
  have hlr0 : volume (Ioo l r) = 0 := measure_mono_null hsub' h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hlr0
  exact hlr0.not_gt hlr

/-- **A monotone function has no removable discontinuities.** A function of a real variable that
is monotone on an open interval and agrees almost everywhere there with a function continuous on
the interval agrees with it at every point of the interval. -/
theorem MonotoneOn.eqOn_of_ae_eq {γ : Type*} [PartialOrder γ] [TopologicalSpace γ]
    [OrderClosedTopology γ] {f g : ℝ → γ} {a b : ℝ} (hf : MonotoneOn f (Ioo a b))
    (hg : ContinuousOn g (Ioo a b)) (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Ioo a b) := by
  intro r hr
  have hgr : Tendsto g (𝓝 r) (𝓝 (g r)) := (hg.continuousAt (Ioo_mem_nhds hr.1 hr.2)).tendsto
  -- Points of agreement accumulate at `r` from both sides.
  have hright : ∃ᶠ s in 𝓝[>] r, s ∈ Ioo a b ∧ f s = g s := fun hne ↦ by
    obtain ⟨c, hrc, hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hne
    exact not_Ioo_subset_of_ae_eq h (lt_min hrc hr.2)
      (fun s hs ↦ ⟨hr.1.trans hs.1, hs.2.trans_le (min_le_right _ _)⟩)
      fun s hs ↦ hc ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hleft : ∃ᶠ s in 𝓝[<] r, s ∈ Ioo a b ∧ f s = g s := fun hne ↦ by
    obtain ⟨c, hcr, hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hne
    exact not_Ioo_subset_of_ae_eq h (max_lt hcr hr.1)
      (fun s hs ↦ ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans hr.2⟩)
      fun s hs ↦ hc ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩
  refine le_antisymm (isClosed_Ici.mem_of_frequently_of_tendsto
      ((hright.and_eventually self_mem_nhdsWithin).mono fun s ⟨⟨hs, hfg⟩, hrs⟩ ↦ ?_)
      (hgr.mono_left nhdsWithin_le_nhds))
    (isClosed_Iic.mem_of_frequently_of_tendsto
      ((hleft.and_eventually self_mem_nhdsWithin).mono fun s ⟨⟨hs, hfg⟩, hsr⟩ ↦ ?_)
      (hgr.mono_left nhdsWithin_le_nhds))
  · exact hfg ▸ hf hr hs (le_of_lt hrs)
  · exact hfg ▸ hf hs hr (le_of_lt hsr)

/-- **An antitone function has no removable discontinuities.** A function of a real variable that
is antitone on an open interval and agrees almost everywhere there with a function continuous on
the interval agrees with it at every point of the interval. -/
theorem AntitoneOn.eqOn_of_ae_eq {γ : Type*} [PartialOrder γ] [TopologicalSpace γ]
    [OrderClosedTopology γ] {f g : ℝ → γ} {a b : ℝ} (hf : AntitoneOn f (Ioo a b))
    (hg : ContinuousOn g (Ioo a b)) (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Ioo a b) :=
  hf.dual_right.eqOn_of_ae_eq (continuous_toDual.comp_continuousOn hg)
    (h.fun_comp OrderDual.toDual)

end Real
