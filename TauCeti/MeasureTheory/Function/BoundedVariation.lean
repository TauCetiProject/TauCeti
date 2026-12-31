/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Measurability of path variation

The total variation on a countable set of a family of strongly measurable functions is measurable
(`Set.Countable.measurable_eVariationOn`). For paths that are right-continuous on a set `s`
of a second-countable order, the variation on `s` is the variation on a countable subset of `s`,
which does not depend on the path, so it is measurable too
(`TauCeti.measurable_eVariationOn_of_isRightContinuousOn`). It is almost everywhere measurable when
these hypotheses hold almost everywhere
(`TauCeti.aemeasurable_eVariationOn_of_ae_isRightContinuousOn`).

Only the values at the times of `s` need to be strongly measurable. Hence the variation of a
strongly adapted right-continuous process up to a time is known at that time. The variation may be
infinite, so the event that a path has bounded variation is measurable. The values lie in an
arbitrary pseudo-emetric space: strong measurability of the values replaces separability of the
space.

## Provenance

The statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/VariationProcess.lean` by Yongxi Lin, declarations
`measurable_eVariationOn_of_countable` and `measurable_eVariationOn_of_continuousWithinAt_Ioi`,
which rest on `BrownianMotion/Auxiliary/EVariationOn.lean` by the same author. No code was copied.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Ω α E : Type*} [MeasurableSpace Ω] [LinearOrder α] [PseudoEMetricSpace E]
  {X : α → Ω → E} {s : Set α}

/-- The variation of a random path on a countable set is measurable when the values of the path at
the points of that set are strongly measurable. -/
theorem _root_.Set.Countable.measurable_eVariationOn (hs : s.Countable)
    (hX : ∀ t ∈ s, StronglyMeasurable (X t)) :
    Measurable fun ω ↦ eVariationOn (X · ω) s := by
  have : Countable s := hs.to_subtype
  -- A subdivision has finitely many points, so there are countably many of them.
  simp only [eVariationOn.eq_iSup_fin]
  exact .iSup fun n ↦ .iSup fun v ↦ Finset.measurable_sum _ fun i _ ↦
    ((hX _ (v.val i.succ).property).edist (hX _ (v.val i.castSucc).property)).measurable

/-- The variation on `s` of a random path that is right-continuous on `s` is measurable when the
values of the path at the points of `s` are strongly measurable. -/
theorem measurable_eVariationOn_of_isRightContinuousOn [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] (hX : ∀ t ∈ s, StronglyMeasurable (X t))
    (hc : ∀ ω, IsRightContinuousOn (X · ω) s) :
    Measurable fun ω ↦ eVariationOn (X · ω) s := by
  obtain ⟨d, hds, hdc, hd⟩ := Set.exists_countable_eVariationOn_eq (M := E) s
  simpa only [hd _ (hc _)] using
    hdc.measurable_eVariationOn fun t ht ↦ hX t (hds ht)

/-- The variation on `s` of a random path that is almost surely right-continuous on `s` is almost
everywhere measurable when the values of the path at the points of `s` are almost everywhere
strongly measurable. -/
theorem aemeasurable_eVariationOn_of_ae_isRightContinuousOn {μ : Measure Ω} [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] (hX : ∀ t ∈ s, AEStronglyMeasurable (X t) μ)
    (hc : ∀ᵐ ω ∂μ, IsRightContinuousOn (X · ω) s) :
    AEMeasurable (fun ω ↦ eVariationOn (X · ω) s) μ := by
  classical
  obtain ⟨d, hds, hdc, hd⟩ := Set.exists_countable_eVariationOn_eq (M := E) s
  -- Replace the values at the countably many times of `d` by strongly measurable versions.
  let Y (t : α) : Ω → E := if h : t ∈ s then (hX t h).mk (X t) else X t
  have hY (t : α) (ht : t ∈ d) : Y t = (hX t (hds ht)).mk (X t) := dite_eq_left (hds ht)
  refine ⟨fun ω ↦ eVariationOn (Y · ω) d, hdc.measurable_eVariationOn fun t ht ↦ ?_, ?_⟩
  · rw [hY t ht]
    exact (hX t (hds ht)).stronglyMeasurable_mk
  · filter_upwards [hc, (ae_ball_iff hdc).2 fun t ht ↦ (hX t (hds ht)).ae_eq_mk] with ω hω hXY
    rw [← hd _ hω]
    exact eVariationOn.eq_of_eqOn fun t ht ↦ by simp only [hY t ht, hXY t ht]

end TauCeti
