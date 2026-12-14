/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Borel sections of orbit maps

For a locally compact second countable group with a continuous orbit map,
the orbit admits a Borel section even if it is not closed. We factor
through the quotient by the stabilizer before choosing representatives.
-/

public section

open Set Topology

namespace MulAction

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X]

/-- There is a measurable function from the full space to the group that
chooses a representative at each point of the specified orbit. -/
theorem exists_measurable_orbit_section (y : X) (hc : Continuous (fun g : G ↦ g • y)) :
    ∃ σ : X → G, Measurable σ ∧ ∀ x ∈ orbit G y, σ x • y = x := by
  let S := stabilizer G y
  have hS : IsClosed (S : Set G) :=
    isClosed_eq hc continuous_const
  let _ : MeasurableSpace (G ⧸ S) := borel _
  have : BorelSpace (G ⧸ S) := ⟨rfl⟩
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (G ⧸ S)
  have hq : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ S) :=
    QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨r, hr, hri⟩ := hq.exists_measurable_rightInverse
  have hf : Continuous (ofQuotientStabilizer G y) :=
    hq.continuous_comp_iff.mp hc
  have he := hf.measurableEmbedding (injective_ofQuotientStabilizer G y)
  refine ⟨r ∘ he.invFun, hr.comp he.measurable_invFun, ?_⟩
  rintro _ ⟨g, rfl⟩
  let c := QuotientGroup.mk (s := S) g
  change ofQuotientStabilizer G y (QuotientGroup.mk (r (he.invFun
    (ofQuotientStabilizer G y c)))) = ofQuotientStabilizer G y c
  rw [he.leftInverse_invFun, hri]

end MulAction
