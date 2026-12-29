/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Borel sections and measurable embeddings of orbit maps

For a Polish group and a continuous orbit map,
`MulAction.measurableEmbedding_ofQuotientStabilizer` gives a measurable embedding
from the quotient by the stabilizer into the ambient Hausdorff space.
Both spaces carry their Borel σ-algebras.

Let a Polish group act on a Hausdorff space. The group is Hausdorff,
and the ambient space can carry any σ-algebra that contains its open sets. A continuous
orbit map admits a Borel section even if the orbit is not closed.
To obtain the section, invert the measurable embedding of the stabilizer quotient
on the orbit. Then apply a Borel section of the quotient map.
The group topology makes the quotient map open. Continuity of the orbit
map alone need not give a Borel orbit.

A σ-finite Borel measure carried by this orbit is inner regular. The section
lifts the measure to the Polish group. The continuous orbit map transfers
compact approximation on sets of finite measure back to the original space.
Sigma-finiteness then gives inner regularity on all measurable sets.
-/

public section

open Set Topology MulAction

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X]

variable {y : X} [MeasurableSpace (G ⧸ stabilizer G y)]
  [BorelSpace (G ⧸ stabilizer G y)]

/-- If the orbit map at `y` is continuous, the map from the quotient by the stabilizer
of `y` to the ambient space is a measurable embedding. -/
theorem measurableEmbedding_ofQuotientStabilizer (hc : Continuous (fun g : G ↦ g • y)) :
    MeasurableEmbedding (ofQuotientStabilizer G y) := by
  exact (QuotientGroup.isOpenQuotientMap_mk (N := stabilizer G y)).measurableEmbedding_of_injective
    (TauCeti.continuous_ofQuotientStabilizer G y hc) (injective_ofQuotientStabilizer G y)

end MulAction

namespace TauCeti

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]

/-- There is a measurable function from the full space to the group that
chooses a representative at each point of the specified orbit. -/
theorem exists_measurable_orbit_section (y : X) (hc : Continuous (fun g : G ↦ g • y)) :
    ∃ σ : X → G, Measurable σ ∧ ∀ x ∈ orbit G y, σ x • y = x := by
  suffices ∃ σ : X → G, @Measurable X G (borel X) _ σ ∧ ∀ x ∈ orbit G y, σ x • y = x by
    obtain ⟨σ, hσ, h⟩ := this
    exact ⟨σ, hσ.mono OpensMeasurableSpace.borel_le le_rfl, h⟩
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hS : IsClosed (stabilizer G y : Set G) := isClosed_stabilizer hc
  let _ : MeasurableSpace (G ⧸ stabilizer G y) := borel _
  have : BorelSpace (G ⧸ stabilizer G y) := ⟨rfl⟩
  let q : G → G ⧸ stabilizer G y := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨r, hr, hri⟩ := hq.exists_measurable_rightInverse
  have hf := measurableEmbedding_ofQuotientStabilizer hc
  refine ⟨r ∘ hf.invFun, hr.comp hf.measurable_invFun, ?_⟩
  rintro _ ⟨g, rfl⟩
  have he : hf.invFun (g • y) = q g := by
    simpa only [q, ofQuotientStabilizer_mk] using hf.leftInverse_invFun (q g)
  rw [Function.comp_apply, he]
  simpa only [q, ofQuotientStabilizer_mk] using
    congrArg (ofQuotientStabilizer G y) (hri (q g))

end TauCeti

open MeasureTheory

/-- A σ-finite Borel measure on a Hausdorff space is inner regular if a conull
orbit of a Polish group has a continuous orbit map. -/
theorem Continuous.innerRegular_of_measure_compl_orbit_eq_zero {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] {x : X} {μ : Measure X} [SigmaFinite μ]
    (hc : Continuous (fun g : G ↦ g • x)) (ho : μ (orbit G x)ᶜ = 0) :
    μ.InnerRegular := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨σ, hσ, he⟩ := TauCeti.exists_measurable_orbit_section G x hc
  have ha : ∀ᵐ y ∂μ, y ∈ orbit G x := mem_ae_iff.mpr ho
  have heq : ((fun g : G ↦ g • x) ∘ σ) =ᵐ[μ] id :=
    ha.mono fun y hy ↦ he y hy
  have hm : (μ.map σ).map (fun g : G ↦ g • x) = μ := by
    rw [Measure.map_map hc.measurable hσ, Measure.map_congr heq, Measure.map_id]
  have : μ.InnerRegularCompactLTTop := by
    rw [← hm]
    exact Measure.InnerRegularCompactLTTop.map_of_continuous hc
  infer_instance
