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
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Borel sections and measurable embeddings of orbit maps

`IsOpenQuotientMap.measurableEmbedding_of_injective` applies to continuous injections
from open quotients of Polish spaces into Hausdorff spaces.
For a Polish group and a continuous orbit map,
`MulAction.measurableEmbedding_ofQuotientStabilizer` gives a measurable embedding
from the quotient by the stabilizer into the ambient Hausdorff space.
Both spaces carry their Borel σ-algebras.

Let a Polish group act on a Hausdorff space. The group is Hausdorff,
and the ambient space can carry any σ-algebra that contains its open sets. A continuous
orbit map admits a Borel section even if the orbit is not closed.
We restrict the orbit map to a Borel set of representatives for the
quotient by the stabilizer and invert this measurable embedding.
The group topology makes the quotient map open. Continuity of the orbit
map alone need not give a Borel orbit.
-/

public section

open Set Topology MulAction

/-- A continuous injection from an open quotient of a Polish space into a Hausdorff
space is a measurable embedding for the Borel measurable spaces. -/
theorem IsOpenQuotientMap.measurableEmbedding_of_injective
    {E Z X : Type*} [TopologicalSpace E] [PolishSpace E] [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {q : E → Z} (hq : IsOpenQuotientMap q)
    {f : Z → X} (hf : Continuous f) (hi : Function.Injective f) : MeasurableEmbedding f := by
  have := T2Space.of_injective_continuous hi hf
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, hri⟩ := hq.exists_measurable_rightInverse
  refine ⟨hi, hf.measurable, ?_⟩
  intro B hB
  let T := {e : E | r (q e) = e}
  have hT : MeasurableSet T :=
    measurableSet_eq_fun (hr.comp hq.continuous.measurable) measurable_id
  have he : f '' B = (f ∘ q) '' (q ⁻¹' B ∩ T) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨r a, ⟨show q (r a) ∈ B from (hri a).symm ▸ ha, congrArg r (hri a)⟩, congrArg f (hri a)⟩
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      exact ⟨q e, he, rfl⟩
  rw [he]
  apply ((hq.continuous.measurable hB).inter hT).image_of_continuousOn_injOn
    (hf.comp hq.continuous).continuousOn
  intro a ha b hb hab
  exact (show r (q a) = a from ha.2).symm.trans ((congrArg r (hi hab)).trans hb.2)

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
