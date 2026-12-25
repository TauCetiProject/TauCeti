/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Topology.Category.TopCat.Opens

/-!
# Open subsets of a charted space

An open subset `W` of a charted space `X` is a charted space
(`TopologicalSpace.Opens.instChartedSpace`). Viewed as an object `(Opens.toTopCat X).obj W` of
`TopCat`, as in the Mayer–Vietoris sequences indexed by `Opens X`, it is a charted space by the
same atlas (`TopologicalSpace.Opens.instChartedSpaceToTopCatObj`).

The same atlas is available on the subtype of a set `U` with a proof `hU : IsOpen U`, as
`IsOpen.chartedSpace H hU`. This is for sets given by an expression, such as the complement of a
finite set, whose subtype is not syntactically the type of an element of `Opens X`. It is not an
instance because openness is not a class.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

/-- An open subset of a charted space, viewed as an object of `TopCat`, is a charted space. -/
instance instChartedSpaceToTopCatObj {H : Type*} [TopologicalSpace H] {X : TopCat.{u}}
    [ChartedSpace H X] (W : Opens X) : ChartedSpace H ((toTopCat X).obj W) :=
  TopologicalSpace.Opens.instChartedSpace (H := H) (M := X) W

end TopologicalSpace.Opens

namespace IsOpen

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {U : Set X}

-- The proofs below use that the type of points of `⟨U, hU⟩ : Opens X` unfolds to the subtype `↥U`.
-- The statements mention only `↥U`, so their users do not need this.

variable (H) in
/-- The atlas on an open subset `U` whose charts are the restrictions of the preferred charts of
`X` at the points of `U`. -/
@[instance_reducible]
def chartedSpace (hU : IsOpen U) : ChartedSpace H ↥U :=
  inferInstanceAs (ChartedSpace H (⟨U, hU⟩ : TopologicalSpace.Opens X))

/-- The preferred chart at a point of an open subset is the inclusion followed by the preferred
chart of the ambient space there. -/
theorem chartedSpace_chartAt (hU : IsOpen U) (q : ↥U) :
    letI := hU.chartedSpace H
    haveI : Nonempty ↥U := ⟨q⟩
    chartAt H q = (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      (chartAt H (q : X)) :=
  TopologicalSpace.Opens.chartAt_eq (s := ⟨U, hU⟩)

/-- The preferred charts of an open subset have the same values as those of the ambient space. -/
@[simp]
theorem chartedSpace_chartAt_apply (hU : IsOpen U) (q y : ↥U) :
    letI := hU.chartedSpace H
    chartAt H q y = chartAt H (q : X) y := by
  simp [chartedSpace_chartAt]

/-- The atlas of an open subset consists of its preferred charts. -/
theorem mem_atlas_chartedSpace_iff (hU : IsOpen U) {e : OpenPartialHomeomorph ↥U H} :
    letI := hU.chartedSpace H
    e ∈ atlas H ↥U ↔ ∃ q : ↥U, e = chartAt H q :=
  Set.mem_iUnion

/-- If the transition maps of `X` lie in a groupoid that is closed under restriction, then so do
those of an open subset. -/
theorem hasGroupoid_chartedSpace (hU : IsOpen U) (G : StructureGroupoid H)
    [ClosedUnderRestriction G] [HasGroupoid X G] :
    letI := hU.chartedSpace H
    HasGroupoid ↥U G :=
  inferInstanceAs (HasGroupoid (⟨U, hU⟩ : TopologicalSpace.Opens X) G)

end IsOpen
