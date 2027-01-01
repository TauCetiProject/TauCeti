/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.Topology.JacobsonSpace

/-!
# Infinitely many rational points

A scheme locally of finite type over an algebraically closed field which has positive Krull
dimension has infinitely many rational points. No smoothness or reducedness is assumed; for smooth
schemes over a separably closed field see
`AlgebraicGeometry.Scheme.Hom.infinite_range_rationalSections`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace CategoryTheory.Over

universe u

/-- **Infinitely many rational points.** A scheme locally of finite type and of positive Krull
dimension over an algebraically closed field has infinitely many rational points. -/
theorem infinite_of_topologicalKrullDim_pos {K : Type u} [Field K] [IsAlgClosed K]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] (hdim : 0 < topologicalKrullDim X.left) :
    Infinite (𝟙_ (Over (Spec (.of K))) ⟶ X) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  set S := Set.range (pointValue : (𝟙_ (Over (Spec (.of K))) ⟶ X) → X.left)
  have hS : S.Finite := Set.finite_range _
  have hcl : S ⊆ closedPoints X.left := by
    rintro _ ⟨p, rfl⟩
    exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (Over.w p)
  -- A finite set of closed points is closed and discrete, and `S` is dense, so `X` is discrete.
  have huniv : S = Set.univ := (hS.isClosed_of_subset_closedPoints hcl).closure_eq.symm.trans
    (denseRange_pointValue X).closure_range
  have hdisc := hS.isDiscrete_of_subset_closedPoints hcl
  rw [huniv, isDiscrete_univ_iff] at hdisc
  exact hdim.not_ge (topologicalKrullDim_zero_of_discreteTopology X.left)

end CategoryTheory.Over
