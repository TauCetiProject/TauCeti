/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Instances.Sphere.IntUnitsAction

/-!
# The smooth structure of real projective space

Real projective space inherits the quotient atlas of the unit sphere under the antipodal action.
Its standard double covering is a local diffeomorphism.
-/

public section

open Manifold Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "Q" => MulAction.orbitRel.Quotient ℤˣ S

/-- The charts on real projective space are pushed forward from the unit sphere along the
antipodal projection. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) (RealProjectiveSpace n) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) Q)

/-- The real projective quotient atlas is analytic, and hence smooth at every order. -/
instance instIsManifold (m : ℕ∞ω) : IsManifold (𝓡 n) m (RealProjectiveSpace n) :=
  inferInstanceAs (IsManifold (𝓡 n) m Q)

/-- The antipodal double covering is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk (m : ℕ∞ω) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) m (mk n) := by
  rw [mk_def]
  exact TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓡 n) (G := ℤˣ) (M := S) (n := m)

end TauCeti.RealProjectiveSpace

end
