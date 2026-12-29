/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Algebra.GroupAction.Geometric

/-!
# A geometric action on two points at distance zero

The Hausdorff assumption in the comparison of proper discontinuity with properness matters
even for the trivial group. A proper action of a T₁ group forces the space to be Hausdorff,
whereas geometricity allows distinct points at distance zero.
-/

public section

namespace TauCeti

/-- The trivial group has a geometric, properly discontinuous action on a two-point proper
pseudometric space for which the action map to the square is not proper. -/
theorem exists_geometricAction_not_properSMul :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : MulAction Unit X),
      Nat.card X = 2 ∧ (∀ x y : X, dist x y = 0) ∧ ProperSpace X ∧
      IsGeometricAction Unit X ∧ ProperlyDiscontinuousSMul Unit X ∧ ¬ ProperSMul Unit X := by
  let metric : PseudoMetricSpace Bool := .induced (fun _ => (0 : ℝ)) inferInstance
  -- Shadow Bool's discrete topology so that separation and properness both refer to
  -- the indiscrete topology induced by the constant map.
  let topology : TopologicalSpace Bool := metric.toUniformSpace.toTopologicalSpace
  let action : MulAction Unit Bool := inferInstance
  let : IsIsometricSMul Unit Bool := ⟨fun _ => isometry_id⟩
  -- The induced distance is the distance between the two images in ℝ.
  have hd (x y : Bool) : dist x y = 0 :=
    show dist (0 : ℝ) 0 = 0 from dist_self _
  have hg : IsGeometricAction Unit Bool :=
    isGeometricAction_iff_compactSpace_orbitRelQuotient.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨Bool, metric, action, by simp, hd, inferInstance, hg,
    hg.isMetricallyProperAction.properlyDiscontinuousSMul, ?_⟩
  intro h
  have : T2Space Bool := t2Space_of_properSMul_of_t1Group (G := Unit)
  exact Bool.false_ne_true (Metric.inseparable_iff.mpr (hd false true)).eq

end TauCeti
