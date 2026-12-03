/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.Topology.KrullDimension.Image

/-!
# Dimension of the closure of an image over a field

For a morphism of schemes over a common field, the closure of an image has dimension bounded by
the dimension of the source subset's closure when the source is locally of finite type and the
closure has finitely many irreducible components. The target can be any scheme over the field.
The pointwise comparison uses
`TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField` at the source point.
-/

public section

open CategoryTheory Set TopologicalSpace AlgebraicGeometry Topology Order

universe u

namespace TauCeti.AlgebraicGeometry

/-- For a morphism over a field, the closure of the image of a set has dimension at most that
of its closure when the latter has finitely many irreducible components. The source is locally
of finite type over the field and the target is any scheme over that field. -/
theorem topologicalKrullDim_closure_image_le (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (A : Set X)
    (hA : (irreducibleComponents ↥(closure A)).Finite := by
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents) :
    topologicalKrullDim (closure (f '' A)) ≤ topologicalKrullDim (closure A) := by
  apply topologicalKrullDim_closure_image_le_of_singleton f.continuous A hA
  intro x _
  rw [← height_eq_topologicalKrullDim_closure_singleton,
    ← height_eq_topologicalKrullDim_closure_singleton, WithBot.coe_le_coe]
  exact height_apply_le_of_locallyOfFiniteType_source k f x

end TauCeti.AlgebraicGeometry
