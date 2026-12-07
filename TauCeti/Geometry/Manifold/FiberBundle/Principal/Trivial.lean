/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# Right-action identities on the trivial principal bundle

On the trivial principal `G`-bundle `Bundle.Trivial B G` over a space `B`, the unit section
`TauCeti.ManifoldTotalSpace.unitSection` and the fibre coordinate
`TauCeti.ManifoldTotalSpace.trivialFiberCoord` are defined at the fibre-bundle layer in
`TauCeti.Geometry.Manifold.FiberBundle.Basic`. This file records their two compatibility identities
with the right principal-bundle action of `Gᵐᵒᵖ`:

* `TauCeti.PrincipalBundle.op_trivialFiberCoord_smul_unitSection`: every point `x` of
  `Bundle.Trivial B G` is the right translate
  `op (trivialFiberCoord B G x) • unitSection B G (proj x)`.
* `TauCeti.PrincipalBundle.trivialFiberCoord_op_smul`: `trivialFiberCoord` intertwines the right
  action with right multiplication in `G`.

Connection forms and gauge transformations on `Bundle.Trivial B G` are built on top of this layer
in `TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial` and
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial`.
-/

public section

noncomputable section

open Bundle MulOpposite
open TauCeti.ManifoldTotalSpace
  (homeomorph_proj_trivialFiberCoord proj trivialFiberCoord trivialFiberCoord_homeomorph
    unitSection unitSection_def)

namespace TauCeti.PrincipalBundle

section Basic

variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G]

/-- Every point of `Bundle.Trivial B G` is the right translate of the unit section at its base
point by its fibre coordinate. -/
theorem op_trivialFiberCoord_smul_unitSection [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    op (trivialFiberCoord B G x) • unitSection B G (proj G (Bundle.Trivial B G) x) = x := by
  rw [unitSection_def, ManifoldTotalSpace.smul_homeomorph]
  exact (congrArg (fun g : Bundle.Trivial B G (proj G (Bundle.Trivial B G) x) ↦
    ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨proj G (Bundle.Trivial B G) x, g⟩)
    (one_mul (trivialFiberCoord B G x))).trans (homeomorph_proj_trivialFiberCoord x)

/-- The fibre coordinate intertwines the right bundle action with right multiplication in `G`. -/
@[simp]
theorem trivialFiberCoord_op_smul [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
    trivialFiberCoord B G (op g • x) = trivialFiberCoord B G x * g := by
  conv_lhs => rw [← homeomorph_proj_trivialFiberCoord x]
  rw [ManifoldTotalSpace.smul_homeomorph, trivialFiberCoord_homeomorph]
  exact op_smul_eq_mul g (trivialFiberCoord B G x)

end Basic

end TauCeti.PrincipalBundle
