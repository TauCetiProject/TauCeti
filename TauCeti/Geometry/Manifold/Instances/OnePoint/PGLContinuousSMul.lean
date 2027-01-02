/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The Möbius action of `PGL(2, 𝕜)` on the projective line is jointly continuous

The group `PGL(2, 𝕜) = GL(2, 𝕜) ⧸ center` acts on `OnePoint 𝕜` by Möbius transformations, and
each element acts continuously (`OnePoint.instContinuousConstSMulPGL`). This file proves that the
action is **jointly** continuous for the quotient topology on `PGL(2, 𝕜)`: the point `p • z`
depends continuously on the pair `(p, z)`.

The proof descends joint continuity along the open quotient map
`GL(2, 𝕜) → PGL(2, 𝕜)`: the composite `(g, z) ↦ mk g • z` equals `(g, z) ↦ g • z`, which is
jointly continuous by `OnePoint.instContinuousSMulGL`.

## Main results

* `OnePoint.instContinuousSMulPGL`: `PGL(2, 𝕜)` acts jointly continuously on `OnePoint 𝕜` for a
  proper nontrivially normed field `𝕜` such as `ℂ`.
* `OnePoint.isOpen_setOf_pgl_smul_ne_infty`: the classes of Möbius transformations sending a
  fixed point to a finite point form an open subset of `PGL(2, 𝕜)`.
-/

public section

open Matrix Topology
open scoped MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **The Möbius action of `PGL(2, 𝕜)` on the projective line is jointly continuous**, for the
quotient topology of `PGL(2, 𝕜) = GL(2, 𝕜) ⧸ center`. For `𝕜 = ℂ` this is the continuous action
of `PGL(2, ℂ)` on the Riemann sphere. -/
instance instContinuousSMulPGL : ContinuousSMul PGL(2, 𝕜) (OnePoint 𝕜) where
  continuous_smul := by
    rw [(Matrix.ProjGenLinGroup.isOpenQuotientMap_mk (n := Fin 2) (R := 𝕜)).prodMap
      IsOpenQuotientMap.id |>.isQuotientMap.continuous_iff]
    have hfun : (fun p : PGL(2, 𝕜) × OnePoint 𝕜 => p.1 • p.2) ∘
        Prod.map (Matrix.ProjGenLinGroup.mk : GL (Fin 2) 𝕜 → PGL(2, 𝕜)) id =
        fun p : GL (Fin 2) 𝕜 × OnePoint 𝕜 => p.1 • p.2 := by
      funext p
      exact OnePoint.pglMk_smul p.1 p.2
    rw [hfun]
    exact continuous_smul

/-- The classes of Möbius transformations sending a fixed point to a finite point form an open
subset of `PGL(2, 𝕜)`: the preimage of the open complement of `∞` under the continuous orbit
map. -/
theorem isOpen_setOf_pgl_smul_ne_infty (x : OnePoint 𝕜) :
    IsOpen {p : PGL(2, 𝕜) | p • x ≠ (∞ : OnePoint 𝕜)} :=
  isClosed_infty.isOpen_compl.preimage
    (continuous_id.smul continuous_const : Continuous fun p : PGL(2, 𝕜) => p • x)

end OnePoint

end
