/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Linear isometries of the closed unit ball

A (semi)linear isometry preserves norms, so it maps the closed unit ball into the closed unit
ball. This file records the restriction to the closed unit balls, independently of any manifold
structure: it is an isometry, hence a topological embedding when the source is normed. These are
the point-set facts behind the smooth embedding of closed balls induced by a linear isometry, the
flat disc that a great circle bounds.

## Main definitions

* `LinearIsometry.unitClosedBallMap`: the restriction of a (semi)linear isometry to the closed
  unit balls.
* `LinearIsometryEquiv.unitClosedBallIsometryEquiv`: the isometry equivalence of closed unit
  balls obtained by restricting a semilinear isometry equivalence.

## Main results

* `LinearIsometry.isometry_unitClosedBallMap`, `LinearIsometry.isEmbedding_unitClosedBallMap`:
  the restriction is an isometry, hence (for a normed source) a topological embedding.
-/

public section

open Metric

namespace LinearIsometry

section Seminormed

variable {R R₂ E F : Type*} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R₂ F]

/-- The restriction of a (semi)linear isometry to the closed unit balls. -/
def unitClosedBallMap (f : E →ₛₗᵢ[σ₁₂] F) (x : closedBall (0 : E) 1) : closedBall (0 : F) 1 :=
  ⟨f x, f.map_zero ▸ f.isometry.mapsTo_closedBall 0 1 x.property⟩

@[simp]
theorem coe_unitClosedBallMap_apply (f : E →ₛₗᵢ[σ₁₂] F) (x : closedBall (0 : E) 1) :
    (f.unitClosedBallMap x : F) = f x :=
  (rfl)

/-- The restriction of a linear isometry to the closed unit balls is an isometry. -/
theorem isometry_unitClosedBallMap (f : E →ₛₗᵢ[σ₁₂] F) : Isometry f.unitClosedBallMap :=
  Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq]

/-- The restriction of a linear isometry to the closed unit balls is continuous. -/
theorem continuous_unitClosedBallMap (f : E →ₛₗᵢ[σ₁₂] F) : Continuous f.unitClosedBallMap :=
  f.isometry_unitClosedBallMap.continuous

end Seminormed

section Normed

variable {R R₂ E F : Type*} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂}
  [NormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R₂ F]

/-- The restriction of a linear isometry to the closed unit balls is a topological embedding. -/
theorem isEmbedding_unitClosedBallMap (f : E →ₛₗᵢ[σ₁₂] F) :
    Topology.IsEmbedding f.unitClosedBallMap :=
  f.isometry_unitClosedBallMap.isEmbedding

end Normed

end LinearIsometry

namespace LinearIsometryEquiv

variable {R R₂ E F : Type*} [Semiring R] [Semiring R₂]
  {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R}
  [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R₂ F]

/-- A semilinear isometry equivalence restricts to an isometry equivalence of closed unit balls.
Both directions use the existing restricted linear-isometry map. -/
def unitClosedBallIsometryEquiv (e : E ≃ₛₗᵢ[σ₁₂] F) :
    closedBall (0 : E) 1 ≃ᵢ closedBall (0 : F) 1 where
  toFun := e.toLinearIsometry.unitClosedBallMap
  invFun := e.symm.toLinearIsometry.unitClosedBallMap
  left_inv x := by
    apply Subtype.ext
    simp only [LinearIsometry.coe_unitClosedBallMap_apply, coe_toLinearIsometry,
      symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    simp only [LinearIsometry.coe_unitClosedBallMap_apply, coe_toLinearIsometry,
      apply_symm_apply]
  isometry_toFun := e.toLinearIsometry.isometry_unitClosedBallMap

/-- The restricted isometry equivalence has the original ambient value at every ball point. -/
@[simp]
theorem coe_unitClosedBallIsometryEquiv_apply (e : E ≃ₛₗᵢ[σ₁₂] F)
    (x : closedBall (0 : E) 1) :
    (e.unitClosedBallIsometryEquiv x : F) = e x := by
  simp only [unitClosedBallIsometryEquiv, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearIsometry.coe_unitClosedBallMap_apply,
    coe_toLinearIsometry]

/-- Restricting the inverse is the inverse of the restricted closed-ball isometry. -/
@[simp]
theorem unitClosedBallIsometryEquiv_symm (e : E ≃ₛₗᵢ[σ₁₂] F) :
    e.unitClosedBallIsometryEquiv.symm = e.symm.unitClosedBallIsometryEquiv := by
  rfl

end LinearIsometryEquiv
