/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd.HalfSpace
import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# The half-open cylinder and its product collar

For a manifold `Y` modelled on `ℝⁿ`, the half-open cylinder `Y × [0, 1)` is a manifold with
boundary `Y × {0}`. The interval `[0, 1)` is the open subset
`TauCeti.EuclideanHalfSpace.normalIioOpens 1` of the half-line, and `Y × [0, 1)` is charted on the
half-space `H^(n+1)` by
`TauCeti.halfOpenCylinderChartedSpace`: a product chart followed by the reordering
`(y, t) ↦ (t, y)`, which puts the depth in the normal coordinate. The identity of `Y × [0, 1)` is a
diffeomorphism to the product manifold (`TauCeti.halfOpenCylinderDiffeomorph`).

The boundary is identified with `Y` by `y ↦ (y, 0)`
(`TauCeti.halfOpenCylinderBoundaryDiffeomorph`), and through this identification the identity of
`Y × [0, 1)` is a smooth collar, the **product collar** `((y, 0), t) ↦ (y, t)`
(`TauCeti.SmoothCollar.halfOpenCylinder`), whose image is the whole cylinder. This is the piece
that is glued to a manifold with boundary `∂M = Y` to extend it past its boundary.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.25
  (collars).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]

/-- The charts of the half-open cylinder `Y × [0, 1)` on the half-space `H^(n+1)`: a product chart
followed by the reordering `(y, t) ↦ (t, y)`. -/
@[expose, instance_reducible]
def halfOpenCylinderChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (Y × normalIioOpens 1) :=
  prodHalfSpaceChartedSpace (p := n) (q := 0)

attribute [local instance] halfOpenCylinderChartedSpace

/-- The half-open cylinder over a `C^k` manifold is a `C^k` manifold with boundary. -/
theorem isManifold_halfOpenCylinder (k : ℕ∞ω) [IsManifold (𝓡 n) k Y] :
    IsManifold (𝓡∂ (n + 1)) k (Y × normalIioOpens 1) :=
  isManifold_prodHalfSpaceChartedSpace (p := n) (q := 0) k

/-- The identity of the half-open cylinder, as a diffeomorphism from its charts on the half-space
to the product manifold. -/
def halfOpenCylinderDiffeomorph (k : ℕ∞ω) :
    (Y × normalIioOpens 1) ≃ₘ^k⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ (Y × normalIioOpens 1) :=
  prodHalfSpaceDiffeomorph (p := n) (q := 0) k

/-- The diffeomorphism from the half-open cylinder to the product is the identity on points. -/
@[simp]
theorem coe_halfOpenCylinderDiffeomorph (k : ℕ∞ω) :
    ⇑(halfOpenCylinderDiffeomorph (n := n) (Y := Y) k) = id :=
  coe_prodHalfSpaceDiffeomorph (p := n) (q := 0) k

/-- The inverse of the diffeomorphism from the half-open cylinder to the product is the identity on
points. -/
@[simp]
theorem coe_halfOpenCylinderDiffeomorph_symm (k : ℕ∞ω) :
    ⇑(halfOpenCylinderDiffeomorph (n := n) (Y := Y) k).symm = id :=
  coe_prodHalfSpaceDiffeomorph_symm (p := n) (q := 0) k

/-- The boundary of the half-open cylinder `Y × [0, 1)` is `Y × {0}`. -/
@[simp]
theorem mem_boundary_halfOpenCylinder_iff {p : Y × normalIioOpens 1} :
    p ∈ (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1) ↔ p.2 = normalIioOpensZero one_pos := by
  have h : (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1) = _ :=
    boundary_prodHalfSpaceChartedSpace (p := n) (q := 0)
  rw [h, mem_prod, and_iff_right (mem_univ _), ModelWithCorners.boundary_open, mem_preimage,
    boundary_euclideanHalfSpace, mem_ofPred_eq]
  refine ⟨fun h0 ↦ Subtype.ext ?_, fun h0 ↦ by simp [h0]⟩
  rw [coe_normalIioOpensZero, ← normalRay_normalCoord (p.2 : EuclideanHalfSpace 1), h0,
    normalRay_zero]

/-- The boundary of the half-open cylinder `Y × [0, 1)` is homeomorphic to `Y`, by `y ↦ (y, 0)`. -/
def halfOpenCylinderBoundaryHomeomorph :
    Y ≃ₜ (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1) where
  toFun y := ⟨(y, normalIioOpensZero one_pos), mem_boundary_halfOpenCylinder_iff.2 rfl⟩
  invFun q := (q : Y × normalIioOpens 1).1
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext rfl (mem_boundary_halfOpenCylinder_iff.1 q.property).symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The identification of `Y` with the boundary of `Y × [0, 1)` is `y ↦ (y, 0)`. -/
@[simp]
theorem coe_halfOpenCylinderBoundaryHomeomorph_apply (y : Y) :
    (halfOpenCylinderBoundaryHomeomorph (n := n) y : Y × normalIioOpens 1) =
      (y, normalIioOpensZero one_pos) :=
  (rfl)

/-- The identification of the boundary of `Y × [0, 1)` with `Y` is `(y, 0) ↦ y`. -/
@[simp]
theorem halfOpenCylinderBoundaryHomeomorph_symm_apply
    (q : (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1)) :
    halfOpenCylinderBoundaryHomeomorph.symm q = (q : Y × normalIioOpens 1).1 :=
  (rfl)

/-- The boundary of the half-open cylinder `Y × [0, 1)` is diffeomorphic to `Y`, by
`y ↦ (y, 0)`. Its body is exposed so that its underlying homeomorphism is
`TauCeti.halfOpenCylinderBoundaryHomeomorph` by definition
(`TauCeti.toHomeomorph_halfOpenCylinderBoundaryDiffeomorph`): the collar extension is a pushout
along the homeomorphism, and the gluing results along the diffeomorphism apply to it. -/
@[expose]
def halfOpenCylinderBoundaryDiffeomorph (k : ℕ∞ω) [IsManifold (𝓡 n) k Y] :
    Y ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1) where
  toEquiv := halfOpenCylinderBoundaryHomeomorph.toEquiv
  contMDiff_toFun := by
    have := isManifold_halfOpenCylinder (Y := Y) (n := n) k
    have h := (halfOpenCylinderDiffeomorph (n := n) (Y := Y) k).symm.contMDiff
    rw [coe_halfOpenCylinderDiffeomorph_symm] at h
    exact contMDiff_iff_comp_subtypeVal_boundary.2
      (h.comp (contMDiff_id.prodMk (contMDiff_const (c := normalIioOpensZero one_pos))))
  contMDiff_invFun := by
    have := isManifold_halfOpenCylinder (Y := Y) (n := n) k
    have h := (halfOpenCylinderDiffeomorph (n := n) (Y := Y) k).contMDiff
    rw [coe_halfOpenCylinderDiffeomorph] at h
    exact (contMDiff_fst.comp h).comp_subtypeVal_boundary

/-- The underlying homeomorphism of `TauCeti.halfOpenCylinderBoundaryDiffeomorph` is
`TauCeti.halfOpenCylinderBoundaryHomeomorph`. -/
@[simp]
theorem toHomeomorph_halfOpenCylinderBoundaryDiffeomorph (k : ℕ∞ω) [IsManifold (𝓡 n) k Y] :
    (halfOpenCylinderBoundaryDiffeomorph (n := n) (Y := Y) k).toHomeomorph =
      halfOpenCylinderBoundaryHomeomorph :=
  (rfl)

/-- The identification of `Y` with the boundary of `Y × [0, 1)` is `y ↦ (y, 0)`. -/
@[simp]
theorem coe_halfOpenCylinderBoundaryDiffeomorph_apply (k : ℕ∞ω) [IsManifold (𝓡 n) k Y] (y : Y) :
    (halfOpenCylinderBoundaryDiffeomorph (n := n) k y : Y × normalIioOpens 1) =
      (y, normalIioOpensZero one_pos) :=
  (rfl)

/-- The identification of the boundary of `Y × [0, 1)` with `Y` is `(y, 0) ↦ y`. -/
@[simp]
theorem halfOpenCylinderBoundaryDiffeomorph_symm_apply (k : ℕ∞ω) [IsManifold (𝓡 n) k Y]
    (q : (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1)) :
    (halfOpenCylinderBoundaryDiffeomorph (n := n) k).symm q = (q : Y × normalIioOpens 1).1 :=
  (rfl)

/-- The **product collar** `((y, 0), t) ↦ (y, t)` of the half-open cylinder `Y × [0, 1)`. -/
def SmoothCollar.halfOpenCylinder (k : ℕ∞ω) [IsManifold (𝓡 n) k Y] :
    SmoothCollar n k (Y × normalIioOpens 1) where
  toFun p := ((p.1 : Y × normalIioOpens 1).1, p.2)
  isLocalDiffeomorph' p := by
    have h := (((halfOpenCylinderBoundaryDiffeomorph (n := n) (Y := Y) k).symm.prodCongr
      (Diffeomorph.refl (𝓡∂ 1) (normalIioOpens 1) k)).isLocalDiffeomorph p).comp
        (hg := (halfOpenCylinderDiffeomorph k).symm.isLocalDiffeomorph _)
    rw [coe_halfOpenCylinderDiffeomorph_symm, id_comp, Diffeomorph.coe_prodCongr,
      Diffeomorph.coe_refl] at h
    convert h using 1
    funext q
    rw [Prod.map_apply, halfOpenCylinderBoundaryDiffeomorph_symm_apply, id_eq]
  injective' p q h := by
    have h₁ := (Prod.ext_iff.1 h).1
    rw [← halfOpenCylinderBoundaryDiffeomorph_symm_apply k,
      ← halfOpenCylinderBoundaryDiffeomorph_symm_apply k] at h₁
    exact Prod.ext ((halfOpenCylinderBoundaryDiffeomorph (n := n) k).symm.injective h₁)
      (Prod.ext_iff.1 h).2
  apply_zero' q := Prod.ext rfl (mem_boundary_halfOpenCylinder_iff.1 q.property).symm

namespace SmoothCollar

/-- The product collar of the half-open cylinder is `((y, 0), t) ↦ (y, t)`. -/
@[simp]
theorem halfOpenCylinder_apply (k : ℕ∞ω) [IsManifold (𝓡 n) k Y]
    (p : (𝓡∂ (n + 1)).boundary (Y × normalIioOpens 1) × normalIioOpens 1) :
    halfOpenCylinder (n := n) k p = ((p.1 : Y × normalIioOpens 1).1, p.2) :=
  (rfl)

/-- The product collar of the half-open cylinder is onto. -/
theorem range_halfOpenCylinder (k : ℕ∞ω) [IsManifold (𝓡 n) k Y] :
    range (halfOpenCylinder (n := n) (Y := Y) k) = univ :=
  range_eq_univ.2 fun p ↦ ⟨(halfOpenCylinderBoundaryDiffeomorph k p.1, p.2), rfl⟩

end SmoothCollar

end TauCeti
