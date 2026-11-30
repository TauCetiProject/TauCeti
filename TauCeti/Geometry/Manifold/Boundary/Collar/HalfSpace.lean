/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The smooth collar of the half-space

The half-space `ℍⁿ⁺¹ = {x ∈ ℝⁿ⁺¹ | 0 ≤ x₀}` (`EuclideanHalfSpace (n + 1)`), charted by itself, has
boundary the hyperplane `{x₀ = 0}`. For Tau Ceti's boundary manifold structure
(`TauCeti.boundaryChartedSpace`) deleting the zeroth coordinate is a `C^k` diffeomorphism
`∂ℍⁿ⁺¹ ≃ ℝⁿ` (`TauCeti.EuclideanHalfSpace.boundaryDiffeomorph`): it is the preferred boundary chart,
whose source and target are everything.

The half-space then has the smooth collar `(x, t) ↦ x + t e₀`, `t ∈ [0, 1)`
(`TauCeti.SmoothCollar.euclideanHalfSpace`, `TauCeti.SmoothCollar.coe_euclideanHalfSpace_apply`),
read through the product diffeomorphism `ℝⁿ × [0, ∞) ≃ ℍⁿ⁺¹`
(`TauCeti.EuclideanHalfSpace.collarDiffeomorph`); its image is the open slab `{x₀ < 1}`
(`TauCeti.SmoothCollar.range_euclideanHalfSpace`).

This gives two Checks of GeometricTopology Layer 1.1: for `n = 0`, the half-line `[0, ∞)` is its own
collar `(0, t) ↦ t` (`TauCeti.SmoothCollar.euclideanHalfSpace_zero_apply`); for `n = 1`, the
half-plane `[0, ∞) × ℝ`, whose boundary `{0} × ℝ` is not compact, has the collar
`((0, y), t) ↦ (t, y)` (`TauCeti.SmoothCollar.euclideanHalfSpace_one_apply`).
-/

public section

noncomputable section

open Function Set

open scoped Manifold ContDiff

namespace TauCeti

namespace EuclideanHalfSpace

variable (n : ℕ)

/-- The boundary parametrization takes values in the boundary of the half-space. -/
theorem boundaryParam_mem_boundary (y : EuclideanSpace ℝ (Fin n)) :
    boundaryParam n y ∈ (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) := by
  simp

/-- The preferred boundary chart of the half-space is the deletion of the zeroth coordinate. -/
private theorem chartAt_boundary_apply (p q : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    chartAt (EuclideanSpace ℝ (Fin n)) p q = boundaryProj n q.val := by
  rw [boundaryChartedSpace_chartAt_apply, chartAt_self_eq]
  rfl

private theorem chartAt_boundary_source (p : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    (chartAt (EuclideanSpace ℝ (Fin n)) p).source = univ := by
  rw [boundaryChartedSpace_chartAt_source, chartAt_self_eq]
  rfl

private theorem chartAt_boundary_target (p : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    (chartAt (EuclideanSpace ℝ (Fin n)) p).target = univ := by
  rw [boundaryChartedSpace_chartAt_target, chartAt_self_eq]
  rfl

private theorem chartAt_boundary_symm_apply
    (p : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) (y : EuclideanSpace ℝ (Fin n)) :
    (chartAt (EuclideanSpace ℝ (Fin n)) p).symm y =
      ⟨boundaryParam n y, boundaryParam_mem_boundary n y⟩ := by
  apply Subtype.ext
  rw [boundaryChartedSpace_chartAt_symm_apply _ p (by rw [chartAt_self_eq]; trivial),
    chartAt_self_eq]
  rfl

variable {n} in
/-- **The boundary of the half-space is `ℝⁿ`.** Deleting the zeroth coordinate is a `C^k`
diffeomorphism from the boundary of `ℍⁿ⁺¹`, with Tau Ceti's boundary manifold structure, to `ℝⁿ`;
its inverse is the boundary parametrization `y ↦ (0, y)`. -/
@[expose] def boundaryDiffeomorph (k : WithTop ℕ∞) :
    Diffeomorph (𝓡 n) (𝓡 n) ((𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)))
      (EuclideanSpace ℝ (Fin n)) k where
  toFun q := boundaryProj n q.val
  invFun y := ⟨boundaryParam n y, boundaryParam_mem_boundary n y⟩
  left_inv q := Subtype.ext <| by
    change boundaryParam n (boundaryProj n q.val) = q.val
    rw [boundaryProj_coe]
    exact boundaryParam_boundaryProj (by simpa using q.property)
  right_inv y := boundaryProj_boundaryParam y
  contMDiff_toFun := by
    have := isManifold_boundary (n := n) (k := k) (EuclideanHalfSpace (n + 1))
    let p := (⟨boundaryParam n 0, boundaryParam_mem_boundary n 0⟩ :
      (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)))
    have h := contMDiffOn_chart (I := 𝓡 n) (n := k) (x := p)
    rw [chartAt_boundary_source, contMDiffOn_univ] at h
    exact h.congr fun q ↦ (chartAt_boundary_apply n p q).symm
  contMDiff_invFun := by
    have := isManifold_boundary (n := n) (k := k) (EuclideanHalfSpace (n + 1))
    let p := (⟨boundaryParam n 0, boundaryParam_mem_boundary n 0⟩ :
      (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)))
    have h := contMDiffOn_chart_symm (I := 𝓡 n) (n := k) (x := p)
    rw [chartAt_boundary_target, contMDiffOn_univ] at h
    exact h.congr fun y ↦ (chartAt_boundary_symm_apply n p y).symm

@[simp]
theorem boundaryDiffeomorph_apply {k : WithTop ℕ∞}
    (q : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    boundaryDiffeomorph k q = boundaryProj n q.val :=
  rfl

@[simp]
theorem coe_boundaryDiffeomorph_symm_apply {k : WithTop ℕ∞} (y : EuclideanSpace ℝ (Fin n)) :
    ((boundaryDiffeomorph k).symm y : EuclideanHalfSpace (n + 1)) = boundaryParam n y :=
  rfl

end EuclideanHalfSpace

open _root_.TauCeti.EuclideanHalfSpace

namespace SmoothCollar

variable (n : ℕ) (k : WithTop ℕ∞)

/-- **The smooth collar of the half-space** `(x, t) ↦ x + t e₀`, `t ∈ [0, 1)`
(`TauCeti.SmoothCollar.coe_euclideanHalfSpace_apply`): the product diffeomorphism
`ℝⁿ × [0, ∞) ≃ ℍⁿ⁺¹` after the identification `∂ℍⁿ⁺¹ ≃ ℝⁿ`. -/
@[expose] def euclideanHalfSpace : SmoothCollar n k (EuclideanHalfSpace (n + 1)) where
  toFun p := collarDiffeomorph n (boundaryDiffeomorph k p.1, (p.2 : EuclideanHalfSpace 1))
  isLocalDiffeomorph' p :=
    ((boundaryDiffeomorph k).isLocalDiffeomorph p.1 |>.prodMap
      (isLocalDiffeomorph_subtype_val p.2)).comp
      (hg := (collarDiffeomorph n).isLocalDiffeomorph _)
  injective' p q h := by
    have h' := Prod.ext_iff.1 ((collarDiffeomorph (k := k) n).injective h)
    exact Prod.ext ((boundaryDiffeomorph k).injective h'.1) (Subtype.ext h'.2)
  apply_zero' q := by
    simp only [coe_normalIioOpensZero, collarDiffeomorph_apply_zero_eq_boundaryParam,
      boundaryDiffeomorph_apply, boundaryProj_coe]
    exact boundaryParam_boundaryProj (by simpa using q.property)

variable {n k}

/-- The collar of the half-space is `(x, t) ↦ x + t e₀`. -/
theorem coe_euclideanHalfSpace_apply
    (p : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) × normalIioOpens 1) :
    (euclideanHalfSpace n k p).val =
      (p.1 : EuclideanHalfSpace (n + 1)).val +
        ((p.2 : EuclideanHalfSpace 1).val 0) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  have h0 : (p.1 : EuclideanHalfSpace (n + 1)).val 0 = 0 := by simpa using p.1.property
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [euclideanHalfSpace, h0]
  · simp [euclideanHalfSpace]

/-- The image of the collar of the half-space is the open slab `{x₀ < 1}`. -/
theorem range_euclideanHalfSpace :
    range (euclideanHalfSpace n k) = {x : EuclideanHalfSpace (n + 1) | x.val 0 < 1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0)
      (coe_euclideanHalfSpace_apply (k := k) p)
    have h0 : (p.1 : EuclideanHalfSpace (n + 1)).val 0 = 0 := by simpa using p.1.property
    rw [mem_ofPred_eq, this]
    simpa [h0] using mem_normalIioOpens.1 p.2.property
  · intro hx
    set y := (collarDiffeomorph (k := k) n).symm x
    refine ⟨(⟨⟨boundaryParam n y.1, boundaryParam_mem_boundary n y.1⟩,
      ⟨y.2, by simpa [y] using hx⟩⟩), ?_⟩
    change collarDiffeomorph (k := k) n (boundaryProj n (boundaryParam n y.1), y.2) = x
    rw [boundaryProj_boundaryParam, Prod.mk.eta]
    exact (collarDiffeomorph n).apply_symm_apply x

/-- **Check: the half-line is its own collar.** For `n = 0`, the collar of `[0, ∞) = ℍ¹` is
`(0, t) ↦ t`. -/
theorem euclideanHalfSpace_zero_apply
    (p : (𝓡∂ (0 + 1)).boundary (EuclideanHalfSpace (0 + 1)) × normalIioOpens 1) :
    euclideanHalfSpace 0 k p = (p.2 : EuclideanHalfSpace 1) := by
  apply Subtype.ext
  rw [coe_euclideanHalfSpace_apply]
  ext i
  fin_cases i
  have h0 : (p.1 : EuclideanHalfSpace (0 + 1)).val 0 = 0 := by simpa using p.1.property
  simp [h0]

/-- **Check: a collar of a non-compact boundary.** For `n = 1`, the half-plane
`[0, ∞) × ℝ = ℍ²` has boundary `{0} × ℝ` and the collar `((0, y), t) ↦ (t, y)`. -/
theorem euclideanHalfSpace_one_apply
    (p : (𝓡∂ (1 + 1)).boundary (EuclideanHalfSpace (1 + 1)) × normalIioOpens 1) :
    (euclideanHalfSpace 1 k p).val 0 = (p.2 : EuclideanHalfSpace 1).val 0 ∧
      (euclideanHalfSpace 1 k p).val 1 = (p.1 : EuclideanHalfSpace (1 + 1)).val 1 := by
  have h := coe_euclideanHalfSpace_apply (k := k) p
  refine ⟨?_, ?_⟩
  · have h0 : (p.1 : EuclideanHalfSpace (1 + 1)).val 0 = 0 := by simpa using p.1.property
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) ↦ v 0) h
    simpa [h0] using this
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) ↦ v 1) h
    simpa using this

end SmoothCollar

end TauCeti
