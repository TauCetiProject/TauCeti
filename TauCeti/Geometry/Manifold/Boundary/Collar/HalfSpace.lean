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
boundary the hyperplane `{x₀ = 0}`, identified with `ℝⁿ` by deleting the zeroth coordinate
(`TauCeti.EuclideanHalfSpace.boundaryDiffeomorph`). Through this identification the half-space has
the smooth collar `(x, t) ↦ x + t e₀`, `t ∈ [0, 1)` (`TauCeti.SmoothCollar.euclideanHalfSpace`,
`TauCeti.SmoothCollar.coe_euclideanHalfSpace_apply`), read through the product diffeomorphism
`ℝⁿ × [0, ∞) ≃ ℍⁿ⁺¹` (`TauCeti.EuclideanHalfSpace.collarDiffeomorph`); its image is the open slab
`{x₀ < 1}` (`TauCeti.SmoothCollar.range_euclideanHalfSpace`).

For `n = 0`, the half-line `[0, ∞)` is its own collar `(0, t) ↦ t`
(`TauCeti.SmoothCollar.euclideanHalfSpace_zero_apply`); for `n = 1`, the half-plane `[0, ∞) × ℝ`,
whose boundary `{0} × ℝ` is not compact, has the collar `((0, y), t) ↦ (t, y)`
(`TauCeti.SmoothCollar.euclideanHalfSpace_one_apply`).
-/

public section

noncomputable section

open Function Set

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

namespace SmoothCollar

variable (n : ℕ) (k : WithTop ℕ∞)

/-- **The smooth collar of the half-space** `(x, t) ↦ x + t e₀`, `t ∈ [0, 1)`
(`TauCeti.SmoothCollar.coe_euclideanHalfSpace_apply`): the product diffeomorphism
`ℝⁿ × [0, ∞) ≃ ℍⁿ⁺¹` after the identification `∂ℍⁿ⁺¹ ≃ ℝⁿ`. -/
def euclideanHalfSpace : SmoothCollar n k (EuclideanHalfSpace (n + 1)) where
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
    exact boundaryParam_boundaryProj (coe_boundary_apply_zero q)

variable {n k}

/-- The collar of the half-space is the product diffeomorphism `ℝⁿ × [0, ∞) ≃ ℍⁿ⁺¹` read through
the identification `∂ℍⁿ⁺¹ ≃ ℝⁿ`. -/
theorem euclideanHalfSpace_apply
    (p : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) × normalIioOpens 1) :
    euclideanHalfSpace n k p =
      collarDiffeomorph (k := k) n (boundaryDiffeomorph k p.1, (p.2 : EuclideanHalfSpace 1)) :=
  (rfl)

/-- The collar of the half-space is `(x, t) ↦ x + t e₀`. -/
@[simp]
theorem coe_euclideanHalfSpace_apply
    (p : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) × normalIioOpens 1) :
    (euclideanHalfSpace n k p).val =
      (p.1 : EuclideanHalfSpace (n + 1)).val +
        ((p.2 : EuclideanHalfSpace 1).val 0) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [euclideanHalfSpace_apply]

/-- The image of the collar of the half-space is the open slab `{x₀ < 1}`. -/
@[simp]
theorem range_euclideanHalfSpace :
    range (euclideanHalfSpace n k) = {x : EuclideanHalfSpace (n + 1) | x.val 0 < 1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0)
      (coe_euclideanHalfSpace_apply (k := k) p)
    rw [mem_ofPred_eq, this]
    simpa using mem_normalIioOpens.1 p.2.property
  · intro hx
    set y := (collarDiffeomorph (k := k) n).symm x
    refine ⟨(⟨⟨boundaryParam n y.1, boundaryParam_mem_boundary n y.1⟩,
      ⟨y.2, by simpa [y] using hx⟩⟩), ?_⟩
    rw [euclideanHalfSpace_apply, boundaryDiffeomorph_apply, boundaryProj_boundaryParam,
      Prod.mk.eta]
    exact (collarDiffeomorph n).apply_symm_apply x

/-- **The half-line is its own collar.** For `n = 0`, the collar of `[0, ∞) = ℍ¹` is
`(0, t) ↦ t`. -/
theorem euclideanHalfSpace_zero_apply
    (p : (𝓡∂ (0 + 1)).boundary (EuclideanHalfSpace (0 + 1)) × normalIioOpens 1) :
    euclideanHalfSpace 0 k p = (p.2 : EuclideanHalfSpace 1) := by
  apply Subtype.ext
  rw [coe_euclideanHalfSpace_apply]
  ext i
  fin_cases i
  simp

/-- **The collar of the half-plane.** For `n = 1`, the collar of the half-plane
`[0, ∞) × ℝ = ℍ²` is `((0, y), t) ↦ (t, y)`: the zeroth coordinate of `c((0, y), t)` is `t` and its
first is `y`. The boundary `{0} × ℝ` of the half-plane is not compact. -/
theorem euclideanHalfSpace_one_apply
    (p : (𝓡∂ (1 + 1)).boundary (EuclideanHalfSpace (1 + 1)) × normalIioOpens 1) :
    (euclideanHalfSpace 1 k p).val 0 = (p.2 : EuclideanHalfSpace 1).val 0 ∧
      (euclideanHalfSpace 1 k p).val 1 = (p.1 : EuclideanHalfSpace (1 + 1)).val 1 := by
  simp

end SmoothCollar

end TauCeti
