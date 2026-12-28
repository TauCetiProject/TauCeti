/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.Distance
public import TauCeti.LowDimTopology.DehnSurgery.Framing

/-!
# Intersection numbers on the boundary torus of the solid torus

The boundary torus `∂V = ∂D² × S¹` of the solid torus `V = D² × S¹` is framed by its meridian
`μ = ∂D² × {1}` and its longitude `λ = {1} × S¹` (`TauCeti.SolidTorus.framedBoundaryTorus`), and
oriented so that `μ · λ = 1`. The twist `(z, w) ↦ (z wᵏ, w)` acts on `H₁(∂V; ℤ)` by
`(a, b) ↦ (a + k b, b)` and the reflection `(z, w) ↦ (conj z, w)` by `(a, b) ↦ (-a, b)`
(`TauCeti.SolidTorus.coord_singularHomologyMap_twist`,
`TauCeti.SolidTorus.coord_singularHomologyMap_conjDisc`). In the coordinates of
`TauCeti.FramedBoundaryTorus.intersectionForm_eq_coord` these matrices have determinants `1` and
`-1`, so the twist preserves intersection numbers and the reflection negates them.

For the class `p μ + q λ` of the `(p, q)` curve, `μ · (p μ + q λ) = q`, and a class `a μ + b λ` has
intersection number `1` with it exactly when `a q - b p = 1`.

## Main results

* `TauCeti.SolidTorus.intersectionForm_basis_zero_torusCurveClass`: `μ · (p μ + q λ) = q`.
* `TauCeti.SolidTorus.intersectionForm_torusCurveClass_eq_one_iff`: `(a μ + b λ) · (p μ + q λ) = 1`
  exactly when `a q - b p = 1`.
* `TauCeti.SolidTorus.intersectionForm_singularHomologyMap_twist`: the twist preserves
  intersection numbers on `∂V`.
* `TauCeti.SolidTorus.intersectionForm_singularHomologyMap_conjDisc`: the reflection negates
  intersection numbers on `∂V`.
-/

public section

noncomputable section

namespace TauCeti

open FramedBoundaryTorus

namespace SolidTorus

/-- **The algebraic intersection number of the meridian with the `(p, q)` curve is `q`.** On the
boundary torus of the solid torus, oriented by its framing (`μ · λ = 1`), the meridian `μ` and the
class `p μ + q λ` have signed intersection number `q`. For `0 < q` and `p` coprime to `q`,
`p μ + q λ` is the fibre class `h` of `V(p, q)`, and this says that the multiplicity `μ · h` of the
core is `q`. -/
@[simp]
theorem intersectionForm_basis_zero_torusCurveClass (p q : ℤ) :
    framedBoundaryTorus.basis.orientation.intersectionForm (framedBoundaryTorus.basis 0)
      (torusCurveClass boundaryHomeomorph p q) = q := by
  simp [FramedBoundaryTorus.intersectionForm_eq_coord]

/-- A class `σ = a μ + b λ` on the boundary torus is a section class of the class `h = p μ + q λ`
(the fibre class of `V(p, q)` when `0 < q` and `p` is coprime to `q`), that is `σ · h = 1`, exactly
when `a q - b p = 1`. -/
theorem intersectionForm_torusCurveClass_eq_one_iff (p q : ℤ) (σ : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm σ
        (torusCurveClass boundaryHomeomorph p q) = 1 ↔
      (framedBoundaryTorus.coord σ).1 * q - (framedBoundaryTorus.coord σ).2 * p = 1 := by
  simp [FramedBoundaryTorus.intersectionForm_eq_coord]

/-- **The twist preserves intersection numbers** on the boundary torus: it acts on `H₁(∂V; ℤ)` by
a matrix of determinant `1`. -/
@[simp]
theorem intersectionForm_singularHomologyMap_twist (k : ℤ) (x y : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap x)
        (ContinuousMap.singularHomologyMap ℤ 1
          ((twist k).sets (preimage_twist_range_boundaryInclusion k).symm).toContinuousMap y) =
      framedBoundaryTorus.basis.orientation.intersectionForm x y := by
  -- `rw` cannot rewrite the left side: `singularHomologyMap` lands in the homology of the chain
  -- complex, which is `framedBoundaryTorus.H` only after unfolding `ofHomeomorph` and
  -- `singularHomologyFunctor`.
  refine (framedBoundaryTorus.intersectionForm_eq_coord _ _).trans ?_
  rw [coord_singularHomologyMap_twist, coord_singularHomologyMap_twist,
    FramedBoundaryTorus.intersectionForm_eq_coord]
  ring

/-- **The reflection reverses intersection numbers** on the boundary torus: it acts on
`H₁(∂V; ℤ)` by a matrix of determinant `-1`. -/
@[simp]
theorem intersectionForm_singularHomologyMap_conjDisc (x y : framedBoundaryTorus.H) :
    framedBoundaryTorus.basis.orientation.intersectionForm
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap x)
        (ContinuousMap.singularHomologyMap ℤ 1
          (conjDisc.sets preimage_conjDisc_range_boundaryInclusion.symm).toContinuousMap y) =
      -framedBoundaryTorus.basis.orientation.intersectionForm x y := by
  -- `rw` cannot rewrite the left side: `singularHomologyMap` lands in the homology of the chain
  -- complex, which is `framedBoundaryTorus.H` only after unfolding `ofHomeomorph` and
  -- `singularHomologyFunctor`.
  refine (framedBoundaryTorus.intersectionForm_eq_coord _ _).trans ?_
  rw [coord_singularHomologyMap_conjDisc, coord_singularHomologyMap_conjDisc,
    FramedBoundaryTorus.intersectionForm_eq_coord]
  ring

end SolidTorus

end TauCeti
