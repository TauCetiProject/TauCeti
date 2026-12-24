/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
public import Mathlib.Algebra.Group.Idempotent
import TauCeti.Algebra.Star.Pi

/-!
# The unitary of the neighbour lattice

Fix a commutative ring with involution `S`. The neighbour matrix is a unitary quasi-reflection
along an axis built from two marked basis vectors `e`, `e''`. The axis is
`ρ = e + star η · star j · e''`, where `j` is an idempotent with `j · star j = 0`, and the neighbour
matrix is

```text
γ = 1 + A · ρ ρ*,        A = j (π - 1) + star j (star (π⁻¹) - 1),
```

with `π` a unit. For `e ≠ e''` the axis has norm `ρ* ρ = 1`, and `1 + A` is a unitary scalar, so
`γ` lies in the unitary group (`TauCeti.ThetaLift.neighborMatrix_mem_unitaryGroup`). It fixes every
vector orthogonal to the axis.

In the application, `S` is the ring of finite adeles of a CM field, `j` is the idempotent cutting
out one place of each conjugate pair above a split rational prime `N = π · star π`, and `η` is a
unit of the integral finite adeles with `η · star η = -1`; the results here hold for arbitrary `η`.
The neighbour lattice, not defined here, is the image of the integral matrices under left
multiplication by `γ · diag(κ)`, with `κ` the row factors.

Unitarity of `γ` is the case `v = ρ`, `z = 1 + A` of
`Matrix.one_add_smul_vecMulVec_star_mem_unitaryGroup`.

## Main definitions

* `TauCeti.ThetaLift.neighborAxis`: the axis `ρ = e + star η · star j · e''`.
* `TauCeti.ThetaLift.neighborScalar`: the reflection coefficient
  `A = j (π - 1) + star j (star (π⁻¹) - 1)`.
* `TauCeti.ThetaLift.neighborMatrix`: the neighbour matrix `γ`, the quasi-reflection along `ρ` with
  coefficient `A`.

## Main results

* `TauCeti.ThetaLift.star_neighborAxis_dotProduct_self`: `ρ* ρ = 1`.
* `TauCeti.ThetaLift.neighborScalar_add_star_add_mul_star_eq_zero`: `A + star A + A · star A = 0`.
* `TauCeti.ThetaLift.neighborMatrix_mem_unitaryGroup`: `γ` is unitary.
* `TauCeti.ThetaLift.neighborMatrix_eq_one_add` and
  `TauCeti.ThetaLift.neighborMatrix_mulVec`: the rank-one form `γ = 1 + A · ρ ρ*` and its action
  `x ↦ x + A ⟨ρ, x⟩ ρ`.

## Provenance

The construction follows `New.Seesaw.neighbourAxis`, `New.Seesaw.neighbourMatrix` and
`New.Seesaw.latticeUnitary` in `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.ThetaLift

open Matrix

variable {ι S : Type*} [DecidableEq ι] [CommRing S] [StarRing S]

/-- The axis `ρ = e + star η · star j · e''` of the neighbour matrix: the basis vector
`e` together with the basis vector `e''` scaled by `star (η * j) = star η · star j`. -/
def neighborAxis (e e'' : ι) (η j : S) : ι → S :=
  Pi.single e 1 + Pi.single e'' (star (η * j))

theorem neighborAxis_def (e e'' : ι) (η j : S) :
    neighborAxis e e'' η j = Pi.single e 1 + Pi.single e'' (star (η * j)) :=
  (rfl)

/-- The coordinate of the axis at `e` is `1`. -/
@[simp]
theorem neighborAxis_apply_left {e e'' : ι} (hne : e ≠ e'') (η j : S) :
    neighborAxis e e'' η j e = 1 := by
  simp [neighborAxis_def, hne]

/-- The coordinate of the axis at `e''` is `star (η * j)`. -/
@[simp]
theorem neighborAxis_apply_right {e e'' : ι} (hne : e ≠ e'') (η j : S) :
    neighborAxis e e'' η j e'' = star (η * j) := by
  simp [neighborAxis_def, hne.symm]

/-- The coordinates of the axis away from `e` and `e''` vanish. -/
@[simp]
theorem neighborAxis_apply_of_ne {e e'' b : ι} (hb : b ≠ e) (hb'' : b ≠ e'') (η j : S) :
    neighborAxis e e'' η j b = 0 := by
  simp [neighborAxis_def, hb, hb'']

/-- The reflection coefficient `A = j (π - 1) + star j (star (π⁻¹) - 1)` of the neighbour matrix. -/
def neighborScalar (j : S) (π : Sˣ) : S :=
  j * ((π : S) - 1) + star j * (star ((↑π⁻¹ : S)) - 1)

theorem neighborScalar_def (j : S) (π : Sˣ) :
    neighborScalar j π = j * ((π : S) - 1) + star j * (star (↑π⁻¹ : S) - 1) :=
  (rfl)

variable [Fintype ι]

/-- The **neighbour matrix** `γ = 1 + A · ρ ρ*`, the quasi-reflection along the axis `ρ` with
coefficient `A` (`Matrix.unitaryTransvection` for the standard Hermitian form). See
`TauCeti.ThetaLift.neighborMatrix_mem_unitaryGroup` for its unitarity and
`TauCeti.ThetaLift.neighborMatrix_eq_one_add` for the rank-one form. The neighbour lattice, not
defined here, is the image of the integral matrices under left multiplication by `γ · diag(κ)`, with
`κ` the row factors. -/
def neighborMatrix (e e'' : ι) (η j : S) (π : Sˣ) : Matrix ι ι S :=
  (1 : Matrix ι ι S).unitaryTransvection (starRingEnd S) (neighborAxis e e'' η j)
    (neighborScalar j π)

/-- If `e ≠ e''` and `j * star j = 0`, the axis has norm `ρ* ρ = 1`, for every `η`. -/
theorem star_neighborAxis_dotProduct_self {e e'' : ι} (hne : e ≠ e'') {η j : S}
    (hjs : j * star j = 0) :
    star (neighborAxis e e'' η j) ⬝ᵥ neighborAxis e e'' η j = 1 := by
  have hw : star (star (η * j)) * star (η * j) = 0 := by
    rw [star_star, star_mul]
    linear_combination (η * star η) * hjs
  simp only [neighborAxis, star_add, Pi.star_single, star_one, add_dotProduct, dotProduct_add,
    single_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    mul_zero, mul_one, zero_add, add_zero]
  rw [hw, add_zero]

/-- For `j` idempotent with `j * star j = 0`, the reflection coefficient satisfies
`A + star A + A * star A = 0`; equivalently `1 + A` is a unitary scalar. -/
theorem neighborScalar_add_star_add_mul_star_eq_zero {j : S} (hj : IsIdempotentElem j)
    (hjs : j * star j = 0) (π : Sˣ) :
    neighborScalar j π + star (neighborScalar j π) +
      neighborScalar j π * star (neighborScalar j π) = 0 := by
  have hjj : j * j = j := hj.eq
  have hqq : star j * star j = star j := by rw [← star_mul, hjj]
  have hqp : star j * j = 0 := by rw [mul_comm]; exact hjs
  have hab : (π : S) * (↑π⁻¹ : S) = 1 := π.mul_inv
  have hac : star ((π : S)) * star ((↑π⁻¹ : S)) = 1 := by
    rw [← star_mul, π.inv_mul, star_one]
  simp only [neighborScalar, star_add, star_mul, star_sub, star_one, star_star]
  linear_combination
    j * hab + star j * hac +
      ((π : S) - 1) * (star (π : S) - 1) * hjs +
      ((π : S) - 1) * ((↑π⁻¹ : S) - 1) * hjj +
      (star (↑π⁻¹ : S) - 1) * (star (π : S) - 1) * hqq +
      (star (↑π⁻¹ : S) - 1) * ((↑π⁻¹ : S) - 1) * hqp

/-- The rank-one form of the neighbour matrix: `γ = 1 + A · ρ ρ*`. -/
theorem neighborMatrix_eq_one_add (e e'' : ι) (η j : S) (π : Sˣ) :
    neighborMatrix e e'' η j π =
      1 + neighborScalar j π •
        vecMulVec (neighborAxis e e'' η j) (star (neighborAxis e e'' η j)) := by
  rw [neighborMatrix, unitaryTransvection_def, vecMul_one, TauCeti.starRingEnd_comp_eq_star]

/-- The neighbour matrix is unitary: `γ* γ = 1`, so `γ ∈ U(n)`. -/
theorem neighborMatrix_mem_unitaryGroup {e e'' : ι} (hne : e ≠ e'') {η j : S}
    (hj : IsIdempotentElem j) (hjs : j * star j = 0) (π : Sˣ) :
    neighborMatrix e e'' η j π ∈ Matrix.unitaryGroup ι S := by
  have hA := neighborScalar_add_star_add_mul_star_eq_zero hj hjs π
  have hz : 1 + neighborScalar j π ∈ unitary S := by
    rw [Unitary.mem_iff, star_add, star_one]
    constructor <;> linear_combination hA
  rw [neighborMatrix_eq_one_add]
  simpa only [add_sub_cancel_left] using one_add_smul_vecMulVec_star_mem_unitaryGroup _
    (star_neighborAxis_dotProduct_self hne hjs) ⟨_, hz⟩

/-- The neighbour matrix acts by `x ↦ x + A ⟨ρ, x⟩ ρ`, fixing every vector orthogonal to the
axis `ρ`. -/
theorem neighborMatrix_mulVec (e e'' : ι) (η j : S) (π : Sˣ) (x : ι → S) :
    neighborMatrix e e'' η j π *ᵥ x =
      x + (neighborScalar j π * (star (neighborAxis e e'' η j) ⬝ᵥ x)) •
        neighborAxis e e'' η j := by
  rw [neighborMatrix, unitaryTransvection_mulVec, Matrix.one_mulVec,
    TauCeti.starRingEnd_comp_eq_star]

end TauCeti.ThetaLift
