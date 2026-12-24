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

Fix a commutative ring with involution `S`. A *neighbour* of the standard lattice over a split
place is obtained by a single unitary quasi-reflection along an isotropic axis built from two marked
basis vectors `e`, `e''`. The axis is `ρ = e + star η · star j · e''`, where `η` is a unit with
`η · star η = -1` (a fourth root of unity supplies one over a CM field) and `j` is the idempotent
cutting out the places on one side of the split place, so that `j · star j = 0`. The neighbour
matrix is the quasi-reflection

```text
γ = 1 + A · ρ ρ*,        A = j (π - 1) + star j (star (π⁻¹) - 1),
```

with `π` a unit (the uniformiser idele of the split place). Because `ρ* ρ = 1` and `1 + A` is a
unitary scalar, `γ` lies in the unitary group (`TauCeti.ThetaLift.neighborMatrix_mem_unitaryGroup`):
it carries the standard lattice `Ôⁿ` to the neighbour lattice while fixing everything orthogonal to
the axis.

The two defining identities are
`TauCeti.ThetaLift.neighborAxis_star_dotProduct_self` (`ρ* ρ = 1`, from the orthogonality
`j · star j = 0`) and `TauCeti.ThetaLift.neighborScalar_add_star_add_mul_star_eq_zero`
(`A + star A + A · star A = 0`, equivalently `1 + A` unitary, from `j` idempotent and `π` a unit).
The
unitarity of `γ` then reuses the quasi-reflection isometry lemma
`Matrix.star_unitaryTransvection_mul_mul_self_of_eq_zero`.

## Main definitions

* `TauCeti.ThetaLift.neighborAxis`: the isotropic axis `ρ = e + star η · star j · e''`.
* `TauCeti.ThetaLift.neighborScalar`: the reflection coefficient
  `A = j (π - 1) + star j (star (π⁻¹) - 1)`.
* `TauCeti.ThetaLift.neighborMatrix`: the neighbour matrix `γ`, a unitary quasi-reflection along
  `ρ` with coefficient `A`.

## Main results

* `TauCeti.ThetaLift.neighborAxis_star_dotProduct_self`: `ρ* ρ = 1`.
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

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] [StarRing S]

/-- The isotropic axis `ρ = e + star η · star j · e''` of the neighbour matrix: the basis vector
`e` together with the basis vector `e''` scaled by `star (η * j) = star η · star j`. -/
def neighborAxis (e e'' : ι) (η j : S) : ι → S :=
  Pi.single e 1 + Pi.single e'' (star (η * j))

/-- The reflection coefficient `A = j (π - 1) + star j (star (π⁻¹) - 1)` of the neighbour matrix. -/
def neighborScalar (j : S) (π : Sˣ) : S :=
  j * ((π : S) - 1) + star j * (star ((↑π⁻¹ : S)) - 1)

/-- The **neighbour matrix** `γ = 1 + A · ρ ρ*`, the unitary quasi-reflection along the axis `ρ`
with coefficient `A` (`Matrix.unitaryTransvection` for the standard Hermitian form). It carries the
standard lattice to the neighbour lattice; see `TauCeti.ThetaLift.neighborMatrix_mem_unitaryGroup`
for its unitarity and `TauCeti.ThetaLift.neighborMatrix_eq_one_add` for the rank-one form. -/
def neighborMatrix (e e'' : ι) (η j : S) (π : Sˣ) : Matrix ι ι S :=
  (1 : Matrix ι ι S).unitaryTransvection (starRingEnd S) (neighborAxis e e'' η j)
    (neighborScalar j π)

/-- The axis has `ρ* ρ = 1` for the standard Hermitian form: the `e''`-term contributes
`(η · j)(star η · star j) = η · star η · j · star j`, which vanishes by the orthogonality
`j · star j = 0`, leaving the norm of `e`. (The value of `η` is immaterial here.) -/
theorem neighborAxis_star_dotProduct_self {e e'' : ι} (hne : e ≠ e'') {η j : S}
    (hjs : j * star j = 0) :
    star (neighborAxis e e'' η j) ⬝ᵥ neighborAxis e e'' η j = 1 := by
  have hw : star (star (η * j)) * star (η * j) = 0 := by
    rw [star_star, star_mul]
    linear_combination (η * star η) * hjs
  simp only [neighborAxis, star_add, Pi.star_single, star_one, add_dotProduct, dotProduct_add,
    single_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    mul_zero, mul_one, zero_add, add_zero]
  rw [hw, add_zero]

/-- The reflection coefficient satisfies `A + star A + A · star A = 0`; equivalently `1 + A` is a
unitary scalar. This is where `j * j = j`, `j · star j = 0` and `π · π⁻¹ = 1` enter. -/
theorem neighborScalar_add_star_add_mul_star_eq_zero {j : S} (hj : IsIdempotentElem j)
    (hjs : j * star j = 0) (π : Sˣ) :
    neighborScalar j π + star (neighborScalar j π) +
      neighborScalar j π * star (neighborScalar j π) = 0 := by
  have hjj : j * j = j := hj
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

/-- The neighbour matrix is unitary: `γ* γ = 1`, so `γ ∈ U(n)`. -/
theorem neighborMatrix_mem_unitaryGroup {e e'' : ι} (hne : e ≠ e'') {η j : S}
    (hj : IsIdempotentElem j) (hjs : j * star j = 0) (π : Sˣ) :
    neighborMatrix e e'' η j π ∈ Matrix.unitaryGroup ι S := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hρ : star (neighborAxis e e'' η j) ⬝ᵥ neighborAxis e e'' η j = 1 :=
    neighborAxis_star_dotProduct_self hne hjs
  have h := star_unitaryTransvection_mul_mul_self_of_eq_zero (A := (1 : Matrix ι ι S))
    (v := neighborAxis e e'' η j) (a := neighborScalar j π) isHermitian_one
    (by rw [Matrix.one_mulVec, hρ, mul_one]
        exact neighborScalar_add_star_add_mul_star_eq_zero hj hjs π)
  rw [Matrix.mul_one] at h
  exact h

/-- The rank-one form of the neighbour matrix: `γ = 1 + A · ρ ρ*`. -/
theorem neighborMatrix_eq_one_add (e e'' : ι) (η j : S) (π : Sˣ) :
    neighborMatrix e e'' η j π =
      1 + neighborScalar j π •
        vecMulVec (neighborAxis e e'' η j) (star (neighborAxis e e'' η j)) := by
  rw [show neighborMatrix e e'' η j π = (1 : Matrix ι ι S).unitaryTransvection (starRingEnd S)
        (neighborAxis e e'' η j) (neighborScalar j π) from rfl,
    unitaryTransvection_def, vecMul_one, TauCeti.starRingEnd_comp_eq_star]

/-- The neighbour matrix acts by `x ↦ x + A ⟨ρ, x⟩ ρ`, fixing every vector orthogonal to the
axis `ρ`. -/
theorem neighborMatrix_mulVec (e e'' : ι) (η j : S) (π : Sˣ) (x : ι → S) :
    neighborMatrix e e'' η j π *ᵥ x =
      x + (neighborScalar j π * (star (neighborAxis e e'' η j) ⬝ᵥ x)) •
        neighborAxis e e'' η j := by
  rw [show neighborMatrix e e'' η j π = (1 : Matrix ι ι S).unitaryTransvection (starRingEnd S)
        (neighborAxis e e'' η j) (neighborScalar j π) from rfl,
    unitaryTransvection_mulVec, Matrix.one_mulVec, TauCeti.starRingEnd_comp_eq_star]

end TauCeti.ThetaLift
