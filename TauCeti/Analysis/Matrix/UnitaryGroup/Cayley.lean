/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Analysis.Matrix.SelfAdjoint
import TauCeti.Topology.Instances.Matrix

/-!
# The Cayley transform from Hermitian matrices to the unitary group

The Cayley transform `H ↦ (1 + i H) (1 - i H)⁻¹` maps the Hermitian matrices to the unitary group.
This file bundles it as a map `Matrix.UnitaryGroup.cayley` between these two types, built on the
matrix formula `Matrix.cayley`: it is continuous, injective, compatible with unitary conjugation,
and its range consists of the unitary matrices without the eigenvalue `-1`. For a Hermitian matrix
with eigenvalues `x₁, …, xₙ`, the squared modulus of `det (1 - i H)`, which appears in the density
of Haar measure in these coordinates, is `∏ⱼ (1 + xⱼ²)`.

## Main definitions

* `Matrix.UnitaryGroup.cayley`: the Cayley transform of a Hermitian matrix, in the unitary group.

## Main results

* `Matrix.UnitaryGroup.continuous_cayley`: the Cayley transform is continuous.
* `Matrix.UnitaryGroup.cayley_injective`, `Matrix.UnitaryGroup.range_cayley`: the Cayley transform
  is a bijection from the Hermitian matrices onto the unitary matrices `U` with `1 + U` invertible.
* `Matrix.UnitaryGroup.cayley_selfAdjointConj`: the Cayley transform commutes with conjugation by
  a unitary matrix.
* `Matrix.UnitaryGroup.normSq_det_one_sub_I_smul_selfAdjointConj_diagonal`:
  `|det (1 - i H)|² = ∏ⱼ (1 + xⱼ²)` for `H = V diag(x) V⁻¹`.

## References

* L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society (1963), Chapter III.
-/

public section

noncomputable section

open Complex Matrix Set TauCeti

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Cayley transform** `(1 + i H) (1 - i H)⁻¹` of a Hermitian matrix `H`, as an element of
the unitary group. -/
def cayley (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) : unitaryGroup ι ℂ :=
  ⟨Matrix.cayley H, IsHermitian.cayley_mem_unitaryGroup H.property⟩

/-- As a matrix, `Matrix.UnitaryGroup.cayley H` is the Cayley transform `Matrix.cayley H`. -/
@[simp]
theorem coe_cayley (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    (cayley H : Matrix ι ι ℂ) = Matrix.cayley H := (rfl)

/-- The Cayley transform of the zero matrix is the identity. -/
@[simp]
theorem cayley_zero : cayley (0 : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) = 1 :=
  Subtype.ext <| by simp

/-- The Cayley transform of Hermitian matrices is continuous. -/
@[fun_prop]
theorem continuous_cayley :
    Continuous (cayley : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) → unitaryGroup ι ℂ) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_cayley, cayley_def]
  exact Continuous.mul (by fun_prop) (Continuous.matrix_inv (by fun_prop) fun H ↦
    (IsHermitian.isUnit_det_one_sub_I_smul H.property).ne_zero)

/-- **Naturality of the Cayley transform**: conjugating a Hermitian matrix by a unitary matrix `V`
conjugates its Cayley transform by `V`. -/
theorem cayley_selfAdjointConj (V : unitaryGroup ι ℂ)
    (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    cayley (selfAdjointConj V H) = V * cayley H * V⁻¹ := by
  refine Subtype.ext ?_
  have h := Matrix.cayley_conj (mem_unitaryGroup_iff.1 V.property)
    (mem_unitaryGroup_iff'.1 V.property) (H : Matrix ι ι ℂ)
  simpa only [coe_cayley, coe_selfAdjointConj_apply, ← star_eq_conjTranspose, ← Unitary.star_eq_inv,
    Submonoid.coe_mul, Unitary.coe_star] using h

/-- The Cayley transform of Hermitian matrices is injective. -/
theorem cayley_injective : Function.Injective
    (cayley : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) → unitaryGroup ι ℂ) := fun H K h ↦ by
  refine Subtype.ext ?_
  rw [← IsHermitian.inverseCayley_cayley H.property, ← coe_cayley, h, coe_cayley,
    IsHermitian.inverseCayley_cayley K.property]

/-- The Cayley transforms of the Hermitian matrices are the unitary matrices `U` with `1 + U`
invertible, that is, without the eigenvalue `-1`. -/
theorem range_cayley :
    range (cayley : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) → unitaryGroup ι ℂ) =
      {U : unitaryGroup ι ℂ | IsUnit (1 + (U : Matrix ι ι ℂ)).det} := by
  ext U
  refine ⟨?_, fun hU ↦ ⟨⟨inverseCayley U, isHermitian_inverseCayley U.property⟩,
    Subtype.ext (cayley_inverseCayley hU)⟩⟩
  rintro ⟨H, rfl⟩
  exact isUnit_det_one_add_cayley _

/-- For the Hermitian matrix `H = V diag(x) V⁻¹` with eigenvalues `x`, the squared modulus of
`det (1 - i H)` is `∏ⱼ (1 + xⱼ²)`. A power of its inverse is the density of Haar measure in Cayley
coordinates (`Matrix.UnitaryGroup.lintegral_haarProb_eq_lintegral_cayley`). -/
theorem normSq_det_one_sub_I_smul_selfAdjointConj_diagonal {n : ℕ} (V : unitaryGroup (Fin n) ℂ)
    (x : Fin n → ℝ) :
    normSq (1 - I • (selfAdjointConj V (selfAdjointDiagonal x) :
      Matrix (Fin n) (Fin n) ℂ)).det = ∏ j, (1 + x j ^ 2) := by
  have hdiag : 1 - I • diagonal (fun j ↦ (x j : ℂ)) = diagonal fun j ↦ 1 - I * x j := by
    simp only [← diagonal_one, ← diagonal_smul, diagonal_sub, Pi.smul_apply, smul_eq_mul]
  calc
    _ = normSq ((Unitary.toUnits V).val * (1 - I • diagonal fun j ↦ (x j : ℂ)) *
          (Unitary.toUnits V)⁻¹.val).det := by
      simp [Matrix.mul_sub, Matrix.sub_mul, ← star_eq_conjTranspose]
    _ = normSq (diagonal fun j ↦ 1 - I * (x j : ℂ)).det := by rw [det_units_conj, hdiag]
    _ = ∏ j, (1 + x j ^ 2) := by simp [normSq_apply, sq]

end Matrix.UnitaryGroup
