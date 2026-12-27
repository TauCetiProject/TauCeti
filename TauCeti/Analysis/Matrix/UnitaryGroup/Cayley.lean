/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Analysis.Matrix.SelfAdjoint
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The Cayley transform from Hermitian matrices to the unitary group

The Cayley transform `H ↦ (1 + i H) (1 - i H)⁻¹` maps the Hermitian matrices to the unitary group.
This file bundles it as a map `selfAdjoint.cayley` between these two types, built on the
matrix formula `Matrix.cayley`: it is continuous, injective, compatible with unitary conjugation,
and its range consists of the unitary matrices without the eigenvalue `-1`. Up to a sign it sends
the real diagonal matrix `diag(x)` to `diag(e^{iθ})` for the angles `θⱼ = π + 2 arctan xⱼ`. For a
Hermitian matrix with eigenvalues `x₁, …, xₙ`, the squared modulus of `det (1 - i H)`, which
appears in the density of Haar measure in these coordinates, is `∏ⱼ (1 + xⱼ²)`.

## Main definitions

* `selfAdjoint.cayley`: the Cayley transform of a Hermitian matrix, in the unitary group.

## Main results

* `selfAdjoint.continuous_cayley`: the Cayley transform is continuous.
* `selfAdjoint.cayley_injective`, `selfAdjoint.range_cayley`: the Cayley transform is a bijection
  from the Hermitian matrices onto the unitary matrices `U` with `1 + U` invertible.
* `selfAdjoint.cayley_selfAdjointConj`: the Cayley transform commutes with conjugation by a unitary
  matrix.
* `selfAdjoint.neg_cayley_selfAdjointDiagonal`: minus the Cayley transform of a real diagonal
  matrix is the diagonal unitary matrix at the Cayley angles.
* `Matrix.UnitaryGroup.normSq_det_one_sub_I_smul_selfAdjointConj_diagonal`:
  `|det (1 - i H)|² = ∏ⱼ (1 + xⱼ²)` for `H = V diag(x) V⁻¹`.

## References

* L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society (1963), Chapter III.
-/

public section

noncomputable section

open Complex Matrix Matrix.UnitaryGroup Set TauCeti

namespace selfAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Cayley transform** `(1 + i H) (1 - i H)⁻¹` of a Hermitian matrix `H`, as an element of
the unitary group. -/
def cayley (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) : unitaryGroup ι ℂ :=
  ⟨Matrix.cayley H, IsHermitian.cayley_mem_unitaryGroup H.property⟩

/-- As a matrix, `selfAdjoint.cayley H` is the Cayley transform `Matrix.cayley H`. -/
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

/-- A unitary matrix `U` is the Cayley transform of a Hermitian matrix exactly when `1 + U` is
invertible, that is, when `-1` is not an eigenvalue of `U`. -/
theorem mem_range_cayley {U : unitaryGroup ι ℂ} :
    U ∈ range (cayley : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) → unitaryGroup ι ℂ) ↔
      IsUnit (1 + (U : Matrix ι ι ℂ)).det := by
  refine ⟨?_, fun hU ↦ ⟨⟨inverseCayley U, isHermitian_inverseCayley U.property⟩,
    Subtype.ext ?_⟩⟩
  · rintro ⟨H, rfl⟩
    rw [coe_cayley]
    exact isUnit_det_one_add_cayley _
  · rw [coe_cayley]
    exact cayley_inverseCayley hU

/-- The Cayley transforms of the Hermitian matrices are the unitary matrices `U` with `1 + U`
invertible, that is, without the eigenvalue `-1`. -/
theorem range_cayley :
    range (cayley : selfAdjoint.submodule ℝ (Matrix ι ι ℂ) → unitaryGroup ι ℂ) =
      {U : unitaryGroup ι ℂ | IsUnit (1 + (U : Matrix ι ι ℂ)).det} :=
  Set.ext fun _ ↦ mem_range_cayley

/-- Minus the Cayley transform of a real diagonal matrix `diag(x)` is the diagonal unitary matrix
with the entries `e^{iθⱼ}` at the Cayley angles `θⱼ = π + 2 arctan xⱼ`. -/
theorem neg_cayley_selfAdjointDiagonal {n : ℕ} (x : Fin n → ℝ) :
    -cayley (selfAdjointDiagonal x) =
      unitaryTorusHom (Fin n) fun j ↦ Circle.exp (cayleyAngle (x j)) := by
  have h (t : ℝ) : (Circle.exp (cayleyAngle t) : ℂ) = -exp (↑(2 * Real.arctan t) * I) := by
    rw [Circle.coe_exp, cayleyAngle_def, ofReal_add, add_mul, exp_add, exp_pi_mul_I, neg_one_mul]
  refine Subtype.ext ?_
  simp only [Unitary.coe_neg, coe_cayley, coe_selfAdjointDiagonal, coe_unitaryTorusHom, h]
  exact (congrArg _ (cayley_diagonal_ofReal x)).trans (diagonal_neg _)

end selfAdjoint

/-- For the Hermitian matrix `H = V diag(x) V⁻¹` with eigenvalues `x`, the squared modulus of
`det (1 - i H)` is `∏ⱼ (1 + xⱼ²)`. A power of its inverse is the density of Haar measure in Cayley
coordinates (`TauCeti.lintegral_haarProb_unitaryGroup_eq_lintegral_cayley`). -/
theorem Matrix.UnitaryGroup.normSq_det_one_sub_I_smul_selfAdjointConj_diagonal {n : ℕ}
    (V : unitaryGroup (Fin n) ℂ) (x : Fin n → ℝ) :
    normSq (1 - I • (selfAdjointConj V (selfAdjointDiagonal x) :
      Matrix (Fin n) (Fin n) ℂ)).det = ∏ j, (1 + x j ^ 2) := by
  have hH : (selfAdjointConj V (selfAdjointDiagonal x) : Matrix (Fin n) (Fin n) ℂ).IsHermitian :=
    (selfAdjointConj V (selfAdjointDiagonal x)).property
  -- The eigenvalues of `V diag(x) V⁻¹` are the entries of `x`, in some order.
  have hroots : ((selfAdjointConj V (selfAdjointDiagonal x) :
      Matrix (Fin n) (Fin n) ℂ)).charpoly.roots = Finset.univ.val.map fun j ↦ (x j : ℂ) := by
    rw [← roots_charpoly_diagonal,
      ← charpoly_unitary_conj (diagonal fun j ↦ (x j : ℂ)) (star V), Unitary.coe_star, star_star,
      star_eq_conjTranspose, coe_selfAdjointConj_apply, coe_selfAdjointDiagonal]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [hH.roots_charpoly_eq_eigenvalues] at hroots
  have hprod := congrArg (fun s ↦ (s.map fun z : ℂ ↦ 1 + z.re ^ 2).prod) hroots
  simp only [Multiset.map_map, Function.comp_def, Finset.prod_map_val,
    RCLike.ofReal_eq_complex_ofReal, ofReal_re] at hprod
  rw [hH.normSq_det_one_sub_I_smul, hprod]
