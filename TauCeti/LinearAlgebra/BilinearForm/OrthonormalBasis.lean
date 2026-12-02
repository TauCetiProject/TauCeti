/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthonormal bases of a bilinear form

A basis `b` is orthonormal for a bilinear form `B` when the matrix of `B` in `b` is the identity,
`LinearMap.toMatrix₂ b b B = 1`. This file records the two facts that make such a basis useful
without an inner-product-space structure:

* the coordinates of a vector are its pairings with the basis,
  `b.repr x i = B x (b i) = B (b i) x`
  (`LinearMap.BilinForm.repr_apply_eq_apply_basis`,
  `LinearMap.BilinForm.repr_apply_eq_basis_apply`);
* the matrix of a `B`-adjoint is the transpose: if `B (f x) y = B x (g y)`, then
  `(toMatrix b b f)ᵀ = toMatrix b b g` (`LinearMap.IsAdjointPair.transpose_toMatrix`).

Such bases exist for every positive definite symmetric bilinear form on a finite-dimensional real
vector space (`LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one`): normalize an orthogonal basis
(`LinearMap.BilinForm.exists_orthogonal_basis`) by the square roots of its positive self-pairings.
In such a basis, endomorphisms preserving `B` have orthogonal matrices, and a group of
endomorphisms closed under `B`-adjoints becomes a transpose-stable group of matrices.
-/

public section

open Module Matrix

namespace LinearMap.BilinForm

section CommRing

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm R M} {b : Basis ι R M}

/-- In a basis in which `B` has the identity matrix, `B` pairs two basis vectors to `1` or `0`. -/
private theorem apply_basis_basis_of_toMatrix₂_eq_one (hb : LinearMap.toMatrix₂ b b B = 1)
    (i j : ι) : B (b i) (b j) = if i = j then 1 else 0 := by
  rw [← LinearMap.toMatrix₂_apply b b B i j, hb, Matrix.one_apply]

/-- In a basis in which `B` has the identity matrix, the `i`-th coordinate of `x` is
`B x (b i)`. -/
theorem repr_apply_eq_apply_basis (hb : LinearMap.toMatrix₂ b b B = 1) (x : M) (i : ι) :
    b.repr x i = B x (b i) := by
  calc b.repr x i = ∑ j, b.repr x j * B (b j) (b i) := by
        simp [apply_basis_basis_of_toMatrix₂_eq_one hb]
    _ = B x (b i) := by
        conv_rhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- In a basis in which `B` has the identity matrix, the `i`-th coordinate of `x` is
`B (b i) x`. -/
theorem repr_apply_eq_basis_apply (hb : LinearMap.toMatrix₂ b b B = 1) (x : M) (i : ι) :
    b.repr x i = B (b i) x := by
  calc b.repr x i = ∑ j, B (b i) (b j) * b.repr x j := by
        simp [apply_basis_basis_of_toMatrix₂_eq_one hb]
    _ = B (b i) x := by
        conv_rhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

end CommRing

/-- **Orthonormal bases.** A positive definite symmetric bilinear form on a finite-dimensional
real vector space has a basis in which its matrix is the identity. -/
theorem exists_basis_toMatrix₂_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, LinearMap.toMatrix₂ b b B = 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := exists_orthogonal_basis (isSymm_iff.mp hB)
  have hd (i) : 0 < B (v i) (v i) := by
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using hpos (v i) (v.ne_zero i)
  -- Rescale each vector of the orthogonal basis by the inverse square root of its square.
  let u : Fin (finrank ℝ V) → ℝˣ := fun i ↦ Units.mk0 (√(B (v i) (v i)))⁻¹
    (inv_ne_zero (Real.sqrt_pos.mpr (hd i)).ne')
  refine ⟨v.unitsSMul u, ?_⟩
  ext i j
  rw [LinearMap.toMatrix₂_apply, Matrix.one_apply]
  simp only [Basis.unitsSMul_apply, u, Units.smul_def, Units.val_mk0, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd i).le, inv_mul_cancel₀ (hd i).ne']
  · rw [(LinearMap.BilinForm.iIsOrtho_def.mp hv) i j hij, mul_zero, mul_zero]

end LinearMap.BilinForm

namespace LinearMap.IsAdjointPair

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm R M} {b : Basis ι R M} {f g : Module.End R M}

/-- **Adjoints are transposes in an orthonormal basis.** If `B (f x) y = B x (g y)` for all `x`
and `y`, and `B` has the identity matrix in the basis `b`, then the matrix of `g` in `b` is the
transpose of that of `f`. -/
theorem transpose_toMatrix (h : LinearMap.IsAdjointPair B B f g)
    (hb : LinearMap.toMatrix₂ b b B = 1) :
    (LinearMap.toMatrix b b f)ᵀ = LinearMap.toMatrix b b g := by
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.BilinForm.repr_apply_eq_apply_basis hb, h (b i) (b j),
    LinearMap.BilinForm.repr_apply_eq_basis_apply hb]

end LinearMap.IsAdjointPair
