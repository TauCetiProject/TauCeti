/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic

/-!
# The antidiagonal hermitian space

Let `K` be a commutative ring with an involution `σ`. The **antidiagonal hermitian space** of rank
`N` is `K^N` with the form `∑ i, σ (x i) * y (N - 1 - i)`, whose Gram matrix in the standard basis
has ones on the antidiagonal and zeros elsewhere. The basis vectors `e i` and `e (N - 1 - i)` form a
hyperbolic pair, and if `N` is odd the middle basis vector has norm one.

## Main definitions

* `TauCeti.SignedHermitianSpace.antidiagonal σ N`: the antidiagonal hermitian space.

## Main statements

* `TauCeti.SignedHermitianSpace.antidiagonal_form_apply`: the form in coordinates.
* `TauCeti.SignedHermitianSpace.antidiagonal_form_single_single`: its values on multiples of basis
  vectors.
-/

public section

namespace TauCeti.SignedHermitianSpace

variable {K : Type*} [CommRing K] (σ : K →+* K) (N : ℕ)

private theorem toLinearMapₛₗ₂'_submatrix_rev_apply (x y : Fin N → K) :
    Matrix.toLinearMapₛₗ₂' K σ (RingHom.id K) ((1 : Matrix (Fin N) (Fin N) K).submatrix id Fin.rev)
      x y = ∑ i, σ (x i) * y i.rev := by
  simp only [Matrix.toLinearMapₛₗ₂'_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    smul_eq_mul, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i.rev (fun j _ hj ↦ ?_) (by simp)]
  · simp
  · rw [ite_eq_right fun h ↦ hj (by rw [h, Fin.rev_rev]), mul_zero, mul_zero]

variable [RingHomInvPair σ σ]

/-- The **antidiagonal hermitian space** of rank `N`: the module `K^N` with the form
`∑ i, σ (x i) * y (N - 1 - i)`. -/
def antidiagonal : SignedHermitianSpace K (Fin N → K) σ 1 where
  form := Matrix.toLinearMapₛₗ₂' K σ (RingHom.id K) ((1 : Matrix _ _ K).submatrix id Fin.rev)
  form_swap x y := by
    rw [one_smul, toLinearMapₛₗ₂'_submatrix_rev_apply, toLinearMapₛₗ₂'_submatrix_rev_apply, map_sum,
      ← Equiv.sum_comp Fin.revPerm]
    simp [mul_comm]
  separatingLeft x hx := by
    ext i
    have h := hx (Pi.single i.rev 1)
    rw [toLinearMapₛₗ₂'_submatrix_rev_apply, Finset.sum_eq_single i (by simp_all) (by simp)] at h
    simpa [RingHomInvPair.comp_apply_eq₂] using congrArg σ h

/-- The antidiagonal form in coordinates. -/
theorem antidiagonal_form_apply (x y : Fin N → K) :
    (antidiagonal σ N).form x y = ∑ i, σ (x i) * y i.rev :=
  toLinearMapₛₗ₂'_submatrix_rev_apply σ N x y

/-- The antidiagonal form on multiples of basis vectors: `e i` pairs to `1` with `e (N - 1 - i)` and
to `0` with the other basis vectors. -/
@[simp]
theorem antidiagonal_form_single_single (i j : Fin N) (a b : K) :
    (antidiagonal σ N).form (Pi.single i a) (Pi.single j b) = if j = i.rev then σ a * b else 0 := by
  rw [antidiagonal_form_apply, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Pi.single_apply, eq_comm]

end TauCeti.SignedHermitianSpace
