/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Signature
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.InvSqrtTwo

/-!
# Archimedean frames of graded Gram matrices

On `X ⊕ Fin s`, the graded Gram matrix `TauCeti.gradedGram X s N` is the identity on `X` and
antidiagonal on a string of length `s`, with `-N` at the middle vector of an odd string. Over the
infinite adeles of a CM field, for `N` a positive real, it is carried to the diagonal matrix of any
sign vector with exactly `(s + 1) / 2` entries `-1` by an invertible matrix: the explicit frame
`TauCeti.gradedFrame`, with the self-adjoint real scalings `1/√2` and `1/√N`, followed by a
permutation of the coordinates
(`TauCeti.exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul`). This is the
archimedean frame of a hermitian space whose Gram matrix is graded, in the sense of
`TauCeti.FramedHermitianSpace`.

## Main results

* `TauCeti.exists_star_mul_gradedGram_mul_eq_diagonal_sign`: the archimedean frame.

## References

The adelic form of `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC), which is stated at one complex place; the complex form is
`TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign`.
-/

public section

open Matrix NumberField

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- **Archimedean frames of the graded Gram matrix.** Let `E` be a CM field, `N` a positive real
and `ε : X ⊕ Fin s → ℤˣ` a sign vector with exactly `(s + 1) / 2` entries `-1`. Some invertible
matrix `y` over the infinite adeles of `E` satisfies `y* gradedGram X s N y = diag(ε)`. -/
theorem exists_star_mul_gradedGram_mul_eq_diagonal_sign {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} {N : ℝ} (hN : 0 < N) {ε : X ⊕ Fin s → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (s + 1) / 2) :
    ∃ y : GL (X ⊕ Fin s) (InfiniteAdeleRing E),
      star (y : Matrix (X ⊕ Fin s) (X ⊕ Fin s) (InfiniteAdeleRing E)) *
          gradedGram X s (infiniteAdeleOfReal E N) * y =
        diagonal fun i ↦ ((ε i : ℤ) : InfiniteAdeleRing E) := by
  have ht : 2 * infiniteAdeleOfReal E (√2)⁻¹ ^ 2 = 1 := by
    have h := infiniteAdeleOfReal_inv_sqrt_sq_mul E (zero_lt_two' ℝ)
    rwa [map_ofNat, mul_comm] at h
  have hr := infiniteAdeleOfReal_inv_sqrt_sq_mul E hN
  obtain ⟨e, he⟩ := exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul
    (star_infiniteAdeleOfReal E _) (star_infiniteAdeleOfReal E _) ht hr hε
  refine ⟨((isUnit_submatrix_equiv (Equiv.refl _) e).2 (isUnit_gradedFrame ht hr)).unit, ?_⟩
  rwa [IsUnit.unit_spec, Equiv.coe_refl, star_eq_conjTranspose]

end TauCeti
