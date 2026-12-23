/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Isotropic frames and isotropic shears

Let `R` be a ring with an involution `star`, and write `x* = xᴴ` for the conjugate transpose. An
`m × n` matrix `x` is an **isotropic frame** if `x* x = 0`, that is its columns span a totally
isotropic subspace of `Rᵐ` for the standard hermitian form. If `R` has an element `ε` with
`conj ε · ε = -1` and `2 |n| ≤ |m|`, there is such a frame with entries in `{0, 1, ε}`, `n` of whose
rows form the identity matrix (`TauCeti.exists_isotropic_frame`).

For a skew element `z` (`conj z = -z`) of a commutative ring and an isotropic frame `x`, the matrix
`1 + z x x*` is unitary, with inverse `1 - z x x*`
(`TauCeti.one_add_smul_mul_conjTranspose_mem_unitaryGroup`). These **isotropic shears** are the
unipotent elements of the unitary group along the totally isotropic subspace spanned by `x`.

## Main definitions

* `TauCeti.isotropicShear`: the isotropic shear `1 + z x x*` as an element of the unitary subgroup
  of `GL m R`.

## Main results

* `TauCeti.exists_isotropic_frame`: for `ε` with `conj ε · ε = -1` and `2 |n| ≤ |m|`, an `m × n`
  isotropic frame with entries in `{0, 1, ε}`, `n` of whose rows form the identity matrix.
* `TauCeti.one_add_smul_mul_conjTranspose_mem_unitaryGroup`: `1 + z x x*` is unitary.
* `TauCeti.coe_isotropicShear`: the matrix of the isotropic shear is `1 + z x x*`.

## Attribution

Adapted from `New.SiegelWeil.isotropicShear` and `New.SiegelWeil.conjTranspose_mul_isotropicShear`
in `src/Lib/SiegelWeil/RallisInner/DualDatum.lean`, and the frame from a step of
`New.SiegelWeil.exists_integral_isotropic_frame` in `src/Lib/SiegelWeil/RallisInner/Doubling.lean`,
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`, which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} {m n : Type*} [Fintype m] [Fintype n]

/-- **An isotropic frame.** If `conj ε · ε = -1` and `2 |n| ≤ |m|`, there is an `m × n` matrix
`x` with entries in `{0, 1, ε}` and `x* x = 0`, some `n` of whose rows form the identity matrix. -/
theorem exists_isotropic_frame [Ring R] [StarRing R] [DecidableEq n] {ε : R}
    (hε : star ε * ε = -1) (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n R, (∀ i j, x i j = 0 ∨ x i j = 1 ∨ x i j = ε) ∧ xᴴ * x = 0 ∧
      ∃ u : n ↪ m, ∀ i, x (u i) = Pi.single i 1 := by
  classical
  -- column `j` has `1` in row `ι (inl j)`, `ε` in row `ι (inr j)` and `0` elsewhere
  obtain ⟨ι⟩ : Nonempty (n ⊕ n ↪ m) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_sum]; omega)
  have h_ne (j k : n) : ι (.inl j) ≠ ι (.inr k) := fun h ↦ by simpa using ι.injective h
  let x : Matrix m n R := of fun r j ↦
    (if r = ι (.inl j) then 1 else 0) + (if r = ι (.inr j) then ε else 0)
  refine ⟨x, fun r j ↦ ?_, ?_, Function.Embedding.inl.trans ι, fun i ↦ funext fun j ↦ ?_⟩
  · by_cases h₁ : r = ι (.inl j)
    · subst h₁
      simp [x, h_ne]
    · by_cases h₂ : r = ι (.inr j) <;> simp [x, h₁, h₂]
  · -- Distinct columns have disjoint supports, and a column has norm `1 + conj ε · ε = 0`.
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [x, Matrix.mul_apply, add_mul, mul_add, Finset.sum_add_distrib, apply_ite star,
        ite_mul, mul_ite, h_ne, hε]
    · simp [x, Matrix.mul_apply, add_mul, mul_add, Finset.sum_add_distrib, apply_ite star,
        ite_mul, mul_ite, h_ne, Ne.symm (h_ne _ _), Ne.symm hjk]
  · simp [x, Pi.single_apply, h_ne, eq_comm]

variable [CommRing R] [StarRing R] [DecidableEq m]

/-- **Isotropic shears are unitary.** If `conj z = -z` and `x* x = 0`, then `1 + z x x*` lies in
the unitary group. -/
theorem one_add_smul_mul_conjTranspose_mem_unitaryGroup {z : R} (hz : star z = -z)
    {x : Matrix m n R} (hx : xᴴ * x = 0) : 1 + z • (x * xᴴ) ∈ unitaryGroup m R := by
  -- `x x*` is hermitian with square `x (x* x) x* = 0`
  have h_sq : z • (x * xᴴ) * (z • (x * xᴴ)) = 0 := by
    rw [smul_mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx, Matrix.zero_mul,
      Matrix.mul_zero, smul_zero]
  have h_adj : star (1 + z • (x * xᴴ)) = 1 - z • (x * xᴴ) := by
    rw [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_mul, conjTranspose_conjTranspose, hz, neg_smul, sub_eq_add_neg]
  rw [mem_unitaryGroup_iff, h_adj, add_mul, one_mul, mul_sub, mul_one, h_sq, sub_zero,
    sub_add_cancel]

/-- The **isotropic shear** `1 + z x x*`, for `conj z = -z` and an isotropic frame `x`
(`x* x = 0`), as an element of the unitary subgroup of `GL m R`. -/
def isotropicShear {z : R} (hz : star z = -z) {x : Matrix m n R} (hx : xᴴ * x = 0) :
    unitarySubgroup (GL m R) :=
  ⟨⟨1 + z • (x * xᴴ), star (1 + z • (x * xᴴ)),
      mem_unitaryGroup_iff.1 (one_add_smul_mul_conjTranspose_mem_unitaryGroup hz hx),
      mem_unitaryGroup_iff'.1 (one_add_smul_mul_conjTranspose_mem_unitaryGroup hz hx)⟩,
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2
      (one_add_smul_mul_conjTranspose_mem_unitaryGroup hz hx)⟩

/-- The matrix of `isotropicShear hz hx` is `1 + z x x*`. -/
@[simp]
theorem coe_isotropicShear {z : R} (hz : star z = -z) {x : Matrix m n R} (hx : xᴴ * x = 0) :
    (((isotropicShear hz hx : unitarySubgroup (GL m R)) : GL m R) : Matrix m m R) =
      1 + z • (x * xᴴ) :=
  -- the characteristic lemma of the definition, which is not exposed
  (rfl)

end TauCeti
