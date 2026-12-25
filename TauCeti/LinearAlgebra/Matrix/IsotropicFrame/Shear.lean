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
`1 + z x x*` is unitary (`TauCeti.one_add_smul_mul_conjTranspose_mem_unitaryGroup`); its adjoint
`star (1 + z x x*) = 1 - z x x*` is its inverse. These **isotropic shears** are unipotent elements
of the unitary group, trivial modulo the span of `x`. For a fixed frame `x` the parameter is
additive: the shear by `0` is `1`, the shears by `z` and `z′` multiply to the shear by `z + z′`,
and the inverse of the shear by `z` is the shear by `-z` (`TauCeti.isotropicShear_inv`).

For a frame isotropic for a general hermitian form `J`, the central unipotents
`1 + k (M - Mᴴ) kᴴ J` of `TauCeti/LinearAlgebra/Matrix/IsotropicFrame/Centre.lean` play the same
role; the shears here are the scalar family for the standard form `J = 1`.

## Main definitions

* `TauCeti.isotropicShear`: the isotropic shear `1 + z x x*` as an element of the unitary subgroup
  of `GL m R`.

## Main results

* `TauCeti.exists_isotropic_frame`: for `ε` with `conj ε · ε = -1` and `2 |n| ≤ |m|`, an `m × n`
  isotropic frame with entries in `{0, 1, ε}`, `n` of whose rows form the identity matrix.
* `TauCeti.one_add_smul_mul_conjTranspose_mem_unitaryGroup`: `1 + z x x*` is unitary.
* `TauCeti.coe_isotropicShear`: the matrix of the isotropic shear is `1 + z x x*`.
* `TauCeti.isotropicShear_zero`, `TauCeti.isotropicShear_mul`, `TauCeti.isotropicShear_inv`: the
  shear by `0` is `1`, and the shears along `x` multiply by adding their parameters.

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

/-- The shear by `0` is the identity. -/
@[simp]
theorem isotropicShear_zero (hz : star (0 : R) = -0) {x : Matrix m n R} (hx : xᴴ * x = 0) :
    isotropicShear hz hx = 1 :=
  Subtype.ext <| Units.ext <| by simp

/-- **Shears along a frame are additive in the parameter**: the shears by `z` and `z′` along the
same isotropic frame `x` multiply to the shear by `z + z′`. -/
theorem isotropicShear_mul {z z' : R} (hz : star z = -z) (hz' : star z' = -z')
    {x : Matrix m n R} (hx : xᴴ * x = 0) :
    isotropicShear hz hx * isotropicShear hz' hx =
      isotropicShear (z := z + z') (by rw [star_add, hz, hz', neg_add]) hx := by
  -- `x x*` squares to `x (x* x) x* = 0`
  have h_sq : x * xᴴ * (x * xᴴ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hx, Matrix.zero_mul, Matrix.mul_zero]
  refine Subtype.ext <| Units.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, coe_isotropicShear, add_mul, mul_add, one_mul,
    mul_one, smul_mul_smul_comm, h_sq, smul_zero, add_zero, add_smul]
  abel

/-- The inverse of the shear by `z` is the shear by `-z`. -/
@[simp]
theorem isotropicShear_inv {z : R} (hz : star z = -z) {x : Matrix m n R} (hx : xᴴ * x = 0) :
    (isotropicShear hz hx)⁻¹ = isotropicShear (z := -z) (by rw [star_neg, hz]) hx := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [isotropicShear_mul]
  exact Subtype.ext <| Units.ext <| by simp

end TauCeti
