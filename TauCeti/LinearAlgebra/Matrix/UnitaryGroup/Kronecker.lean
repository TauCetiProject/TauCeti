/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker product homomorphisms of unitary groups

For sesquilinear forms with Gram matrices `S` (invertible, with inverse `K`, i.e., `S * K = 1`)
and `T` over a commutative star semiring `R`, the contragredient-tensor action
`(g, h) ↦ (x ↦ h x g⁻¹)` on matrices is represented in product-basis coordinates by the Kronecker
product `h ⊗ₖ (g⁻¹)ᵀ`, which preserves the tensor-product form `T ⊗ₖ Kᵀ`. This is the dual-pair
homomorphism `U(S) × U(T) →* U(T ⊗ₖ Kᵀ)` used in the construction of theta lifts for unitary dual
pairs; diagonal scalar isometries `(λ • 1, λ • 1)` (with `star λ * λ = 1`) lie in its kernel.

## Main definitions

* `Matrix.unitaryGroupOf.dualPairHom`: the group homomorphism
  `unitaryGroupOf S × unitaryGroupOf T →* unitaryGroupOf (T ⊗ₖ Kᵀ)` sending
  `(g, h) ↦ h ⊗ₖ (g⁻¹)ᵀ`.

## Main results

* `Matrix.mul_mul_conjTranspose_kronecker_mul_mul_conjTranspose`: a Kronecker product of
  conjugates is the conjugate by the Kronecker product.
* `Matrix.star_kronecker_mul_kronecker_mul_kronecker`: `(a ⊗ b)* (B ⊗ C) (a ⊗ b)` is
  `(a* B a) ⊗ (b* C b)`.
* `Matrix.kroneckerHom_mem_unitaryGroupOf`: the Kronecker product of elements of
  `unitaryGroupOf T` and `unitaryGroupOf S` lies in `unitaryGroupOf (T ⊗ₖ S)`.
* `Matrix.unitaryGroupOf.coe_dualPairHom`, `Matrix.unitaryGroupOf.coe_val_dualPairHom`:
  coercion lemmas unfolding `dualPairHom` to `GeneralLinearGroup.kroneckerHom` and `⊗ₖ`.

## Provenance

Adapted from `New.U.kroneckerHom` in `src/Lib/Weil/DualPair/Kronecker.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over
TauCeti's `Matrix.unitaryGroupOf`, `Matrix.GeneralLinearGroup.kroneckerHom`, and
`Matrix.GeneralLinearGroup.inverseTranspose`, and generalized from commutative star rings to
commutative star semirings.
-/

public section

open scoped Kronecker

namespace Matrix

/-- A Kronecker product of conjugates is the conjugate by the Kronecker product. -/
theorem mul_mul_conjTranspose_kronecker_mul_mul_conjTranspose {R m n p q : Type*}
    [CommSemiring R] [StarMul R] [Fintype m] [Fintype n] (U₁ : Matrix p m R) (A : Matrix m m R)
    (U₂ : Matrix q n R) (B : Matrix n n R) :
    (U₁ * A * U₁ᴴ) ⊗ₖ (U₂ * B * U₂ᴴ) = (U₁ ⊗ₖ U₂) * (A ⊗ₖ B) * (U₁ ⊗ₖ U₂)ᴴ := by
  simp only [conjTranspose_kronecker, mul_kronecker_mul]

variable {R m n : Type*} [CommSemiring R] [StarRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- Conjugating a Kronecker product of forms by a Kronecker product of matrices:
`(a ⊗ b)* (B ⊗ C) (a ⊗ b) = (a* B a) ⊗ (b* C b)`. -/
theorem star_kronecker_mul_kronecker_mul_kronecker (a B : Matrix m m R) (b C : Matrix n n R) :
    star (a ⊗ₖ b) * (B ⊗ₖ C) * (a ⊗ₖ b) = (star a * B * a) ⊗ₖ (star b * C * b) := by
  simp only [star_eq_conjTranspose]
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The Kronecker product of an element of `unitaryGroupOf T` and an element of
`unitaryGroupOf S` preserves the Kronecker product form `T ⊗ₖ S`. -/
theorem kroneckerHom_mem_unitaryGroupOf {T : Matrix m m R} {S : Matrix n n R}
    {h : GL m R} {g : GL n R} (hh : h ∈ unitaryGroupOf T) (hg : g ∈ unitaryGroupOf S) :
    GeneralLinearGroup.kroneckerHom (h, g) ∈ unitaryGroupOf (T ⊗ₖ S) := by
  rw [mem_unitaryGroupOf_iff, GeneralLinearGroup.coe_kroneckerHom,
    star_kronecker_mul_kronecker_mul_kronecker, mem_unitaryGroupOf_iff.mp hh,
    mem_unitaryGroupOf_iff.mp hg]

namespace unitaryGroupOf

/-- For `S * K = 1` and any form `T`, the dual-pair Kronecker homomorphism
`unitaryGroupOf S × unitaryGroupOf T →* unitaryGroupOf (T ⊗ₖ Kᵀ)` sending `(g, h)` to
`h ⊗ₖ (g⁻¹)ᵀ`. -/
def dualPairHom {S K : Matrix n n R} {T : Matrix m m R} (hSK : S * K = 1) :
    unitaryGroupOf S × unitaryGroupOf T →* unitaryGroupOf (T ⊗ₖ Kᵀ) :=
  (GeneralLinearGroup.kroneckerHom.comp
    (((unitaryGroupOf T).subtype.prodMap
      (GeneralLinearGroup.inverseTranspose.toMonoidHom.comp (unitaryGroupOf S).subtype)).comp
      (MulEquiv.prodComm (M := unitaryGroupOf S) (N := unitaryGroupOf T)).toMonoidHom)).codRestrict
    _ fun p ↦ kroneckerHom_mem_unitaryGroupOf p.2.property
      (inverseTranspose_mem_unitaryGroupOf hSK p.1.property)

/-- The underlying element of `GL (m × n) R` of `unitaryGroupOf.dualPairHom`. -/
@[simp]
theorem coe_dualPairHom {S K : Matrix n n R} {T : Matrix m m R} (hSK : S * K = 1)
    (p : unitaryGroupOf S × unitaryGroupOf T) :
    (dualPairHom hSK p : GL (m × n) R) =
      GeneralLinearGroup.kroneckerHom (p.2.val, GeneralLinearGroup.inverseTranspose p.1.val) :=
  (rfl)

/-- The underlying matrix of `unitaryGroupOf.dualPairHom` is `h ⊗ₖ (g⁻¹)ᵀ`. -/
theorem coe_val_dualPairHom {S K : Matrix n n R} {T : Matrix m m R} (hSK : S * K = 1)
    (p : unitaryGroupOf S × unitaryGroupOf T) :
    ((dualPairHom hSK p : GL (m × n) R) : Matrix (m × n) (m × n) R) =
      (p.2.val : Matrix m m R) ⊗ₖ ((p.1.val⁻¹ : GL n R) : Matrix n n R)ᵀ := by
  rw [coe_dualPairHom, GeneralLinearGroup.coe_kroneckerHom,
    GeneralLinearGroup.coe_inverseTranspose]

end unitaryGroupOf

end Matrix
