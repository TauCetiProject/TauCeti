/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A Schur complement for two isotropic splittings

Let `S = (k, l, ι)` and `S' = (k', l', ι')` be isotropic splittings
(`TauCeti.IsotropicSplitting`) of the same hermitian Gram matrix `A`, along `p` and along `r`.
Suppose that `g m(a, 1) κ` carries the frame `k'` to `k' m`, where `m(a, 1)` is the Levi element
of `a ∈ GL_p(R)` for `S` and `m ∈ GL_r(R)`. If `Z k' = 1`, then `m = Z g m(a, 1) κ k'`, a sum of a
term in `a`, through the frame `k`, and a term in `a⁻¹`, through the rest of the splitting.

When `Z g k a = Z g k b` for some `b ∈ GL_p(R)`, the matrix `m` is the Schur complement of the
block `b⁻¹` in a square matrix of size `r + p` that contains `a` and `b` only through their
inverses. So `det m` is `det b` times the determinant of that matrix
(`TauCeti.IsotropicSplitting.det_fromBlocks_levi_eq`). Over the adeles this bounds `det m` by
`det b` when `a⁻¹` and `b⁻¹` stay in a compact set of matrices.

## Main results

* `TauCeti.IsotropicSplitting.det_fromBlocks_levi_eq`: the block matrix has determinant
  `(det b)⁻¹ det m`.

## Provenance

Adapted from the Schur complement step inside `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le`
in `grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the ring is the adele ring of a CM field and
`a` and `b` are powers of `2` at the infinite places; here the ring and `a`, `b` are arbitrary.
-/

public section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ n₀' p r : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₀'] [DecidableEq n₀'] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {A₀' : Matrix n₀' n₀' R}

/-- **The Schur complement of a Levi element between two splittings.** Let `S` and `S'` be
isotropic splittings of `A` along `p` and `r`, and let `Z k' = 1`. If `g m(a, 1) κ k' = k' m` and
`Z g k a = Z g k b`, then the block matrix below, which contains `a` and `b` only through `a⁻¹` and
`b⁻¹`, has determinant `(det b)⁻¹ det m`. -/
theorem det_fromBlocks_levi_eq (S : IsotropicSplitting A A₀ p) (S' : IsotropicSplitting A A₀' r)
    {Z : Matrix r n R} (hZ : Z * S'.k = 1) (g κ : Matrix n n R) {a b : GL p R} {m : GL r R}
    (hm : g * ((S.levi (a, 1) : GL n R) : Matrix n n R) * κ * S'.k = S'.k * (m : Matrix r r R))
    (hb : Z * g * S.k * (a : Matrix p p R) = Z * g * S.k * (b : Matrix p p R)) :
    (Matrix.fromBlocks
      (Z * g * (S.l * ((a⁻¹ : GL p R) : Matrix p p R)ᴴ * S.lCoord + S.ι * S.ιCoord) * κ * S'.k)
      (Z * g * S.k) (-S.kCoord * κ * S'.k) ((b⁻¹ : GL p R) : Matrix p p R)).det =
      ((GeneralLinearGroup.det b)⁻¹ : Rˣ) * (GeneralLinearGroup.det m : Rˣ) := by
  have hm_eq : (m : Matrix r r R) =
      Z * g * (S.l * ((a⁻¹ : GL p R) : Matrix p p R)ᴴ * S.lCoord + S.ι * S.ιCoord) * κ * S'.k -
        Z * g * S.k * (b : Matrix p p R) * (-S.kCoord * κ * S'.k) := by
    rw [← Matrix.one_mul (m : Matrix r r R), ← hZ, Matrix.mul_assoc, ← hm]
    simp only [S.val_levi, OneMemClass.coe_one, Units.val_one, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, ← Matrix.mul_assoc, hb, Matrix.coe_units_inv, Matrix.neg_mul,
      Matrix.mul_neg, sub_neg_eq_add]
    abel
  rw [Matrix.det_fromBlocks₂₂, invOf_units, inv_inv, ← hm_eq, ← GeneralLinearGroup.val_det_apply,
    ← GeneralLinearGroup.val_det_apply, map_inv]

end TauCeti.IsotropicSplitting
