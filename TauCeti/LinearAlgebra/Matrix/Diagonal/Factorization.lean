/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- Non-public: diagonal-matrix-unit multiplication identities.
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Unipotent factorizations from two-sided diagonal factorizations

If a square matrix `ε` over a field `K` admits a two-sided factorization
`ε = k * diagonal d * k'` with `k, k' : GL n K`, `d j = 0`, and `d i ≠ 0`, then every conjugated
elementary matrix `1 + k * single i j c * k⁻¹` can be written in the form `1 + ε * Y * (1 - ε)`
(`Matrix.exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul`).

## Provenance

Extracted from the unipotent factorization step of
`New.Variety.exists_eq_one_add_mul_mul_and_map_trace_ne_zero` in
`src/Lib/GaloisRep/Main/CuspidalTypes.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated for an arbitrary field `K` and two-sided diagonal
factorization.
-/

public section

namespace Matrix

/-- If `ε = k * diagonal d * k'` over a field `K` with `d j = 0` and `d i ≠ 0`, then for every
`c : K` the conjugated elementary matrix `1 + k * single i j c * k⁻¹` has the form
`1 + ε * Y * (1 - ε)`. -/
theorem exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {ε : Matrix n n K} {k k' : GL n K} {d : n → K}
    (hε : ε = k.val * diagonal d * k'.val) {i j : n} (hj : d j = 0) (hi : d i ≠ 0) (c : K) :
    ∃ Y : Matrix n n K, 1 + k.val * Matrix.single i j c * k⁻¹.val = 1 + ε * Y * (1 - ε) := by
  let s : Matrix n n K := Matrix.single i j ((d i)⁻¹ * c)
  have hs_diag : s * diagonal d = 0 := by
    simp [s, TauCeti.single_mul_diagonal, hj]
  have hdiag_s : diagonal d * s = Matrix.single i j c := by
    simp [s, TauCeti.diagonal_mul_single, hi]
  refine ⟨k'⁻¹.val * s * k⁻¹.val, ?_⟩
  have h1 : (k.val * diagonal d * k'.val) * (k'⁻¹.val * s * k⁻¹.val) =
      k.val * (diagonal d * s) * k⁻¹.val := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have h2 : (k.val * (diagonal d * s) * k⁻¹.val) * (k.val * diagonal d * k'.val) = 0 := by
    have hassoc : (k.val * (diagonal d * s) * k⁻¹.val) * (k.val * diagonal d * k'.val) =
        k.val * diagonal d * (s * diagonal d) * k'.val := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [hassoc, hs_diag, Matrix.mul_zero, Matrix.zero_mul]
  rw [← hdiag_s, hε, h1, mul_sub, mul_one, h2, sub_zero]

end Matrix
