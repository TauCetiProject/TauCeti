/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Determinant and trace of a positive operator

For a positive operator `A` on an inner product space of finite dimension `n` over `ℝ` or `ℂ`, the
determinant and the trace satisfy `n * (det A) ^ (1 / n) ≤ tr A`, with equality only for multiples
of the identity. This file reads the equality case for operators of determinant one.

## Main declarations

* `LinearMap.IsPositive.eq_one_of_re_det_eq_one_of_re_trace_le_finrank`: a positive operator of
  determinant one and trace at most `n` is the identity.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, §7.8.
-/

public section

open Module RCLike
open scoped ComplexOrder

/-- A positive operator on an `n`-dimensional inner product space whose determinant has real part
one and whose trace has real part at most `n` is the identity. -/
theorem LinearMap.IsPositive.eq_one_of_re_det_eq_one_of_re_trace_le_finrank {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (hdet : re A.det = 1)
    (htr : re (LinearMap.trace 𝕜 E A) ≤ finrank 𝕜 E) : A = 1 := by
  let b := stdOrthonormalBasis 𝕜 E
  let N := LinearMap.toMatrix b.toBasis b.toBasis A
  have hpos : N.PosSemidef := (LinearMap.posSemidef_toMatrix_iff b).2 hA
  have hNdet : N.det = A.det := LinearMap.det_toMatrix b.toBasis A
  have hNtr : N.trace = LinearMap.trace 𝕜 E A :=
    (LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis A).symm
  have hN : N = 1 := hpos.eq_one_of_re_det_eq_one_of_re_trace_le_card (by rw [hNdet, hdet])
    (by rwa [hNtr, Fintype.card_fin])
  exact (LinearMap.toMatrix b.toBasis b.toBasis).injective
    (hN.trans (LinearMap.toMatrix_one b.toBasis).symm)
