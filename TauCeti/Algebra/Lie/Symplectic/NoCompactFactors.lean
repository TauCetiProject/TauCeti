/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Killing.CompactIdeal.NoCompactFactors
public import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.NoCompactFactors
import TauCeti.Algebra.Lie.Symplectic.Killing
import TauCeti.Algebra.Lie.Symplectic.Split

/-!
# `𝔰𝔭(2n, K)` has no compact factors

Let `K` be an ordered field, for instance `ℝ`. For the Cartan involution `θ X = -Xᵀ` of
`𝔰𝔭(2n, K)` and its diagonal matrices `𝔞`, no nonzero skew-symmetric matrix commutes with `𝔞`, so
`𝔰𝔭(2n, K)` has no compact factors (`LieEquiv.IsCartanInvolution.hasNoCompactFactors`).

## Main results

* `TauCeti.hasNoCompactFactors_sp`: `𝔰𝔭(2n, K)` has no compact factors.
-/

public section

open LieAlgebra LieAlgebra.Symplectic

namespace TauCeti

/-- `𝔰𝔭(2n, K)` has no compact factors, over an ordered field `K`, where `n` is the number of
elements of the index type `l`. When `l` is empty, `sp l K` is the zero Lie algebra, which has no
simple ideals. -/
@[simp]
theorem hasNoCompactFactors_sp {l : Type*} [Fintype l] [DecidableEq l] {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] : HasNoCompactFactors K (sp l K) :=
  isCartanInvolution_cartanInvolution.hasNoCompactFactors diagonalSubalgebra_le_cartanP
    (restrictedRootSpace_zero_inf_fixedSubalgebra_diagonalSubalgebra
      (IsRegular.of_ne_zero two_ne_zero))

end TauCeti
