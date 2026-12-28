/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank

import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.Symplectic.Killing
import TauCeti.Algebra.Lie.Symplectic.Split

/-!
# The real rank of `𝔰𝔭(2n, ℝ)`

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔭(2n, ℝ)`, the diagonal matrices `diag(D, -D)` are a
maximal abelian subspace `𝔞` of `𝔭` of dimension `n`. Every such subspace has the real rank as its
dimension, so the real rank of `𝔰𝔭(2n, ℝ)` is `n`.

## Main results

* `TauCeti.realRank_sp`: the real rank of `𝔰𝔭(2n, ℝ)` is `n`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.Symplectic Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- **The real rank of `𝔰𝔭(2n, ℝ)` is `n`**: the diagonal matrices `diag(D, -D)` are a maximal
abelian subspace of `𝔭` of dimension `n`. -/
theorem realRank_sp {l : Type*} [Fintype l] [DecidableEq l] :
    realRank (sp l ℝ) = Fintype.card l := by
  have h2 : IsRegular (2 : ℝ) := .of_ne_zero two_ne_zero
  have h𝔞 := isMaximalAbelianInP_diagonalSubalgebra (l := l) h2
  have hθ := isCartanInvolution_cartanInvolution (l := l) (K := ℝ)
  rw [← h𝔞.finrank_eq_realRank hθ]
  exact finrank_diagonalSubalgebra

end TauCeti
