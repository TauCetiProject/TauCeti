/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictScalars
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Complex.RootPairing

/-!
# The real rank of `𝔰𝔩_n(ℂ)` viewed as a real Lie algebra

For the Cartan involution `θ X = -Xᴴ` of `𝔰𝔩_{r+1}(ℂ)` viewed as a real Lie algebra
(`TauCeti.slComplexReal`), the real trace-zero diagonal matrices `𝔞` are a maximal abelian subspace
of `𝔭` of dimension `r`, so the real rank is `r`
(`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`). The complex trace-zero diagonal matrices are
an abelian subalgebra of real dimension `2r`, but only `𝔞` lies in `𝔭`.

## Main results

* `TauCeti.realRank_slComplexReal`: the real rank of `𝔰𝔩_{r+1}(ℂ)` viewed as real is `r`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra

namespace TauCeti

/-- **The real rank of `𝔰𝔩_{r+1}(ℂ)`, viewed as a real Lie algebra, is `r`**: the real trace-zero
diagonal matrices are a maximal abelian subspace of `𝔭` of dimension `r`. -/
theorem realRank_slComplexReal (r : ℕ) : realRank (slComplexReal (Fin (r + 1))) = r := by
  rw [← isMaximalAbelianInP_slComplexRealDiagonal.finrank_eq_realRank
      isCartanInvolution_slComplexNegConjTranspose,
    finrank_slComplexRealDiagonal]

end TauCeti
