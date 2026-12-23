/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing

/-!
# The real rank of `𝔰𝔩_n(ℝ)`

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔩_{r+1}(ℝ)`, the trace-zero diagonal matrices `𝔞` are a
maximal abelian subspace of `𝔭`, so the real rank of `𝔰𝔩_{r+1}(ℝ)` is `dim 𝔞 = r`
(`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`).

## Main results

* `TauCeti.realRank_sl`: the real rank of `𝔰𝔩_{r+1}(ℝ)` is `r`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Module

namespace TauCeti

/-- **The real rank of `𝔰𝔩_{r+1}(ℝ)` is `r`**: the trace-zero diagonal matrices are a maximal
abelian subspace of `𝔭` of dimension `r`. -/
theorem realRank_sl (r : ℕ) : realRank (sl (Fin (r + 1)) ℝ) = r := by
  rw [← isMaximalAbelianInP_specialLinearDiagonal.finrank_eq_realRank
      isCartanInvolution_cartanInvolution,
    finrank_eq_card_basis (specialLinearCorootBasis r ℝ), Fintype.card_fin]

end TauCeti
