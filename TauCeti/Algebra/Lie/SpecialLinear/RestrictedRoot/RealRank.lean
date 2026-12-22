/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.ComplexRank
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic

import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing

/-!
# The real rank of `𝔰𝔩_n(ℝ)`

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔩_{r+1}(ℝ)`, the trace-zero diagonal matrices `𝔞` are a
maximal abelian subspace of `𝔭` with `𝔪 = 0`
(`TauCeti.restrictedRootSpace_zero_inf_fixedSubalgebra_specialLinearDiagonal`). So `𝔞` attains the
real rank (`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank_of_eq_bot`), and the real rank of
`𝔰𝔩_{r+1}(ℝ)` is `dim 𝔞 = r`.

## Main results

* `TauCeti.realRank_sl`: the real rank of `𝔰𝔩_{r+1}(ℝ)` is `r`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Module

namespace TauCeti

/-- **The real rank of `𝔰𝔩_{r+1}(ℝ)` is `r`**: the trace-zero diagonal matrices are a maximal
abelian subspace of `𝔭` of dimension `r` with `𝔪 = 0`. -/
theorem realRank_sl (r : ℕ) : realRank (sl (Fin (r + 1)) ℝ) = r := by
  rw [← isMaximalAbelianInP_specialLinearDiagonal.finrank_eq_realRank_of_eq_bot
      isCartanInvolution_cartanInvolution
      restrictedRootSpace_zero_inf_fixedSubalgebra_specialLinearDiagonal,
    finrank_eq_card_basis (specialLinearCorootBasis r ℝ), Fintype.card_fin]

end TauCeti
