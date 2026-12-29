/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.IndefiniteUnitary
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.IndefiniteUnitary.Cartan
import TauCeti.Algebra.Lie.IndefiniteUnitary.Reindex
import TauCeti.Algebra.Lie.IndefiniteUnitary.Split

/-!
# The real rank of `𝔰𝔲(p, q)`

For the Cartan involution `θ X = -Xᴴ` of `𝔰𝔲(p, q)` and an injection `e : p → q`, the span of the
matrices `E_(i, e i) + E_(e i, i)` (`TauCeti.splitSuCartan`) is a maximal abelian subspace of `𝔭`
of dimension `p`. So the real rank is `p` for `p ≤ q`
(`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`), and for `q ≤ p` one exchanges the two blocks
(`TauCeti.specialIndefiniteUnitaryLieAlgebraComm`).

## Main results

* `TauCeti.realRank_specialIndefiniteUnitaryLieAlgebra`: the real rank of `𝔰𝔲(p, q)` is
  `min p q`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private theorem realRank_specialIndefiniteUnitaryLieAlgebra_of_card_le
    (h : Fintype.card p ≤ Fintype.card q) :
    realRank (specialIndefiniteUnitaryLieAlgebra p q) = Fintype.card p := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  rw [← (isMaximalAbelianInP_splitSuCartan e.injective).finrank_eq_realRank
    isCartanInvolution_restrictNegConjTranspose_specialIndefiniteUnitaryLieAlgebra,
    finrank_splitSuCartan]

/-- **The real rank of `𝔰𝔲(p, q)` is `min p q`.** -/
theorem realRank_specialIndefiniteUnitaryLieAlgebra :
    realRank (specialIndefiniteUnitaryLieAlgebra p q) =
      min (Fintype.card p) (Fintype.card q) := by
  rcases le_total (Fintype.card p) (Fintype.card q) with h | h
  · rw [realRank_specialIndefiniteUnitaryLieAlgebra_of_card_le h, min_eq_left h]
  · rw [realRank_congr (specialIndefiniteUnitaryLieAlgebraComm p q),
      realRank_specialIndefiniteUnitaryLieAlgebra_of_card_le h, min_eq_right h]

end TauCeti
