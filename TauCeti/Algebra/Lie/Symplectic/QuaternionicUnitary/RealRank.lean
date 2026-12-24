/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.Cartan
import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.Reindex
import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.Split

/-!
# The real rank of `𝔰𝔭(p, q)`

For the Cartan involution `θ X = -Xᴴ` of `𝔰𝔭(p, q)` and an injection `e : p → q`, the span of the
matrices `diag(H_i, -H_i)`, `H_i = E_(i, e i) + E_(e i, i)` (`TauCeti.splitSpCartan`), is a maximal
abelian subspace of `𝔭` of dimension `p`. So the real rank is `p` for `p ≤ q`
(`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`), and for `q ≤ p` one exchanges `p` and `q`
(`TauCeti.quaternionicUnitaryLieAlgebraComm`).

## Main results

* `TauCeti.realRank_quaternionicUnitaryLieAlgebra`: the real rank of `𝔰𝔭(p, q)` is `min p q`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private theorem realRank_quaternionicUnitaryLieAlgebra_of_card_le
    (h : Fintype.card p ≤ Fintype.card q) :
    realRank (quaternionicUnitaryLieAlgebra p q) = Fintype.card p := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  rw [← (isMaximalAbelianInP_splitSpCartan e.injective).finrank_eq_realRank
    (isCartanInvolution_restrictNegConjTranspose_quaternionicUnitaryLieAlgebra p q),
    finrank_splitSpCartan]

/-- **The real rank of `𝔰𝔭(p, q)` is `min p q`.** -/
theorem realRank_quaternionicUnitaryLieAlgebra :
    realRank (quaternionicUnitaryLieAlgebra p q) = min (Fintype.card p) (Fintype.card q) := by
  rcases le_total (Fintype.card p) (Fintype.card q) with h | h
  · rw [realRank_quaternionicUnitaryLieAlgebra_of_card_le h, min_eq_left h]
  · rw [realRank_congr (quaternionicUnitaryLieAlgebraComm p q),
      realRank_quaternionicUnitaryLieAlgebra_of_card_le h, min_eq_right h]

end TauCeti
