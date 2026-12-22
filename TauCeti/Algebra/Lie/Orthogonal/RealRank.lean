/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.Orthogonal.Basic

import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.Orthogonal.Reindex
import TauCeti.Algebra.Lie.Orthogonal.Split

/-!
# The real rank of `𝔰𝔬(p, q)`

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔬(p, q)`, `p ≤ q`, `p + q ≥ 3`, the span `𝔞` of the
matrices `H_i = E_(i, e i) + E_(e i, i)` for an injection `e : p → q`
(`LieAlgebra.Orthogonal.splitCartanSubmodule`) is a maximal abelian subspace of `𝔭` of dimension
`p`. Every maximal abelian subspace of `𝔭` has dimension the real rank, so the real rank of
`𝔰𝔬(p, q)` is `p`. For `q ≤ p` exchange the two blocks (`LieAlgebra.Orthogonal.so'Comm`).

For `p + q ≤ 2` the Lie algebra `𝔰𝔬(p, q)` is abelian and has real rank `0`. This is
`min p q`, except for the one-dimensional `𝔰𝔬(1, 1)`, which is not semisimple.

## Main results

* `TauCeti.isLieAbelian_so'`: `𝔰𝔬(p, q)` is abelian for `p + q ≤ 2`.
* `TauCeti.realRank_so'`: the real rank of `𝔰𝔬(p, q)` is `min p q` unless `p = q = 1`.
* `TauCeti.realRank_so'_one_one`: the real rank of `𝔰𝔬(1, 1)` is `0`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- `𝔰𝔬(p, q)` is abelian for `p + q ≤ 2`, over a ring in which `2` is regular. The off-diagonal
entries of a product of two of its elements vanish, because the diagonals of the factors do and
there is no third index; the diagonal of the bracket vanishes because the bracket is in
`𝔰𝔬(p, q)`. -/
theorem isLieAbelian_so' {R : Type*} [CommRing R] (h2 : IsRegular (2 : R))
    (hpq : Fintype.card p + Fintype.card q ≤ 2) : IsLieAbelian (so' p q R) := by
  refine ⟨fun X Y ↦ Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
  by_cases hab : a = b
  · simpa [hab] using apply_self_of_mem_so' ⁅X, Y⁆.property h2 b
  have hmem (c : p ⊕ q) : c = a ∨ c = b := by
    by_contra! hc
    have := Finset.card_le_univ {c, a, b}
    rw [Finset.card_eq_three.mpr ⟨c, a, b, hc.1, hc.2, hab, rfl⟩, Fintype.card_sum] at this
    omega
  have hmul (Z W : so' p q R) : (Z.val * W.val) a b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases hmem c with rfl | rfl
    · rw [apply_self_of_mem_so' Z.property h2, zero_mul]
    · rw [apply_self_of_mem_so' W.property h2, mul_zero]
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, hmul, hmul, sub_zero,
    ZeroMemClass.coe_zero, Matrix.zero_apply]

/-- For `p ≤ q` and `p + q ≥ 3`, the real rank of `𝔰𝔬(p, q)` is `p`. -/
private theorem realRank_so'_of_card_le (hpq : 3 ≤ Fintype.card p + Fintype.card q)
    (h : Fintype.card p ≤ Fintype.card q) :
    realRank (so' p q ℝ) = Fintype.card p := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  rw [← (isMaximalAbelianInP_splitCartanSubmodule e.injective).finrank_eq_realRank
    (isCartanInvolution_restrictNegConjTranspose_so' hpq), finrank_splitCartanSubmodule]

/-- **The real rank of `𝔰𝔬(p, q)` is `min p q`**, unless `p = q = 1`. -/
theorem realRank_so' (h : ¬(Fintype.card p = 1 ∧ Fintype.card q = 1)) :
    realRank (so' p q ℝ) = min (Fintype.card p) (Fintype.card q) := by
  rcases le_or_gt 3 (Fintype.card p + Fintype.card q) with hpq | hpq
  · rcases le_total (Fintype.card p) (Fintype.card q) with hle | hle
    · rw [realRank_so'_of_card_le hpq hle, min_eq_left hle]
    · rw [realRank_congr (so'Comm p q ℝ), realRank_so'_of_card_le (by omega) hle,
        min_eq_right hle]
  · have := isLieAbelian_so' (R := ℝ) (.of_ne_zero two_ne_zero) (Nat.le_of_lt_succ hpq)
    rw [realRank_eq_zero_of_isLieAbelian]
    omega

/-- The real rank of the one-dimensional abelian Lie algebra `𝔰𝔬(1, 1)` is `0`, not `1`. -/
theorem realRank_so'_one_one (hp : Fintype.card p = 1) (hq : Fintype.card q = 1) :
    realRank (so' p q ℝ) = 0 :=
  have := isLieAbelian_so' (p := p) (q := q) (R := ℝ) (.of_ne_zero two_ne_zero) (by omega)
  realRank_eq_zero_of_isLieAbelian

end TauCeti
