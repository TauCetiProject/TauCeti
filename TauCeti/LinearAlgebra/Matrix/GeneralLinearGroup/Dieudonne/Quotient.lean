/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Dieudonne.Determinant

/-!
# Finite-rank quotients by the elementary subgroup over a division ring

Downstream of `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Dieudonne.Determinant`, this file
records the canonical finite-rank quotient isomorphism
`GL n D ⧸ TauCeti.elementarySubgroup n D ≃* Group.Abelianization Dˣ` for `2 ≤ Fintype.card n` and
its evaluations on cosets and generators.

## Main definitions

* `TauCeti.quotientElementarySubgroupDieudonneEquiv`: the canonical isomorphism
  `GL n D ⧸ TauCeti.elementarySubgroup n D ≃* Group.Abelianization Dˣ` for `2 ≤ Fintype.card n`.

## Main results

* `TauCeti.quotientElementarySubgroupDieudonneEquiv_mk`: evaluation on a coset `QuotientGroup.mk g`.
* `TauCeti.quotientElementarySubgroupDieudonneEquiv_symm_of`: the inverse sends
  `Group.Abelianization.of u` to the coset of `diagGL (Pi.mulSingle i u)`.

## References

* J. Dieudonné, *Les déterminants sur un corps non commutatif*, Bull. Soc. Math. France **71**
  (1943), 27–45, Theorem 1 (full quotient isomorphism for all `n ≥ 2`, including `GL₂(𝔽₂)`).
* E. Artin, *Geometric Algebra*, Interscience (1957), Chapter IV, §1–§2.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, GTM 147 (1994), §2.2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145 (2013), Chapter III,
  1.2.4 (which excludes rank two over `𝔽₂` for `[GLₙ(D), GLₙ(D)] = Eₙ(D)`), Example 1.3.5, and
  Exercise 1.2.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

/-! ## Finite-rank quotient by the elementary subgroup -/

/-- In rank at least two (including `GL₂(𝔽₂)`, as in Dieudonné (1943), Theorem 1; note Weibel
III.1.2.4 excludes `GL₂(𝔽₂)` only for the commutator subgroup), the Dieudonné determinant descends
to a canonical isomorphism `GL n D ⧸ elementarySubgroup n D ≃* Group.Abelianization Dˣ`. -/
def quotientElementarySubgroupDieudonneEquiv (n : Type*) [Fintype n] [DecidableEq n]
    (D : Type*) [DivisionRing D] (hn : 2 ≤ Fintype.card n) :
    GL n D ⧸ elementarySubgroup n D ≃* Group.Abelianization Dˣ :=
  haveI : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  QuotientGroup.liftEquiv (elementarySubgroup n D) dieudonneDet_surjective
    (ker_dieudonneDet hn).symm

/-- `TauCeti.quotientElementarySubgroupDieudonneEquiv` evaluates on a coset `QuotientGroup.mk g` as
`dieudonneDet n D g`. -/
@[simp]
theorem quotientElementarySubgroupDieudonneEquiv_mk {n : Type*} [Fintype n] [DecidableEq n]
    {D : Type*} [DivisionRing D] (hn : 2 ≤ Fintype.card n) (g : GL n D) :
    quotientElementarySubgroupDieudonneEquiv n D hn (QuotientGroup.mk g) =
      dieudonneDet n D g :=
  QuotientGroup.liftEquiv_mk (elementarySubgroup n D) _ _ g

/-- The inverse of `TauCeti.quotientElementarySubgroupDieudonneEquiv` sends
`Group.Abelianization.of u` to the coset of `diagGL (Pi.mulSingle i u)` at any index `i : n`. -/
theorem quotientElementarySubgroupDieudonneEquiv_symm_of {n : Type*} [Fintype n] [DecidableEq n]
    {D : Type*} [DivisionRing D] (hn : 2 ≤ Fintype.card n) (i : n) (u : Dˣ) :
    (quotientElementarySubgroupDieudonneEquiv n D hn).symm (Group.Abelianization.of u) =
      QuotientGroup.mk (diagGL (Pi.mulSingle i u)) := by
  rw [← dieudonneDet_diagGL_mulSingle i u,
    ← quotientElementarySubgroupDieudonneEquiv_mk hn, MulEquiv.symm_apply_apply]

end TauCeti

end
