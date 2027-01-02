/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GeneratingVector.Hurwitz

/-!
# Hurwitz's bound and equality case for generating vectors

For a group `G` with a generating vector `v : GenVector G σ` of hyperbolic signature `σ`, Hurwitz's
bound gives `|G| ≤ 84 (g - 1)` for the rational genus `g = genusOfOrder σ |G|`, where `|G|` denotes
`Nat.card G`; for an infinite group both sides are `0`.  For a finite group, equality holds exactly
for the signature `σ = (0; 2, 3, 7)`.  The equality criterion is stated only for finite groups: for
an infinite group both sides are `0` for every signature, so equality carries no information about
`σ`.  These are the generating-vector forms of
`TauCeti.Signature.natCast_le_eighty_four_mul_genusOfOrder_sub_one` and
`TauCeti.Signature.natCast_eq_eighty_four_mul_genusOfOrder_sub_one_iff`; the signature-level
statements and the large-action classification are in
`TauCeti.GroupTheory.GeneratingVector.Hurwitz`.

The numerical bounds on the quotient genus and the number of branch points are stated for
signatures and generating vectors in `TauCeti.GroupTheory.GeneratingVector.Signature`; the period
bound `GenVector.m_le_natCard` is in `TauCeti.GroupTheory.GeneratingVector.Basic`; and the
finiteness of realized data in a given genus is in
`TauCeti.GroupTheory.GeneratingVector.Finiteness`.

## Main results

* `TauCeti.GenVector.card_le_hurwitz`: Hurwitz's bound `|G| ≤ 84 (g - 1)` for a generating vector
  of hyperbolic signature, for an arbitrary group `G`, with `|G| = Nat.card G`; for an infinite
  group both sides are `0`.
* `TauCeti.GenVector.card_eq_hurwitz_iff`: for a finite group, equality holds exactly for the
  signature `(0; 2, 3, 7)`; no hyperbolicity hypothesis is needed, since equality forces
  `μ(σ) = 1/42`.

## References

* A. Hurwitz, *Über algebraische Gebilde mit eindeutigen Transformationen in sich*, Math. Ann. 41
  (1893), 403–442.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., Graduate Texts in Mathematics 71,
  Springer, 1992, Chapter V.1.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3.
-/

public section

namespace TauCeti

namespace GenVector

/-- **Hurwitz's bound for generating vectors.**  A group `G` with a generating vector of
hyperbolic signature `σ` satisfies `Nat.card G ≤ 84 (g - 1)` for the rational genus
`g = genusOfOrder σ (Nat.card G)`; for an infinite group both sides are `0`. -/
theorem card_le_hurwitz {G : Type*} [Group G] {σ : Signature} (_v : GenVector G σ)
    (hσ : σ.IsHyperbolic) :
    (Nat.card G : ℚ) ≤ 84 * (σ.genusOfOrder (Nat.card G) - 1) :=
  σ.natCast_le_eighty_four_mul_genusOfOrder_sub_one hσ (Nat.card G)

/-- **Equality in Hurwitz's bound.**  A finite group `G` with a generating vector of signature
`σ` satisfies `Nat.card G = 84 (g - 1)` for the rational genus `g = genusOfOrder σ (Nat.card G)`
exactly for the signature `(0; 2, 3, 7)`.  No hyperbolicity hypothesis is needed: equality forces
`μ(σ) = 1/42`. -/
theorem card_eq_hurwitz_iff {G : Type*} [Group G] [Finite G] {σ : Signature}
    (_v : GenVector G σ) :
    (Nat.card G : ℚ) = 84 * (σ.genusOfOrder (Nat.card G) - 1) ↔
      σ.h = 0 ∧ σ.periods = [2, 3, 7] :=
  σ.natCast_eq_eighty_four_mul_genusOfOrder_sub_one_iff (Nat.card_pos (α := G))

end GenVector

end TauCeti
