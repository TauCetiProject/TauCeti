/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Domain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Intersection numbers of boundary chains at crossings

Sarkar's index formulas for Whitney polygons in Heegaard multi-diagrams involve the intersection
numbers `∂_a D · ∂_b E` of the parts of the boundaries of two domains on two curve families `a`
and `b`. The two `1`-chains may have endpoints at the crossings of `a` and `b`, so Sarkar averages
the intersection numbers of the four small diagonal translates of the first chain with the second.
At a crossing this contributes the sum of the coefficients of `∂_a D` on the two `a`-arcs there
times the sum of the coefficients of `∂_b E` on the two `b`-arcs, divided by four, with the sign of
the crossing. The sum of the coefficients of `∂_a D` times that sign is the change, along the
`b`-curve, of the sum of the multiplicities of `D` on the two sides of `b`, so the intersection
number can be computed from the region labels along `b` alone, with no record of crossing signs.

This file defines that computation, `TauCeti.HeegaardRegionSystem.crossingPairing`, for a curve
family with arcs labelled by `B` and crossings `ι : P → B` with another family. At compatible
crossings (`TauCeti.HeegaardRegionSystem.IsCrossingCompatible`), the same intersection number can
be read along the other family, with the opposite sign
(`TauCeti.HeegaardRegionSystem.crossingPairing_eq_neg`). The intersection numbers of Heegaard
triple and quadruple diagrams are instances of this pairing.

## Main definitions

* `TauCeti.HeegaardRegionSystem.crossingPairing`: the corner-averaged intersection number of the
  boundary parts of two domains on two families, read along the second family.

## Main results

* `TauCeti.HeegaardRegionSystem.crossingPairing_apply`: the defining formula.
* `TauCeti.HeegaardRegionSystem.crossingPairing_eq_neg`: at compatible crossings, reading along
  either family gives the same number up to sign.

## References

* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), §2, the corner-averaged intersection
  numbers.
-/

public section

open Finset

namespace TauCeti

namespace HeegaardRegionSystem

variable {P A B R : Type*} [Fintype P]

/-- The intersection number of the boundary parts of two domains at the crossings `ι : P → B` of
a curve family with arcs labelled by `B`, successor `next` and side regions `left` and `right`,
with another family: at each crossing, the sum of the coefficients of the boundary of `E` on the
two arcs of the family there, times the change along the family of the sum of the multiplicities
of `D` on its two sides, summed and divided by four. For curve families `a` and `b`, the pairing
along `b` at the crossings of `a` with `b` is Sarkar's `∂_a D · ∂_b E`. -/
def crossingPairing (next : Equiv.Perm B) (left right : B → R) (ι : P → B) :
    (R → ℤ) →+ (R → ℤ) →+ ℚ :=
  AddMonoidHom.mk' (fun D => AddMonoidHom.mk' (fun E =>
    ((∑ p, (E (left (next.symm (ι p))) - E (right (next.symm (ι p))) +
        (E (left (ι p)) - E (right (ι p)))) *
      (D (left (ι p)) + D (right (ι p)) -
        (D (left (next.symm (ι p))) + D (right (next.symm (ι p))))) : ℤ) : ℚ) / 4)
    (fun E E' => by
      rw [← add_div, ← Int.cast_add, ← sum_add_distrib]
      congr 3
      exact funext fun p => by simp only [Pi.add_apply]; ring))
    (fun D D' => by
      ext E
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [← add_div, ← Int.cast_add, ← sum_add_distrib]
      congr 3
      exact funext fun p => by simp only [Pi.add_apply]; ring)

theorem crossingPairing_apply (next : Equiv.Perm B) (left right : B → R) (ι : P → B)
    (D E : R → ℤ) :
    crossingPairing next left right ι D E =
      ((∑ p, (E (left (next.symm (ι p))) - E (right (next.symm (ι p))) +
          (E (left (ι p)) - E (right (ι p)))) *
        (D (left (ι p)) + D (right (ι p)) -
          (D (left (next.symm (ι p))) + D (right (next.symm (ι p))))) : ℤ) : ℚ) / 4 :=
  (rfl)

/-- At compatible crossings, the intersection number `∂_a D · ∂_b E` read along `b` is minus the
pairing read along `a` with the two domains exchanged: it can be computed from the coefficients of
`∂_a D` and the change of the multiplicities of `E` along `a`. -/
theorem crossingPairing_eq_neg {aNext : Equiv.Perm A} {aLeft aRight : A → R}
    {bNext : Equiv.Perm B} {bLeft bRight : B → R} {ιa : P → A} {ιb : P → B}
    (h : ∀ p, IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight (ιa p) (ιb p))
    (D E : R → ℤ) :
    crossingPairing bNext bLeft bRight ιb D E = -crossingPairing aNext aLeft aRight ιa E D := by
  rw [crossingPairing_apply, crossingPairing_apply, ← neg_div, ← Int.cast_neg, ← sum_neg_distrib]
  congr 3
  exact funext fun p => by linear_combination (h p).cross_add_cross_eq_zero D E

end HeegaardRegionSystem

end TauCeti
