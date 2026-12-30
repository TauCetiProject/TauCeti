/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.DifferentialPoset.Basic

import TauCeti.Order.Prod.Cover

/-!
# Products of differential posets

The product of an `r`-differential poset and an `s`-differential poset, with the componentwise
order, is `(r + s)`-differential. Each axiom passes to the product coordinate by coordinate.

* (D1) A principal down-set of the product is a product of principal down-sets, and the sum of two
  rank functions is a rank function.
* (D2) The numbers of upper covers and of lower covers of a pair are the sums of those of its
  coordinates.
* (D3) Two distinct pairs have as many common upper covers as common lower covers, since this holds
  in both factors.

So differential posets of every parameter arise from `1`-differential ones: for `r ≥ 1`, the product
of `r` copies of Young's lattice is `r`-differential.

## Main results

* `TauCeti.IsDifferential.prod`: the product of an `r`-differential and an `s`-differential poset
  is `(r + s)`-differential.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Section 3.21, Example 3.21.2(1).
* R. P. Stanley, *Differential posets*, J. Amer. Math. Soc. 1 (1988), 919–961.
-/

public section

namespace TauCeti

variable {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q] {r s : ℕ}

/-- **Products of differential posets**: if `P` is `r`-differential and `Q` is `s`-differential,
then `P × Q`, with the componentwise order, is `(r + s)`-differential. -/
theorem IsDifferential.prod (hP : IsDifferential P r) (hQ : IsDifferential Q s) :
    IsDifferential (P × Q) (r + s) where
  pos := Nat.add_pos_left hP.pos s
  finite_Iic t := by
    rw [Set.Iic_prod_eq]
    exact (hP.finite_Iic t.1).prod (hQ.finite_Iic t.2)
  graded := by
    obtain ⟨ρ, hρ₀, hρ⟩ := hP.graded
    obtain ⟨σ, hσ₀, hσ⟩ := hQ.graded
    refine ⟨fun t ↦ ρ t.1 + σ t.2, by simp [hρ₀, hσ₀], fun a b hab ↦ ?_⟩
    dsimp only
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := Prod.covBy_iff.1 hab
    · rw [hρ _ _ h, h', Nat.add_right_comm]
    · rw [hσ _ _ h, h', Nat.add_assoc]
  encard_upperCovers t := by
    rw [Prod.encard_upperCovers, Prod.encard_lowerCovers, hP.encard_upperCovers,
      hQ.encard_upperCovers, Nat.cast_add, add_add_add_comm]
  encard_commonUpperCovers _ _ :=
    Prod.encard_commonUpperCovers_eq_encard_commonLowerCovers hP.encard_commonUpperCovers
      hQ.encard_commonUpperCovers

end TauCeti
