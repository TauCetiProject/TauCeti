/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Lah
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions

/-!
# Partitions into linearly ordered blocks

A partition of a finite set `s` into linearly ordered blocks is a set partition of `s` together
with an enumeration `B ≃ Fin #B` of each block `B`. This file shows that the partitions of an
`n`-element set into `k` linearly ordered blocks are counted by the Lah number `L(n, k)`.

A set partition `P` carries `∏ B ∈ P.parts, (#B)!` block orders. The exponential formula with the
weight `c = (0, 1!, 2!, ...)`, whose exponential generating function is `X / (1 - X)`, gives
`k! ∑_P ∏ B ∈ P.parts, (#B)! = n! [Xⁿ] (X / (1 - X))^k = k! L(n, k)` (`TauCeti.egf_lah`).

## Main definitions

* `Finpartition.WithBlockOrders s`: the partitions of `s` into linearly ordered blocks.

## Main statements

* `Finpartition.card_blockOrders`: a partition `P` of `s` has `∏ B ∈ P.parts, (#B)!` choices of
  block orders.
* `Finset.sum_finpartition_prod_factorial_card_parts`: the sum, over the partitions `P` of `s`
  into `k` blocks, of `∏ B ∈ P.parts, (#B)!` is `L(#s, k)`.
* `Finset.card_withBlockOrders_eq_lah`: the partitions of `s` into `k` linearly ordered blocks
  number `L(#s, k)`.

## References

* Martin Aigner, *A Course in Enumeration*, Graduate Texts in Mathematics 238, Springer, 2007,
  Exercise 2.46, p. 77.
-/

public section

open Finset PowerSeries TauCeti
open scoped Nat

namespace Finpartition

variable {α : Type*} [DecidableEq α]

/-- A partition of a finite set `s` into linearly ordered blocks: a set partition `P` of `s`
together with an enumeration `B ≃ Fin #B` of each block `B` of `P`. -/
@[expose] def WithBlockOrders (s : Finset α) : Type _ :=
  Σ P : Finpartition s, ∀ B : P.parts, (B : Finset α) ≃ Fin (B : Finset α).card

/-- The partitions of a finite set into linearly ordered blocks form a finite type. -/
instance (s : Finset α) : Fintype (WithBlockOrders s) :=
  inferInstanceAs <| Fintype <|
    Σ P : Finpartition s, ∀ B : P.parts, (B : Finset α) ≃ Fin (B : Finset α).card

/-- A partition `P` of a finite set has `∏ B ∈ P.parts, (#B)!` families of enumerations of its
blocks. -/
theorem card_blockOrders {s : Finset α} (P : Finpartition s) :
    Nat.card (∀ B : P.parts, (B : Finset α) ≃ Fin (B : Finset α).card) =
      ∏ B ∈ P.parts, (#B)! := by
  rw [Nat.card_pi, ← prod_coe_sort P.parts]
  refine prod_congr rfl fun B _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (B : Finset α).equivFin, Fintype.card_coe]

end Finpartition

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The sum, over the partitions `P` of a finite set `s` into `k` blocks, of the number
`∏ B ∈ P.parts, (#B)!` of ways to order the blocks of `P` linearly, is the Lah number
`L(#s, k)`. -/
theorem sum_finpartition_prod_factorial_card_parts (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, (#B)! = Nat.lah #s k := by
  -- The exponential formula with the weight `(0, 1!, 2!, ...)`, whose series is `X / (1 - X)`.
  let c : ℕ → ℚ := fun m => if m = 0 then 0 else (m ! : ℚ)
  have hegf : egf c = X * PowerSeries.mk 1 := by
    ext m
    rcases m with _ | m
    · simp [c]
    · rw [coeff_egf, coeff_succ_X_mul, coeff_mk]
      simp [c, Nat.factorial_ne_zero]
  have hprod (P : Finpartition s) : ∏ B ∈ P.parts, c #B = ((∏ B ∈ P.parts, (#B)! : ℕ) : ℚ) := by
    push_cast
    exact prod_congr rfl fun B hB => by simp [c, (P.nonempty_of_mem_parts hB).ne_empty]
  have hk : (k ! : ℚ) * ((∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, (#B)! : ℕ) : ℚ)
      = k ! * Nat.lah #s k :=
    calc (k ! : ℚ) * ((∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, (#B)! : ℕ) : ℚ)
        = k ! * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, c #B := by
          simp only [hprod, Nat.cast_sum]
      _ = (#s)! * coeff #s ((k ! : ℚ) • egf fun n => (Nat.lah n k : ℚ)) := by
        rw [egf_lah, ← hegf, factorial_card_mul_coeff_egf_pow s c (by simp [c])]
      _ = k ! * Nat.lah #s k := by
        rw [coeff_smul, smul_eq_mul, mul_left_comm, factorial_mul_coeff_egf]
  exact_mod_cast mul_left_cancel₀ (by positivity) hk

/-- **Lah numbers count partitions into linearly ordered blocks** (Aigner, Exercise 2.46): the
partitions of a finite set `s` into exactly `k` linearly ordered blocks number `L(#s, k)`. For
`s = ∅` there is one such partition, with no blocks, and `L(0, 0) = 1`. -/
theorem card_withBlockOrders_eq_lah (s : Finset α) (k : ℕ) :
    Nat.card {x : Finpartition.WithBlockOrders s // x.1.parts.card = k} = Nat.lah #s k := by
  -- `WithBlockOrders s` is by definition the sigma type over the partitions of `s`.
  have e : {x : Finpartition.WithBlockOrders s // #x.1.parts = k} ≃
      Σ P : {P : Finpartition s // #P.parts = k},
        ∀ B : P.val.parts, (B : Finset α) ≃ Fin (B : Finset α).card :=
    Equiv.subtypeSigmaEquiv
      (fun P : Finpartition s => ∀ B : P.parts, (B : Finset α) ≃ Fin (B : Finset α).card)
      fun P => #P.parts = k
  rw [← sum_finpartition_prod_factorial_card_parts, Nat.card_congr e, Nat.card_sigma,
    sum_subtype _ fun _ => mem_filter_univ _]
  exact Fintype.sum_congr _ _ fun P => P.val.card_blockOrders

end Finset
