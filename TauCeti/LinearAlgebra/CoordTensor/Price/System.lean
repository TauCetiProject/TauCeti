/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
public import TauCeti.LinearAlgebra.CoordTensor.Price.Basic

/-!
# Price systems on a pseudometric space

Let `X` be a pseudometric space of sites. A tensor with its legs placed at the sites of a finite
set `S ⊆ X`, grouped at their sites, is a coordinate tensor `T : CoordTensor K S`. A *price
system* `H` on `X` over `K` (`TauCeti.PriceSystem`) assigns to every finite set `S` of sites a real
function `H.price S` on the tensors on `S` such that

* on a set of at least two sites it is a price (`TauCeti.IsPrice`);
* on a set of at most one site it is the zero function;
* it vanishes at zero tensors;
* it is unchanged on nonzero tensors by padding with sites of dimension `1`
  (`TauCeti.CoordTensor.pad`);
* the binary wire `E_ab(2)` between distinct sites `a`, `b`, the label with one index of
  dimension `2` at `a` and at `b` and coordinate `1` where the two indices agree, has the price
  `dist a b`.

The *shared-bit price* of a finite set `S` is the price `δ(S) = H_S(Δ_S(2))` of the label with
one index of dimension `2` at every site of `S` (`TauCeti.PriceSystem.sharedBitPrice`). It is `0`
on sets of at most one site, and it is the distance on pairs. On every finite `S ⊇ {a, b}` the
wire between `a ≠ b`, padded to `S`, has the price `dist a b`: the wire function of every price of
the system is the pseudometric of `X`.

Since the prices vanish at zero tensors, two price systems that agree on nonzero tensors are equal
(`TauCeti.PriceSystem.ext`).

## Main definitions

* `TauCeti.PriceSystem`: price systems on a pseudometric space.
* `TauCeti.PriceSystem.sharedBitPrice`: the shared-bit price of a finite set of sites.

## Main results

* `TauCeti.PriceSystem.ext`: price systems agreeing on nonzero tensors are equal.
* `TauCeti.PriceSystem.sharedBitPrice_pair`: the shared-bit price of a pair is its distance.
* `TauCeti.PriceSystem.price_pad_diagonal_two`: on every finite set containing two distinct sites,
  the binary wire between them has the price their distance.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed. Price
  systems are the spectral spaces of Section 2.2, p. 8, there for the prices of all placements.
-/

public section

namespace TauCeti

open CoordTensor

/-- A *price system* on the pseudometric space `X` of sites over `K`: a real function on the
tensors on every finite set `S` of sites that is a price on sets of at least two sites, the zero
function on sets of at most one site, `0` at zero tensors, unchanged on nonzero tensors by
padding, and equal to `dist a b` at the binary wire between distinct sites `a` and `b`. -/
structure PriceSystem (K : Type*) [CommSemiring K] (X : Type*) [PseudoMetricSpace X]
    [DecidableEq X] where
  /-- The price on the tensors on each finite set of sites. -/
  price : (S : Finset X) → CoordTensor K S → ℝ
  /-- On at least two sites it is a price. -/
  isPrice : ∀ S : Finset X, 2 ≤ S.card → IsPrice (price S)
  /-- On at most one site it is zero. -/
  price_eq_zero_of_card_le_one : ∀ S : Finset X, S.card ≤ 1 → ∀ T, price S T = 0
  /-- It vanishes at zero tensors. -/
  price_eq_zero_of_coeff_eq_zero : ∀ (S : Finset X) (T : CoordTensor K S), T.coeff = 0 →
    price S T = 0
  /-- Padding does not change the price of a nonzero tensor. -/
  price_pad : ∀ {S S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S), T.coeff ≠ 0 →
    price S' (pad h T) = price S T
  /-- The binary wire between distinct sites costs their distance. -/
  price_wire : ∀ a b : X, a ≠ b →
    price {a, b} (diagonal (fun _ => 2) (1 : Fin 2 → K)) = dist a b

namespace PriceSystem

variable {K X : Type*} [CommSemiring K] [PseudoMetricSpace X] [DecidableEq X]

/-- **Extensionality.** Two price systems whose prices agree at every nonzero tensor are equal,
since both vanish at zero tensors. -/
@[ext (iff := false)]
theorem ext {H H' : PriceSystem K X}
    (h : ∀ (S : Finset X) (T : CoordTensor K S), T.coeff ≠ 0 → H.price S T = H'.price S T) :
    H = H' := by
  have hp : H.price = H'.price := funext fun S => funext fun T => by
    by_cases hT : T.coeff = 0
    · rw [H.price_eq_zero_of_coeff_eq_zero S T hT, H'.price_eq_zero_of_coeff_eq_zero S T hT]
    · exact h S T hT
  cases H
  cases H'
  cases hp
  rfl

/-- The *shared-bit price* `δ(S) = H_S(Δ_S(2))` of a finite set `S` of sites: the price of the
label with one index of dimension `2` at every site of `S` and coordinate `1` where all indices
agree. -/
def sharedBitPrice (H : PriceSystem K X) (S : Finset X) : ℝ :=
  H.price S (diagonal (fun _ => 2) (1 : Fin 2 → K))

/-- The shared-bit price is the price of the label with one index of dimension `2` at every
site. -/
theorem sharedBitPrice_def (H : PriceSystem K X) (S : Finset X) :
    H.sharedBitPrice S = H.price S (diagonal (fun _ => 2) (1 : Fin 2 → K)) :=
  (rfl)

variable (H : PriceSystem K X)

/-- The shared-bit price of a set of at most one site is `0`. -/
theorem sharedBitPrice_of_card_le_one {S : Finset X} (hS : S.card ≤ 1) :
    H.sharedBitPrice S = 0 :=
  H.price_eq_zero_of_card_le_one S hS _

/-- The shared-bit price of a pair of sites is their distance; for `a = b` both sides are `0`. -/
@[simp]
theorem sharedBitPrice_pair (a b : X) : H.sharedBitPrice {a, b} = dist a b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [Finset.pair_eq_singleton, dist_self]
    exact H.sharedBitPrice_of_card_le_one (Finset.card_singleton a).le
  · exact H.price_wire a b hab

/-- **The wire function is the pseudometric.** On every finite set `S` containing two distinct
sites `a` and `b`, the binary wire between them, padded to `S`, has the price `dist a b`. -/
theorem price_pad_diagonal_two {a b : X} (hab : a ≠ b) {S : Finset X} (h : {a, b} ⊆ S) :
    H.price S (pad h (diagonal (fun _ => 2) (1 : Fin 2 → K))) = dist a b := by
  by_cases hT : (diagonal (fun _ : ({a, b} : Finset X) => 2) (1 : Fin 2 → K)).coeff = 0
  · -- Over the zero ring every tensor is zero, and then `dist a b` is `0` too.
    rw [H.price_eq_zero_of_coeff_eq_zero _ _ ((coeff_pad_eq_zero_iff h _).2 hT),
      ← H.price_wire a b hab, H.price_eq_zero_of_coeff_eq_zero _ _ hT]
  · rw [H.price_pad h _ hT, H.price_wire a b hab]

end PriceSystem

end TauCeti
