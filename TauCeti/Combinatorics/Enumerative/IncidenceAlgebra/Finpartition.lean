/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Partition.Refinement
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid
import TauCeti.Order.Partition.Setoid

/-!
# Möbius values of the lattice of partitions of a finite set

For a partition `σ` of a finite set into `k` parts, the Möbius function of the refinement order has
the value `μ(σ, ⊤) = (-1) ^ (k - 1) (k - 1)!`. In particular `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!` on
the partitions of a set with `n` elements.

These are the values on the lattice `Setoid s` of equivalence relations on the finite set `s`, from
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid`, transported along the order isomorphism
`Finpartition.equivSetoidCoe`.

## Main results

* `Finpartition.mu_top`: the value `μ(σ, ⊤)`.
* `Finset.mu_finpartition_bot_top`: the value `μ(⊥, ⊤)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Example 3.10.4.
-/

public section

open Finset IncidenceAlgebra
open scoped Nat

/-- **The Möbius value `μ(σ, ⊤)` of the partition lattice.** If the partition `σ` of a finite set
has `k` parts, then `μ(σ, ⊤) = (-1) ^ (k - 1) (k - 1)!`. (For the empty set both sides are `1`.) -/
theorem Finpartition.mu_top {α 𝕜 : Type*} [DecidableEq α] [Ring 𝕜] {s : Finset α}
    (σ : Finpartition s) : mu 𝕜 σ ⊤ = (-1) ^ (#σ.parts - 1) * ((#σ.parts - 1)! : 𝕜) := by
  classical
  let _ : LocallyFiniteOrder (Setoid s) := .ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ : LocallyFiniteOrder (Setoid (Quotient (equivSetoidCoe s σ))) :=
    .ofFiniteIcc fun _ _ ↦ Set.toFinite _
  rw [← (equivSetoidCoe s).mu_map, map_top, Setoid.mu_top_eq_mu_bot_top, Setoid.mu_bot_top,
    card_quotient_equivSetoidCoe]

/-- **The Möbius value `μ(⊥, ⊤)` of the partition lattice.** On the partitions of a finite set with
`n` elements, `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!`. (For `n = 0` both sides are `1`.) -/
theorem Finset.mu_finpartition_bot_top {α 𝕜 : Type*} [DecidableEq α] [Ring 𝕜] (s : Finset α) :
    mu 𝕜 (⊥ : Finpartition s) ⊤ = (-1) ^ (#s - 1) * ((#s - 1)! : 𝕜) := by
  rw [Finpartition.mu_top, Finpartition.card_bot]
