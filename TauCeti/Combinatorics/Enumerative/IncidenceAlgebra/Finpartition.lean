/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Partition.Refinement
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid
import TauCeti.Order.Partition.Icc
import TauCeti.Order.Partition.Setoid

/-!
# The Möbius function of the lattice of finite partitions

The partitions `Finpartition s` of a finite set `s`, ordered by refinement (finer below coarser),
form the partition lattice of `s`. This file computes its Möbius function: for `σ ≤ π`,
`μ(σ, π) = ∏_B (-1) ^ (k_B - 1) (k_B - 1)!`, the product over the parts `B` of `π`, where `k_B` is
the number of parts of `σ` contained in `B`. The formula holds for the finite partitions of an
element of any modular lattice.

The interval `[σ, π]` is a product with one factor for each part `B` of `π`, the lattice of
partitions of the finite set of parts of `σ` below `B`. That lattice is isomorphic to the lattice of
equivalence relations on the same set, whose Möbius function is computed in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid`.

For a partition `σ` of a finite set into `k` parts, the value at the top is
`μ(σ, ⊤) = (-1) ^ (k - 1) (k - 1)!`. In particular `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!` on the
partitions of a set with `n` elements. These two values are stated over any ring, commutative or
not, and are transported directly along the order isomorphism `Finpartition.equivSetoidCoe`.

## Main results

* `Finpartition.mu_of_le`: the value `μ(σ, π)` for finite partitions `σ ≤ π`.
* `Finpartition.mu_top`: the value `μ(σ, ⊤)` for partitions of a finite set.
* `Finset.mu_finpartition_bot_top`: the value `μ(⊥, ⊤)` for partitions of a finite set.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Example 3.10.4.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7.
-/

public section

open Finset IncidenceAlgebra
open scoped Nat

namespace Finpartition

/-- *The Möbius function of the partition lattice*: for finite partitions `σ ≤ π` of an element of a
modular lattice, for instance of a finite set, `μ(σ, π)` is the product over the parts `b` of `π` of
`(-1) ^ (k - 1) (k - 1)!`, where `k` is the number of parts of `σ` below `b`. -/
theorem mu_of_le {𝕜 α : Type*} [CommRing 𝕜] [Lattice α] [OrderBot α]
    [IsModularLattice α] [DecidableLE α] {a : α}
    [LocallyFiniteOrder (Finpartition a)] [DecidableEq (Finpartition a)] {σ π : Finpartition a}
    (h : σ ≤ π) :
    mu 𝕜 σ π = ∏ b ∈ π.parts,
      (-1) ^ (#{c ∈ σ.parts | c ≤ b} - 1) * ((#{c ∈ σ.parts | c ≤ b} - 1).factorial : 𝕜) := by
  classical
  have : Fact (σ ≤ π) := ⟨h⟩
  have hmap := OrderIso.mu_map_subtype (𝕜 := 𝕜) (s := Set.Icc σ π) (iccOrderIso h).symm ⊥ ⊤
  rw [OrderIso.map_bot, OrderIso.map_top, Set.Icc.coe_bot, Set.Icc.coe_top, mu_pi_apply] at hmap
  rw [← prod_coe_sort, hmap]
  refine prod_congr rfl fun b _ ↦ ?_
  -- The factor at `b` is `μ(⊥, ⊤)` for the partitions of the set of parts of `σ` below `b`.
  let : LocallyFiniteOrder (Setoid ↥{c ∈ σ.parts | c ≤ b.val}) :=
    LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  rw [Pi.bot_apply, Pi.top_apply, ← (equivSetoidCoe _).mu_map, OrderIso.map_bot, OrderIso.map_top,
    Setoid.mu_bot_top, Nat.card_eq_finsetCard]

end Finpartition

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
