/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
public import TauCeti.Order.Partition.Refinement
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.Stirling.Setoid
import TauCeti.Data.Setoid.Basic
import TauCeti.Data.Setoid.Finite
import TauCeti.Order.Partition.Coarsen
import TauCeti.Order.Partition.Setoid

/-!
# Möbius inversion on set partitions and falling factorials

Let `α` be a finite type with `n` elements, and write `#π` for the number of classes of an
equivalence relation `π` on `α`. In the lattice `Setoid α` of set partitions of `α`,
`∑_π μ(⊥, π) X ^ #π = X (X - 1) ⋯ (X - n + 1)`. The coefficients of the right side are the signed
Stirling numbers of the first kind `s(n, k)`, so these are the Whitney numbers of the first kind of
the lattice of set partitions, the sums of `μ(⊥, π)` over the `π` with a given number of classes.

The same holds above any relation `σ`, with `#σ` in place of `n`. It is the Möbius inversion of
the expansion `X ^ #σ = ∑_{π ≥ σ} X (X - 1) ⋯ (X - #π + 1)`, which at a natural number `x` sorts
the maps from the classes of `σ` to an `x`-element set by the relation they induce on `α`.

The same identities hold for the partitions `Finpartition s` of a finite set `s`, ordered by
refinement, with the number of parts in place of the number of classes, and above any finite
partition `σ` of an element of a modular lattice: the partitions coarser than `σ` correspond to the
equivalence relations on its set of parts.

## Main results

* `Setoid.sum_Ici_descPochhammer`: `∑_{π ≥ σ} X (X - 1) ⋯ (X - #π + 1) = X ^ #σ`.
* `Setoid.sum_Ici_mu_mul_X_pow_card_quotient`:
  `∑_{π ≥ σ} μ(σ, π) X ^ #π = X (X - 1) ⋯ (X - #σ + 1)`.
* `Setoid.sum_Ici_filter_card_quotient_mu`: the sum of `μ(σ, π)` over the `π ≥ σ` with `k` classes
  is `s(#σ, k)`.
* `Setoid.sum_Ici_filter_card_quotient_sub_card_quotient_mu`: for nonempty `α`, the sum of
  `μ(σ, π)` over the `π ≥ σ` with `#σ - #π = k` is `s(#σ, #σ - k)`.
* `TauCeti.sum_mu_setoid_mul_X_pow_card_quotient`:
  `∑_π μ(⊥, π) X ^ #π = X (X - 1) ⋯ (X - n + 1)`.
* `TauCeti.sum_filter_card_quotient_mu_setoid`: the sum of `μ(⊥, π)` over the `π` with `k` classes
  is `s(n, k)`.
* `TauCeti.sum_filter_card_sub_card_quotient_mu_setoid`: for `n ≥ 1`, the sum of `μ(⊥, π)`
  over the `π` of rank `n - #π = k` is `s(n, n - k)`.
* `Finpartition.sum_Ici_descPochhammer`, `Finpartition.sum_Ici_mu_mul_X_pow_card_parts`,
  `Finpartition.sum_Ici_filter_card_parts_mu`,
  `Finpartition.sum_Ici_filter_card_parts_sub_card_parts_mu`,
  `TauCeti.sum_mu_finpartition_mul_X_pow_card_parts`,
  `TauCeti.sum_filter_card_parts_mu_finpartition`,
  `TauCeti.sum_filter_card_sub_card_parts_mu_finpartition`: the same identities for finite
  partitions.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, Example 3.10.4, (3.38), and the Whitney numbers of the first kind after (3.39).
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7, Example 1 and Proposition 3.
-/

public section

open Finset IncidenceAlgebra Polynomial TauCeti

/-! ### Möbius inversion of an expansion in falling factorials

The next three lemmas are about a locally finite order with a greatest element and a function `c` on
it such that `X ^ c x = ∑_{y ≥ x} X (X - 1) ⋯ (X - c y + 1)`. The third one also assumes that `c` is
antitone and has positive values. They are applied to equivalence relations with the number of
classes, and to finite partitions with the number of parts. -/

section Inversion

variable {R P : Type*} [Ring R] [PartialOrder P] [OrderTop P] [LocallyFiniteOrder P]
  [DecidableEq P] {c : P → ℕ}

/-- Möbius inversion of `X ^ c x = ∑_{y ≥ x} X (X - 1) ⋯ (X - c y + 1)`. -/
private theorem sum_Ici_mu_mul_X_pow
    (h : ∀ x, ∑ y ∈ Ici x, descPochhammer R (c y) = X ^ c x) (x : P) :
    ∑ y ∈ Ici x, C (mu R x y) * X ^ c y = descPochhammer R (c x) := by
  rw [moebius_inversion_top (𝕜 := R[X]) (fun y ↦ descPochhammer R (c y)) (fun y ↦ X ^ c y)
    (fun y ↦ (h y).symm) x]
  simp_rw [map_mu C C_1]

/-- The coefficients of the identity `sum_Ici_mu_mul_X_pow`. -/
private theorem sum_Ici_filter_eq_mu
    (h : ∀ x, ∑ y ∈ Ici x, descPochhammer R (c y) = X ^ c x) (x : P) (k : ℕ) :
    ∑ y ∈ Ici x with c y = k, mu R x y = signedStirlingFirst (c x) k := by
  rw [← coeff_descPochhammer, ← sum_Ici_mu_mul_X_pow h, finsetSum_coeff, sum_filter]
  simp only [coeff_C_mul_X_pow, eq_comm (a := k)]

/-- The coefficients of the identity `sum_Ici_mu_mul_X_pow`, indexed by `c x - c y`, when `c` is
antitone and has positive values. -/
private theorem sum_Ici_filter_sub_eq_mu
    (h : ∀ x, ∑ y ∈ Ici x, descPochhammer R (c y) = X ^ c x) (hc : Antitone c)
    (hpos : ∀ x, 0 < c x) (x : P) (k : ℕ) :
    ∑ y ∈ Ici x with c x - c y = k, mu R x y = signedStirlingFirst (c x) (c x - k) := by
  rw [← sum_Ici_filter_eq_mu h]
  refine sum_congr (filter_congr fun y hy ↦ ?_) fun _ _ ↦ rfl
  have := hc (mem_Ici.1 hy)
  have := hpos y
  omega

end Inversion

namespace Setoid

variable {R α : Type*} [Ring R] [LocallyFiniteOrder (Setoid α)]

/-- For an equivalence relation `σ` on a finite type, `X ^ #σ` is the sum of the falling factorials
`X (X - 1) ⋯ (X - #π + 1)` over the relations `π ≥ σ`, where `#` is the number of classes. -/
theorem sum_Ici_descPochhammer (σ : Setoid α) :
    ∑ π ∈ Ici σ, descPochhammer R (Nat.card (Quotient π)) = X ^ Nat.card (Quotient σ) := by
  classical
  have := finite_of_locallyFiniteOrder (α := α)
  let := Fintype.ofFinite (Setoid (Quotient σ))
  let := Fintype.ofFinite {π // σ ≤ π}
  -- The relations above `σ` are the relations on the classes of `σ`.
  rw [sum_subtype (Ici σ) (p := (σ ≤ ·)) fun _ ↦ mem_Ici,
    Fintype.sum_equiv σ.correspondence.toEquiv _
      (fun τ ↦ descPochhammer R (Nat.card (Quotient τ))) fun π ↦ by simp,
    sum_apply_card_quotient _ (descPochhammer R),
    X_pow_eq_sum_stirlingSecond_mul_descPochhammer]
  simp_rw [nsmul_eq_mul]

variable [DecidableEq (Setoid α)]

/-- For an equivalence relation `σ` on a finite type, the sum of `μ(σ, π) X ^ #π` over the relations
`π ≥ σ` is the falling factorial `X (X - 1) ⋯ (X - #σ + 1)`, where `#` is the number of classes. -/
theorem sum_Ici_mu_mul_X_pow_card_quotient (σ : Setoid α) :
    ∑ π ∈ Ici σ, C (mu R σ π) * X ^ Nat.card (Quotient π) =
      descPochhammer R (Nat.card (Quotient σ)) :=
  sum_Ici_mu_mul_X_pow sum_Ici_descPochhammer σ

/-- For an equivalence relation `σ` on a finite type, the sum of `μ(σ, π)` over the relations
`π ≥ σ` with `k` classes is the signed Stirling number of the first kind `s(#σ, k)`, where `#σ` is
the number of classes of `σ`. -/
theorem sum_Ici_filter_card_quotient_mu (σ : Setoid α) (k : ℕ) :
    ∑ π ∈ Ici σ with Nat.card (Quotient π) = k, mu R σ π =
      signedStirlingFirst (Nat.card (Quotient σ)) k :=
  sum_Ici_filter_eq_mu sum_Ici_descPochhammer σ k

/-- For an equivalence relation `σ` with `n` classes on a nonempty finite type, the sum of `μ(σ, π)`
over the relations `π ≥ σ` with `n - #π = k`, where `#π` is the number of classes of `π`, is the
signed Stirling number of the first kind `s(n, n - k)`. The number `n - #π` is the rank of `π` in
the lattice of relations above `σ`. -/
theorem sum_Ici_filter_card_quotient_sub_card_quotient_mu [Nonempty α] (σ : Setoid α) (k : ℕ) :
    ∑ π ∈ Ici σ with Nat.card (Quotient σ) - Nat.card (Quotient π) = k, mu R σ π =
      signedStirlingFirst (Nat.card (Quotient σ)) (Nat.card (Quotient σ) - k) := by
  have := finite_of_locallyFiniteOrder (α := α)
  exact sum_Ici_filter_sub_eq_mu sum_Ici_descPochhammer
    (fun _ _ h ↦ Nat.card_le_card_of_surjective _ (map_of_le_surjective h))
    (fun π ↦ have := (nonempty_quotient_iff π).2 ‹_›; Nat.card_pos) σ k

end Setoid

namespace Finpartition

variable {R α : Type*} [Ring R] [Lattice α] [OrderBot α] [IsModularLattice α] {a : α}

/-- For a finite partition `σ` of an element of a modular lattice, for instance of a finite set,
`X ^ #σ` is the sum of the falling factorials `X (X - 1) ⋯ (X - #π + 1)` over the partitions
`π ≥ σ`, where `#` is the number of parts. -/
theorem sum_Ici_descPochhammer [LocallyFiniteOrderTop (Finpartition a)] (σ : Finpartition a) :
    ∑ π ∈ Ici σ, descPochhammer R #π.parts = X ^ #σ.parts := by
  classical
  let : LocallyFiniteOrder (Setoid σ.parts) :=
    LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  -- The partitions above `σ` are its coarsenings, one for each equivalence relation on its parts.
  rw [← Nat.card_eq_finsetCard, ← Setoid.card_quotient_bot, ← Setoid.sum_Ici_descPochhammer]
  refine (sum_nbij (fun r ↦ σ.coarsen ((equivSetoidCoe σ.parts).symm r))
    (fun r _ ↦ mem_Ici.2 (σ.le_coarsen _))
    (σ.coarsen_injective.comp (equivSetoidCoe σ.parts).symm.injective).injOn
    (fun π hπ ↦ ?_) fun r _ ↦ ?_).symm
  · obtain ⟨ρ, rfl⟩ := exists_coarsen_eq_iff.2 (mem_Ici.1 hπ)
    exact ⟨equivSetoidCoe σ.parts ρ, by simp, by simp⟩
  · rw [card_parts_coarsen, card_parts_equivSetoidCoe_symm]

variable [Decidable (a = ⊥)] [LocallyFiniteOrder (Finpartition a)] [DecidableEq (Finpartition a)]

/-- For a finite partition `σ` of an element of a modular lattice, for instance of a finite set, the
sum of `μ(σ, π) X ^ #π` over the partitions `π ≥ σ` is the falling factorial
`X (X - 1) ⋯ (X - #σ + 1)`, where `#` is the number of parts. -/
theorem sum_Ici_mu_mul_X_pow_card_parts (σ : Finpartition a) :
    ∑ π ∈ Ici σ, C (mu R σ π) * X ^ #π.parts = descPochhammer R #σ.parts :=
  sum_Ici_mu_mul_X_pow sum_Ici_descPochhammer σ

/-- For a finite partition `σ` of an element of a modular lattice, for instance of a finite set, the
sum of `μ(σ, π)` over the partitions `π ≥ σ` with `k` parts is the signed Stirling number of the
first kind `s(#σ, k)`, where `#σ` is the number of parts of `σ`. -/
theorem sum_Ici_filter_card_parts_mu (σ : Finpartition a) (k : ℕ) :
    ∑ π ∈ Ici σ with #π.parts = k, mu R σ π = signedStirlingFirst #σ.parts k :=
  sum_Ici_filter_eq_mu sum_Ici_descPochhammer σ k

/-- For a partition `σ` with `n` parts of an element `a ≠ ⊥` of a modular lattice, for instance of a
nonempty finite set, the sum of `μ(σ, π)` over the partitions `π ≥ σ` with `n - #π = k`, where `#π`
is the number of parts of `π`, is the signed Stirling number of the first kind `s(n, n - k)`. The
number `n - #π` is the rank of `π` in the lattice of partitions above `σ`. -/
theorem sum_Ici_filter_card_parts_sub_card_parts_mu (σ : Finpartition a) (ha : a ≠ ⊥) (k : ℕ) :
    ∑ π ∈ Ici σ with #σ.parts - #π.parts = k, mu R σ π =
      signedStirlingFirst #σ.parts (#σ.parts - k) :=
  sum_Ici_filter_sub_eq_mu sum_Ici_descPochhammer (fun _ _ h ↦ card_mono h)
    (fun π ↦ (π.parts_nonempty ha).card_pos) σ k

end Finpartition

namespace TauCeti

section Setoid

variable (R α : Type*) [Ring R] [Fintype (Setoid α)] [LocallyFiniteOrder (Setoid α)]
  [DecidableEq (Setoid α)]

/-- **Whitney numbers and falling factorials** (Stanley, (3.38)): on a finite type with `n`
elements, the sum of `μ(⊥, π) X ^ #π` over all equivalence relations `π`, with `#π` the number of
classes, is the falling factorial `X (X - 1) ⋯ (X - n + 1)`. -/
theorem sum_mu_setoid_mul_X_pow_card_quotient :
    ∑ π : Setoid α, C (mu R ⊥ π) * X ^ Nat.card (Quotient π) = descPochhammer R (Nat.card α) := by
  rw [← Ici_bot, Setoid.sum_Ici_mu_mul_X_pow_card_quotient, Setoid.card_quotient_bot]

/-- On a finite type with `n` elements, the sum of `μ(⊥, π)` over the equivalence relations `π` with
`k` classes is the signed Stirling number of the first kind `s(n, k)`. -/
theorem sum_filter_card_quotient_mu_setoid (k : ℕ) :
    ∑ π : Setoid α with Nat.card (Quotient π) = k, mu R ⊥ π =
      signedStirlingFirst (Nat.card α) k := by
  rw [← Ici_bot, Setoid.sum_Ici_filter_card_quotient_mu, Setoid.card_quotient_bot]

/-- **The Whitney numbers of the first kind of the lattice of set partitions**: on a finite type
with `n ≥ 1` elements, the sum of `μ(⊥, π)` over the equivalence relations `π` of rank `k`, that is,
with `n - k` classes, is the signed Stirling number of the first kind `s(n, n - k)`. -/
theorem sum_filter_card_sub_card_quotient_mu_setoid [Nonempty α] (k : ℕ) :
    ∑ π : Setoid α with Nat.card α - Nat.card (Quotient π) = k, mu R ⊥ π =
      signedStirlingFirst (Nat.card α) (Nat.card α - k) := by
  simpa using Setoid.sum_Ici_filter_card_quotient_sub_card_quotient_mu (R := R) (⊥ : Setoid α) k

end Setoid

section Finpartition

variable (R : Type*) [Ring R] {α : Type*} [DecidableEq α]

/-- **Whitney numbers and falling factorials** (Stanley, (3.38)): for a finite set `s` with `n`
elements, the sum of `μ(⊥, π) X ^ #π` over all partitions `π` of `s`, with `#π` the number of parts,
is the falling factorial `X (X - 1) ⋯ (X - n + 1)`. -/
theorem sum_mu_finpartition_mul_X_pow_card_parts (s : Finset α) :
    ∑ π : Finpartition s, C (mu R ⊥ π) * X ^ #π.parts = descPochhammer R #s := by
  rw [← Ici_bot, Finpartition.sum_Ici_mu_mul_X_pow_card_parts, Finpartition.card_bot]

/-- For a finite set `s` with `n` elements, the sum of `μ(⊥, π)` over the partitions `π` of `s` with
`k` parts is the signed Stirling number of the first kind `s(n, k)`. -/
theorem sum_filter_card_parts_mu_finpartition (s : Finset α) (k : ℕ) :
    ∑ π : Finpartition s with #π.parts = k, mu R ⊥ π = signedStirlingFirst #s k := by
  rw [← Ici_bot, Finpartition.sum_Ici_filter_card_parts_mu, Finpartition.card_bot]

/-- **The Whitney numbers of the first kind of the partition lattice**: for a finite set `s` with
`n ≥ 1` elements, the sum of `μ(⊥, π)` over the partitions `π` of `s` of rank `k`, that is, with
`n - k` parts, is the signed Stirling number of the first kind `s(n, n - k)`. -/
theorem sum_filter_card_sub_card_parts_mu_finpartition {s : Finset α} (hs : s.Nonempty) (k : ℕ) :
    ∑ π : Finpartition s with #s - #π.parts = k, mu R ⊥ π = signedStirlingFirst #s (#s - k) := by
  simpa using Finpartition.sum_Ici_filter_card_parts_sub_card_parts_mu (R := R) ⊥ hs.ne_empty k

end Finpartition

end TauCeti
