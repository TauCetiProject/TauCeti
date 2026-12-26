/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.Stirling.Setoid
import TauCeti.Data.Setoid.Basic
import TauCeti.Data.Setoid.Finite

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

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, Example 3.10.4, (3.38), and the Whitney numbers of the first kind after (3.39).
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7, Example 1 and Proposition 3.
-/

public section

open Finset IncidenceAlgebra Polynomial TauCeti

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
      descPochhammer R (Nat.card (Quotient σ)) := by
  rw [moebius_inversion_top (𝕜 := R[X])
    (fun π : Setoid α ↦ descPochhammer R (Nat.card (Quotient π)))
    (fun π ↦ X ^ Nat.card (Quotient π)) (fun π ↦ (sum_Ici_descPochhammer π).symm) σ]
  simp_rw [map_mu C C_1]

/-- For an equivalence relation `σ` on a finite type, the sum of `μ(σ, π)` over the relations
`π ≥ σ` with `k` classes is the signed Stirling number of the first kind `s(#σ, k)`, where `#σ` is
the number of classes of `σ`. -/
theorem sum_Ici_filter_card_quotient_mu (σ : Setoid α) (k : ℕ) :
    ∑ π ∈ Ici σ with Nat.card (Quotient π) = k, mu R σ π =
      signedStirlingFirst (Nat.card (Quotient σ)) k := by
  rw [← coeff_descPochhammer, ← sum_Ici_mu_mul_X_pow_card_quotient, finsetSum_coeff, sum_filter]
  simp only [coeff_C_mul_X_pow, eq_comm (a := k)]

/-- For an equivalence relation `σ` with `n` classes on a nonempty finite type, the sum of `μ(σ, π)`
over the relations `π ≥ σ` with `n - #π = k`, where `#π` is the number of classes of `π`, is the
signed Stirling number of the first kind `s(n, n - k)`. The number `n - #π` is the rank of `π` in
the lattice of relations above `σ`. -/
theorem sum_Ici_filter_card_quotient_sub_card_quotient_mu [Nonempty α] (σ : Setoid α) (k : ℕ) :
    ∑ π ∈ Ici σ with Nat.card (Quotient σ) - Nat.card (Quotient π) = k, mu R σ π =
      signedStirlingFirst (Nat.card (Quotient σ)) (Nat.card (Quotient σ) - k) := by
  have := finite_of_locallyFiniteOrder (α := α)
  rw [← sum_Ici_filter_card_quotient_mu]
  refine sum_congr (filter_congr fun π hπ ↦ ?_) fun _ _ ↦ rfl
  have hle := Nat.card_le_card_of_surjective _ (map_of_le_surjective (mem_Ici.1 hπ))
  have : Nonempty (Quotient π) := (nonempty_quotient_iff π).2 ‹_›
  have hpos : 0 < Nat.card (Quotient π) := Nat.card_pos
  omega

end Setoid

namespace TauCeti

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

end TauCeti
