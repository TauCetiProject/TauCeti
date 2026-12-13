/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import TauCeti.Algebra.Order.BigOperators.Dominance

/-!
# Pairing a Hodge average with the sum of positive roots

For a product of general linear groups with Frobenius permuting the factors, one
averages a dominant cocharacter over powers of Frobenius to obtain the Hodge bound
on Newton points. The total pairing with `2ρ` survives this averaging. This only
uses that each reindexing is a permutation, so the averaging family can also
contain repetitions.
-/

public section

open scoped BigOperators NNRat

namespace TauCeti

variable {W G M : Type*} [Fintype W] [Fintype G] {n : ℕ} [AddCommGroup M] [Module ℚ≥0 M]

/-- Pairing with the sum of the positive roots of `GL n` commutes with finite averages. -/
theorem twoRhoPairing_expect (μ : G → Fin n → M) :
    twoRhoPairing (fun i ↦ 𝔼 g, μ g i) = 𝔼 g, twoRhoPairing (μ g) := by
  simp only [twoRhoPairing_def, Finset.expect_sum_comm, Finset.expect_sub_distrib]

/-- Averaging over permutations of the factors preserves the total pairing with `2ρ`. -/
theorem sum_twoRhoPairing_expect_perm [Nonempty G] (σ : G → Equiv.Perm W)
    (μ : W → Fin n → M) :
    ∑ w, twoRhoPairing (fun i ↦ 𝔼 g, μ (σ g w) i) = ∑ w, twoRhoPairing (μ w) := by
  simp_rw [twoRhoPairing_expect]
  rw [← Finset.expect_sum_comm]
  exact (Finset.expect_congr rfl fun g _ ↦
    Equiv.sum_comp (σ g) (fun w ↦ twoRhoPairing (μ w))).trans (Fintype.expect_const _)

end TauCeti
