/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.ExponentialStructure.GeneratingFunction
import TauCeti.Order.Partition.ProductFactors

/-!
# The exponential structure of partition lattices

The lattices `Π_n` of partitions of `Fin n` form an exponential structure in which the type of a set
partition consists of its block sizes. This file specializes the count of the elements of a given
type to `Π_4`, and the compositional formula for exponential structures to the one for set
partitions.
-/

open Finset PowerSeries TauCeti

/-- The set partitions of `Fin 4` with block sizes `2, 1, 1` are `6` in number: `6 * 4 = 4!`. -/
example : Nat.card {σ : Finpartition (univ : Finset (Fin 4)) // σ.parts.val.map card = {2, 1, 1}} =
    6 := by
  obtain ⟨p, hp⟩ : ∃ p : Nat.Partition 4, p.parts = {2, 1, 1} :=
    ⟨⟨{2, 1, 1}, by simp, by simp⟩, rfl⟩
  have h := isExponentialStructure_finpartition
    |>.natCard_nonempty_orderIso_Iic_mul_eq_factorial_mul_denom p
  have h4 : (({2, 1, 1} : Multiset ℕ).map Nat.factorial).prod *
      ∏ i ∈ ({2, 1, 1} : Multiset ℕ).toFinset,
        (({2, 1, 1} : Multiset ℕ).count i).factorial = 4 := by decide
  simp only [Finpartition.nonempty_orderIso_Iic_pi_iff, card_fin,
    ExponentialStructure.denom_finpartition, mul_one, hp, h4] at h
  exact Nat.eq_of_mul_eq_mul_right four_pos (h.trans (by decide))

/-- For the partition lattices, the compositional formula for exponential structures is the
compositional formula `TauCeti.egf_sum_finpartition_eq_subst`. -/
example {K : Type*} [CommRing K] [Algebra ℚ K] (f g : ℕ → K) (hf : f 0 = 0) :
    egf (fun n => ∑ σ : Finpartition (univ : Finset (Fin n)),
      g #σ.parts * ∏ B ∈ σ.parts, f #B) = (egf g).subst (egf f) := by
  have hQ := isExponentialStructure_finpartition
  have h := hQ.denomEGF_sum_eq_subst f g hf
    (fun n (σ : Finpartition (univ : Finset (Fin n))) => g #σ.parts * ∏ B ∈ σ.parts, f #B)
    fun n σ => ?_
  · simpa using h
  · obtain ⟨p, hp⟩ := hQ.exists_nonempty_orderIso_Iic σ
    refine ⟨p, hp, ?_⟩
    simp [← (σ.nonempty_orderIso_Iic_pi_iff (card_fin n) p).1 hp, prod_map_val]
