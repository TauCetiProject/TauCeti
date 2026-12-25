/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Cast.Order.Field
import TauCeti.Order.Partition.Averaging
import TauCeti.Probability.PopulationSampling.Concentration

/-!
# Partitions into equal blocks that sample a family of sets

Let `r` divide the size `n` of a finite set `P`, and let `𝓔` be a finite family of sets, each
containing at most `η n` elements of `P`. A uniformly random partition of `P` into blocks of `n / r`
elements has `r` blocks, each of them a uniformly random subset of its size. By the concentration of
sampling without replacement (`TauCeti.card_filter_powersetCard_div_le_mul_exp_mul_choose`), a given
block meets a given `E ∈ 𝓔` in at least the fraction `η + γ` of its elements with probability at
most `(n + 1) exp (-2 γ² n / r²)`. If `r · #𝓔 · (n + 1) exp (-2 γ² n / r²) < 1`, then some partition
has no such block for any `E ∈ 𝓔`.

## Main results

* `TauCeti.exists_finpartition_forall_card_inter_lt`: under this inequality, there is a partition
  into blocks of `n / r` elements in which every block `B` satisfies `#(B ∩ E) < (η + γ) #B` for all
  `E ∈ 𝓔`.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α]

/-- **Partitions into equal blocks that sample a family of sets.** Let `r` divide `n = #P`, let
every `E ∈ 𝓔` contain at most `η n` elements of `P`, and let `γ ≥ 0`. If
`r · #𝓔 · (n + 1) exp (-2 γ² n / r²) < 1`, then `P` has a partition into blocks of `n / r` elements
in which every block `B` has fewer than `(η + γ) #B` elements in each `E ∈ 𝓔`. -/
theorem exists_finpartition_forall_card_inter_lt {P : Finset α} {r : ℕ} (hr : r ∣ #P)
    {𝓔 : Finset (Finset α)} {η γ : ℝ} (hγ : 0 ≤ γ) (h𝓔 : ∀ E ∈ 𝓔, (#(P ∩ E) : ℝ) ≤ η * #P)
    (hlt : r * #𝓔 * ((#P + 1) * Real.exp (-2 * γ ^ 2 * #P / r ^ 2)) < 1) :
    ∃ Q : Finpartition P, ∀ B ∈ Q.parts, #B = #P / r ∧ ∀ E ∈ 𝓔, (#(B ∩ E) : ℝ) < (η + γ) * #B := by
  classical
  -- a block is bad when it meets some `E ∈ 𝓔` in at least the fraction `η + γ`
  set bad : Finset α → Prop := fun S ↦ ∃ E ∈ 𝓔, (η + γ) * (#P / r : ℕ) ≤ #(S ∩ E)
  set q : ℝ := (#P + 1) * Real.exp (-2 * γ ^ 2 * #P / r ^ 2)
  have hbad : (#((P.powersetCard (#P / r)).filter bad) : ℝ) ≤ #𝓔 * (q * (#P).choose (#P / r)) := by
    have hsub : (P.powersetCard (#P / r)).filter bad ⊆ 𝓔.biUnion fun E ↦
        (P.powersetCard (#P / r)).filter fun S ↦ (η + γ) * (#P / r : ℕ) ≤ #(S ∩ E) := by
      intro S hS
      obtain ⟨hS, E, hE, hSE⟩ := mem_filter.1 hS
      exact mem_biUnion.2 ⟨E, hE, mem_filter.2 ⟨hS, hSE⟩⟩
    calc (#((P.powersetCard (#P / r)).filter bad) : ℝ)
        ≤ ∑ E ∈ 𝓔, (#((P.powersetCard (#P / r)).filter
            fun S ↦ (η + γ) * (#P / r : ℕ) ≤ #(S ∩ E)) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _E ∈ 𝓔, q * (#P).choose (#P / r) :=
          sum_le_sum fun E hE ↦ card_filter_powersetCard_div_le_mul_exp_mul_choose hr hγ (h𝓔 E hE)
      _ = #𝓔 * (q * (#P).choose (#P / r)) := by rw [sum_const, nsmul_eq_mul]
  have hC : (0 : ℝ) < (#P).choose (#P / r) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  -- there are at most `r` blocks
  have hblocks : ((#P / (#P / r) : ℕ) : ℝ) ≤ r := by
    rcases eq_or_ne #P 0 with h0 | h0
    · simp [h0]
    · rw [Nat.div_div_self hr h0]
  obtain ⟨Q, hQ⟩ := Finpartition.exists_forall_card_eq_and_not (Nat.div_dvd_of_dvd hr) bad (by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul]
    calc ((#P / (#P / r) : ℕ) : ℝ) * #((P.powersetCard (#P / r)).filter bad)
        ≤ r * (#𝓔 * (q * (#P).choose (#P / r))) := by gcongr
      _ = r * #𝓔 * q * (#P).choose (#P / r) := by ring
      _ < (#P).choose (#P / r) := mul_lt_of_lt_one_left hC hlt)
  refine ⟨Q, fun B hB ↦ ⟨(hQ B hB).1, fun E hE ↦ ?_⟩⟩
  rw [(hQ B hB).1]
  exact not_le.1 fun h ↦ (hQ B hB).2 ⟨E, hE, h⟩

end TauCeti
