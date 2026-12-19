/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Basic

/-!
# Sums over noncrossing partitions of quantities of order `1 / N`

Let `m N k` be quantities with `N * m N k → κ k` as `N → ∞` for every `k ≥ 1`. In a weighted sum
`∑_{σ ∈ NC(B)} w σ ∏_{D ∈ σ} m N #D` over the noncrossing partitions of a nonempty set `B`, the
term of a partition with `j` parts is of order `N ^ (-j)`. So after multiplying by `N`, only the
partition `1̂` with one part survives in the limit, and the sum tends to `w 1̂ * κ #B`.

With the Möbius weights `w σ = μ(σ, 1̂)` this says that `N` times the free cumulant computed from
the moments `m N` tends to `κ #B`, which drives the limit theorem for sums of free, identically
distributed elements. With the weights `1` it says that `N` times the moment computed from the
free cumulants `m N` tends to `κ #B`.

## Main results

* `TauCeti.tendsto_natCast_mul_sum_mul_prod` — if `N * m N k → κ k` for every `k ≥ 1`, then for
  weights `w` on `NC(B)`, `N * ∑_{σ ∈ NC(B)} w σ ∏_{D ∈ σ} m N #D → w 1̂ * κ #B`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 13 (the
  estimate in the proof of Theorem 13.1, the limit theorem for sums of free, identically
  distributed elements).
-/

public section

open Finset Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `N * m N k → κ k` for every `k ≥ 1`, then for a nonempty set `B` of positions and weights
`w` on `NC(B)`, `N * ∑_{σ ∈ NC(B)} w σ ∏_{D ∈ σ} m N #D` tends to `w 1̂ * κ #B`: the term of
`σ = 1̂` is `w 1̂ * N * m N #B`, and every other term has at least two parts, so it is `O(1 / N)`.
For the Möbius weights `w σ = μ(σ, 1̂)` the sum is the free cumulant of an element with moments
`m N`, and for the weights `1` it is the moment of an element with free cumulants `m N`. -/
theorem tendsto_natCast_mul_sum_mul_prod {α : Type*} [LinearOrder α] {m : ℕ → ℕ → 𝕜}
    {κ : ℕ → 𝕜} (hm : ∀ k, k ≠ 0 → Tendsto (fun N : ℕ => (N : 𝕜) * m N k) atTop (𝓝 (κ k)))
    {B : Finset α} (hB : B.Nonempty) (w : NoncrossingPartition B → 𝕜) :
    Tendsto (fun N : ℕ => (N : 𝕜) * ∑ σ : NoncrossingPartition B, w σ * ∏ D ∈ σ.val.parts, m N #D)
      atTop (𝓝 (w ⊤ * κ #B)) := by
  have hD (σ : NoncrossingPartition B) :
      Tendsto (fun N : ℕ => ∏ D ∈ σ.val.parts, (N : 𝕜) * m N #D) atTop
        (𝓝 (∏ D ∈ σ.val.parts, κ #D)) :=
    tendsto_finsetProd _ fun D hD => hm _ (σ.val.nonempty_of_mem_parts hD).card_pos.ne'
  -- Each term tends to `w 1̂ * κ #B` for `σ = 1̂` and to `0` otherwise.
  have hσ (σ : NoncrossingPartition B) :
      Tendsto (fun N : ℕ => (N : 𝕜) * (w σ * ∏ D ∈ σ.val.parts, m N #D)) atTop
        (𝓝 (if σ = ⊤ then w ⊤ * κ #B else 0)) := by
    have hp : #σ.val.parts ≠ 0 := (σ.val.parts_nonempty (bot_eq_empty ▸ hB.ne_empty)).card_pos.ne'
    have h1 := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕜)).pow (#σ.val.parts - 1)).mul (hD σ)
    refine Tendsto.congr' (f₁ := fun N : ℕ => w σ *
        (((N : 𝕜)⁻¹ ^ (#σ.val.parts - 1)) * ∏ D ∈ σ.val.parts, (N : 𝕜) * m N #D)) ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with N hN
      have hN' : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN
      have hinv : (N : 𝕜)⁻¹ ^ (#σ.val.parts - 1) * (N : 𝕜) ^ (#σ.val.parts - 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hN', one_pow]
      rw [prod_mul_distrib, prod_const, ← pow_sub_one_mul hp]
      linear_combination (w σ * N * ∏ D ∈ σ.val.parts, m N #D) * hinv
    split_ifs with htop
    · subst htop
      simpa [Finpartition.parts_top hB.ne_empty] using h1.const_mul (w ⊤)
    · -- A partition other than `1̂` has at least two parts.
      have hp2 : #σ.val.parts - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
        (Nat.pos_of_ne_zero hp) fun h1 => htop (Subtype.ext
          ((Finpartition.card_parts_eq_one_iff (bot_eq_empty ▸ hB.ne_empty)).1 h1.symm)))
      simpa [zero_pow hp2] using h1.const_mul (w σ)
  have := tendsto_finsetSum univ fun σ _ => hσ σ
  rw [Fintype.sum_ite_eq'] at this
  exact this.congr fun N => by rw [mul_sum]

end TauCeti
