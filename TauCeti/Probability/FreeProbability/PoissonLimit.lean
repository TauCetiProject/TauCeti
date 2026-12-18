/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic

/-!
# The free Poisson limit theorem

For all large `N`, let `b N 0, …, b N (N - 1)` be freely independent elements of an algebra
`A N` with a normalised linear functional `φ N` over `𝕜 = ℝ` or `ℂ`, all with the same moments
`φ N (b N j ^ k) = m N k` for `k ≥ 1`. If `N * m N k → κ k` for every `k ≥ 1`, then the moments of
the row sums `S_N = b N 0 + ⋯ + b N (N - 1)` converge to the moments of an element whose free
cumulants are the `κ k`:

`φ N (S_N ^ n) → ∑_{π ∈ NC(n)} ∏_{B ∈ π} κ #B`.

Indeed, the free cumulants of `S_N` are `N` times those of a summand, and the `n`-th free cumulant
of a summand is `m N n` plus products of at least two moments, each of order `1 / N`.

The *free Poisson limit theorem* is the case of summands with the algebraic Bernoulli moments
`φ N (b N j ^ k) = r / N * c ^ k` for `k ≥ 1`: the moments of `S_N` converge to the moments
`c ^ n * ∑_{π ∈ NC(n)} r ^ |π|` of a free Poisson element of rate `r` and jump size `c`. When `r`
and `c` are real and `0 ≤ r / N ≤ 1`, these are the moments of the Bernoulli law
`(1 - r / N) δ₀ + (r / N) δ_c`, and those of `S_N` are the moments of its `N`-fold free additive
convolution power.

No positivity or traciality of the functionals is assumed, the algebras may depend on `N`, and the
conclusion is convergence of moments.

## Main results

* `TauCeti.tendsto_natCast_mul_sum_mul_prod` — if `N * m N k → κ k` for every `k ≥ 1`, then for
  weights `w` on `NC(B)`, `N * ∑_{σ ∈ NC(B)} w σ ∏_{D ∈ σ} m N #D → w 1̂ * κ #B`. With the Möbius
  weights `w σ = μ(σ, 1̂)` this says that `N` times the free cumulant computed from the moments
  `m N` tends to `κ #B`.
* `TauCeti.tendsto_apply_sum_pow_of_tendsto_natCast_mul` — the limit theorem for the row sums of a
  triangular array of free, identically distributed elements.
* `TauCeti.tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow` — the free Poisson limit theorem.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Theorem 13.1 for the
  limit theorem for sums of free, identically distributed elements, and Proposition 12.11 for the
  free Poisson limit theorem.
-/

public section

open Finset Filter Topology IncidenceAlgebra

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

variable {A : ℕ → Type*} [∀ N, Semiring (A N)] [∀ N, Algebra 𝕜 (A N)] {φ : ∀ N, A N →ₗ[𝕜] 𝕜}
  {b : ∀ N, Fin N → A N}

/-- *The limit theorem for sums of free, identically distributed elements*: for all large `N`, let
`b N 0, …, b N (N - 1)` be freely independent for a normalised `φ N`, with common moments
`φ N (b N j ^ k) = m N k` for `k ≥ 1`. If `N * m N k → κ k` for every `k ≥ 1`, then the moments of
the row sums converge to `∑_{π ∈ NC(n)} ∏_{B ∈ π} κ #B`, the moments of an element whose free
cumulants are the `κ k`. The hypotheses are only needed eventually, so that rows which cannot be
realised for small `N` may be arbitrary. -/
theorem tendsto_apply_sum_pow_of_tendsto_natCast_mul
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N) (b N))
    (hφ : ∀ᶠ N in atTop, φ N 1 = 1) {m : ℕ → ℕ → 𝕜}
    (hb : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 → φ N (b N j ^ k) = m N k) {κ : ℕ → 𝕜}
    (hm : ∀ k, k ≠ 0 → Tendsto (fun N : ℕ => (N : 𝕜) * m N k) atTop (𝓝 (κ k))) (n : ℕ) :
    Tendsto (fun N => φ N ((∑ j, b N j) ^ n)) atTop
      (𝓝 (∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, κ #B)) := by
  -- The free cumulants of the row sum are `N` times the common free cumulants of the summands,
  -- which are given by Möbius inversion of their moments.
  refine (tendsto_finsetSum _ fun π _ => tendsto_finsetProd _ fun B hB =>
    by simpa only [mu_self, one_mul] using
      (tendsto_natCast_mul_sum_mul_prod hm (π.val.nonempty_of_mem_parts hB) (mu 𝕜 · ⊤))).congr' ?_
  filter_upwards [h, hφ, hb] with N hN hφN hbN
  have hκ (j : Fin N) (B : Finset (Fin n)) : freeCumulant (φ N) (fun _ => b N j) B =
      ∑ σ : NoncrossingPartition B, mu 𝕜 σ ⊤ * ∏ D ∈ σ.val.parts, m N #D := by
    refine (freeCumulant_eq_sum_mu_mul_partitionMoment _ _ B).trans (sum_congr rfl fun σ _ => ?_)
    rw [partitionMoment_const]
    exact congrArg _ (prod_congr rfl fun D hD =>
      hbN j _ (σ.val.nonempty_of_mem_parts hD).card_pos.ne')
  rw [hN.apply_sum_pow_eq_sum_prod_sum_freeCumulant hφN]
  simp_rw [hκ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- *The free Poisson limit theorem*: for all large `N`, let `b N 0, …, b N (N - 1)` be freely
independent for a normalised `φ N`, each with the algebraic Bernoulli moments
`φ N (b N j ^ k) = r / N * c ^ k`, `k ≥ 1` (for real `r`, `c` with `0 ≤ r / N ≤ 1`, the moments of
the Bernoulli law `(1 - r / N) δ₀ + (r / N) δ_c`). Then the moments of the row sums converge to
`c ^ n * ∑_{π ∈ NC(n)} r ^ |π|`, the moments of a free Poisson element of rate `r` and jump size
`c`. The hypotheses are only needed eventually: Bernoulli rows exist only once `N ≥ r`. -/
theorem tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N) (b N))
    (hφ : ∀ᶠ N in atTop, φ N 1 = 1) {r c : 𝕜}
    (hb : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 → φ N (b N j ^ k) = r / N * c ^ k) (n : ℕ) :
    Tendsto (fun N => φ N ((∑ j, b N j) ^ n)) atTop
      (𝓝 (c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), r ^ #π.val.parts)) := by
  have hm (k : ℕ) (_ : k ≠ 0) :
      Tendsto (fun N : ℕ => (N : 𝕜) * (r / N * c ^ k)) atTop (𝓝 (r * c ^ k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    field_simp [Nat.cast_ne_zero.2 hN]
  have := tendsto_apply_sum_pow_of_tendsto_natCast_mul h hφ hb hm n
  rwa [NoncrossingPartition.sum_prod_mul_pow_card, card_univ, Fintype.card_fin] at this

end TauCeti
