/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Expansion
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Basic
import TauCeti.GroupTheory.FreeGroup.SpannedEdges
import TauCeti.Probability.RandomWalk.Group.Cheeger

/-!
# The expansion constant of the simple random walk on a free group

Let `μ` be the simple random walk on the free group of rank `k = |α| ≥ 1`, with mass `1 / (2k)` on
each of the `2k` letters. Its edge boundary `∑ₛ μ(s) |sK \ K|` counts, up to the factor `1 / (2k)`,
the steps from the points of a finite set `K` that leave `K`. Since the Cayley graph is a tree, at
most `|K| - 1` of its edges lie inside `K` (`FreeGroup.sum_card_mk_singleton_smul_inter_le`), so at
least `2k |K| - 2 (|K| - 1)` of the `2k |K|` steps leave `K`, and

```text
(k - 1) / k < edgeBoundary μ K / |K|
```

for every finite nonempty `K`. So the expansion constant is at least `(k - 1)/k`. Conversely, the
inequality `ρ(μ) ≤ √(1 - Φ(μ)²)` between the spectral radius and the expansion constant
(`TauCeti.walkSpectralRadius_le_sqrt_sq_sub_expansionConst_sq`), with Kesten's value
`ρ(μ) = √(2k - 1)/k` (`TauCeti.walkSpectralRadius_freeGroupStep`), gives
`Φ(μ)² ≤ 1 - (2k - 1)/k² = ((k - 1)/k)²`. Hence `Φ(μ) = (k - 1)/k`, and the infimum defining it is
not attained. (The value `Φ(μ) = (k - 1)/k` also holds for `k = 0`, where `μ = 0`, both sides are
`0` and the infimum is attained.)

In particular the free group attains equality in the inequality `ρ(μ) ≤ √(1 - Φ(μ)²)`, so the bound
`ρ ≤ √(1 - Φ²)` is attained at `Φ = (k - 1)/k` for every `k ≥ 1`.

## Main results

* `TauCeti.edgeBoundary_freeGroupStep`: the edge boundary of the simple random walk is
  `1 / (2k)` times the number of steps out of `K`.
* `TauCeti.card_sub_one_div_card_lt_edgeBoundary_freeGroupStep_div`: for `k ≥ 1`, every finite
  nonempty `K` has `(k - 1)/k < edgeBoundary μ K / |K|`.
* `TauCeti.expansionConst_freeGroupStep`: the expansion constant of the simple random walk on the
  free group of rank `k` is `(k - 1)/k`.
* `TauCeti.walkSpectralRadius_freeGroupStep_eq_sqrt_one_sub_expansionConst_sq`: the spectral
  radius and the expansion constant of the simple random walk satisfy `ρ(μ) = √(1 - Φ(μ)²)` for
  `k ≥ 1`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.1 (the expansion constant of a regular tree) and Theorem 6.7, p. 186.
-/

public section

open Finset FreeGroup MonoidAlgebra

open scoped Pointwise

namespace TauCeti

variable {α : Type*} [Fintype α]

open scoped Classical in
/-- **The edge boundary of the simple random walk on a free group.** For a finite set `K`, the edge
boundary `∑ₛ μ(s) |sK \ K|` of the simple random walk is `1 / (2 |α|)` times the number of steps
`c ↦ mk [x] * c` from a point of `K` that leave `K`. -/
theorem edgeBoundary_freeGroupStep (K : Finset (FreeGroup α)) :
    edgeBoundary ⇑(freeGroupStep α).coeff K =
      (2 * Fintype.card α : ℝ)⁻¹ * ∑ x : α × Bool, (#(mk [x] • K \ K) : ℝ) := by
  rw [edgeBoundary_def, tsum_eq_sum (s := sphere 1) fun s hs ↦ by simp [mt mem_sphere.2 hs],
    sphere_one, sum_map, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, coeff_freeGroupStep, norm_mk_singleton, ↓reduceIte]
  -- the two sides use different instances of decidable equality on the free group
  congr!

/-- **The simple random walk on a free group expands.** For `k = |α| ≥ 1`, every finite nonempty
set `K` of the free group of rank `k` has `(k - 1)/k < edgeBoundary μ K / |K|` for the simple random
walk `μ`: since the Cayley graph is a tree, at most `2 (|K| - 1)` of the `2k |K|` steps from the
points of `K` stay in `K`. -/
theorem card_sub_one_div_card_lt_edgeBoundary_freeGroupStep_div [Nonempty α]
    {K : Finset (FreeGroup α)} (hK : K.Nonempty) :
    (Fintype.card α - 1 : ℝ) / Fintype.card α <
      edgeBoundary ⇑(freeGroupStep α).coeff K / #K := by
  classical
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hN : (1 : ℝ) ≤ #K := Nat.one_le_cast.2 hK.card_pos
  -- `|sK \ K| + |sK ∩ K| = |K|` for each letter `s`, and the second terms add up to at most
  -- `2 (|K| - 1)`
  have hsplit : ∑ x : α × Bool, (#(mk [x] • K \ K) : ℝ) +
      ∑ x : α × Bool, (#(mk [x] • K ∩ K) : ℝ) = 2 * Fintype.card α * #K := by
    rw [← sum_add_distrib]
    simp_rw [← Nat.cast_add, card_sdiff_add_card_inter, card_smul_finset]
    simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hinter : ∑ x : α × Bool, (#(mk [x] • K ∩ K) : ℝ) + 2 ≤ 2 * #K := by
    have h := sum_card_mk_singleton_smul_inter_le K
    have h1 := hK.card_pos
    rw [← Nat.cast_sum]
    exact_mod_cast (by omega : ∑ x : α × Bool, #(mk [x] • K ∩ K) + 2 ≤ 2 * #K)
  rw [edgeBoundary_freeGroupStep, div_lt_div_iff₀ (by linarith) (by linarith)]
  generalize ∑ x : α × Bool, (#(mk [x] • K \ K) : ℝ) = S at hsplit ⊢
  generalize ∑ x : α × Bool, (#(mk [x] • K ∩ K) : ℝ) = T at hsplit hinter
  field_simp
  nlinarith

/-- **The expansion constant of the free group** (Lyons–Peres, §6.1). The expansion constant of the
simple random walk on the free group of rank `k = |α|` is `(k - 1)/k`. For `k = 0` both sides are
`0`. -/
theorem expansionConst_freeGroupStep :
    expansionConst ⇑(freeGroupStep α).coeff = (Fintype.card α - 1 : ℝ) / Fintype.card α := by
  classical
  have h0 := coeff_freeGroupStep_nonneg (α := α)
  rcases isEmpty_or_nonempty α with hα | hα
  · -- over an empty alphabet the step law is `0`
    have hs : freeGroupStep α = 0 := by simp [freeGroupStep_eq_smul_sphereSum_one]
    have hΦ := expansionConst_le_tsum h0
    simp only [hs, coeff_zero, FunLike.coe_zero, Pi.zero_apply, tsum_zero] at hΦ ⊢
    simpa using le_antisymm hΦ (expansionConst_nonneg fun _ ↦ le_rfl)
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  refine le_antisymm ?_ (le_expansionConst fun K hK ↦
    (card_sub_one_div_card_lt_edgeBoundary_freeGroupStep_div hK).le)
  -- `√(2k - 1)/k = ρ(μ) ≤ √(1 - Φ(μ)²)` gives `Φ(μ)² ≤ ((k - 1)/k)²`
  have hμ := isSymmetricStep_freeGroupStep (α := α)
  have hρ := walkSpectralRadius_le_sqrt_sq_sub_expansionConst_sq hμ.nonneg hμ.hasSum hμ.apply_inv
  rw [walkSpectralRadius_freeGroupStep, one_pow,
    Real.le_sqrt' (div_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)), div_pow,
    Real.sq_sqrt (by linarith)] at hρ
  have hΦ0 := expansionConst_nonneg h0
  rw [le_div_iff₀ (by linarith)]
  rw [div_le_iff₀ (by positivity)] at hρ
  nlinarith

/-- **The free group attains the expansion bound** (Lyons–Peres, §6.1 and Theorem 6.7). For the
simple random walk `μ` on the free group of rank `k ≥ 1`, the spectral radius and the expansion
constant satisfy `ρ(μ) = √(1 - Φ(μ)²)`: the bound `ρ ≤ √(1 - Φ²)` of
`TauCeti.walkSpectralRadius_le_sqrt_sq_sub_expansionConst_sq` is an equality, both sides being
`√(2k - 1)/k`. -/
theorem walkSpectralRadius_freeGroupStep_eq_sqrt_one_sub_expansionConst_sq [Nonempty α] :
    walkSpectralRadius ⇑(freeGroupStep α).coeff =
      √(1 - expansionConst ⇑(freeGroupStep α).coeff ^ 2) := by
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  rw [walkSpectralRadius_freeGroupStep, expansionConst_freeGroupStep,
    show (1 : ℝ) - ((Fintype.card α - 1) / Fintype.card α) ^ 2 =
      (2 * Fintype.card α - 1) / Fintype.card α ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk.le]

end TauCeti
