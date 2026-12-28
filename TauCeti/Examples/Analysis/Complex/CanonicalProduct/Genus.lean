/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CanonicalProduct.Genus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Examples: the genus of a family of zeros

* The zeros `1, 2, 3, …` have genus one: `∑ 1 / n` diverges and `∑ 1 / n ^ 2` converges.
* The zeros `±1, ±2, ±3, …` also have genus one, so their genus-zero factors `1 ∓ z / n` do not
  converge absolutely and locally uniformly. Grouped in opposite pairs, they nevertheless
  multiply to the convergent product of the factors `1 - z ^ 2 / n ^ 2`.
* The zeros `1, 2, 4, 8, …` have genus zero, since `∑ 2 ^ -n = 2`, and the variable genera
  `p n = n` are admissible for them too; their tail bounds `2 ^ -(n + 1)` sum from `N` to
  `2 ^ -N`.
-/

public section

open Complex Filter

namespace TauCeti.CanonicalProductGenusExamples

/-- The `p`-series test for the zeros `n + 1`, `n : ℕ`: the series `∑ n, ‖n + 1‖ ^ -k` converges
exactly when `1 < k`. -/
theorem summable_norm_natCast_add_one_pow_inv_iff (k : ℕ) :
    (Summable fun n : ℕ ↦ (‖(n : ℂ) + 1‖ ^ k)⁻¹) ↔ 1 < k := by
  have h : (fun n : ℕ ↦ (‖(n : ℂ) + 1‖ ^ k)⁻¹) = fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
    ext n
    rw [← Nat.cast_add_one, norm_natCast]
  rw [h]
  exact (summable_nat_add_iff 1).trans Real.summable_nat_pow_inv

/-- The zeros `1, 2, 3, …` have genus one. -/
example : canonicalProductGenus (fun n : ℕ ↦ (n : ℂ) + 1) = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from Nat.cast_one.symm, canonicalProductGenus_eq_iff,
    summable_norm_natCast_add_one_pow_inv_iff]
  refine ⟨by norm_num, fun q hq ↦ ?_⟩
  rw [summable_norm_natCast_add_one_pow_inv_iff]
  omega

/-- The zeros `±1, ±2, ±3, …`, listed as `n + 1` and `-(n + 1)` over `ℕ ⊕ ℕ`, have the same
summable inverse powers as `1, 2, 3, …`. -/
theorem summable_norm_sumElim_natCast_add_one_pow_inv_iff (k : ℕ) :
    (Summable fun i ↦
      (‖Sum.elim (fun n : ℕ ↦ (n : ℂ) + 1) (fun n : ℕ ↦ -((n : ℂ) + 1)) i‖ ^ k)⁻¹) ↔ 1 < k := by
  rw [← summable_norm_natCast_add_one_pow_inv_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Summable.sum _ ?_ ?_⟩
  · simpa only [Function.comp_def, Sum.elim_inl] using h.comp_injective Sum.inl_injective
  · simpa only [Function.comp_def, Sum.elim_inl] using h
  · simpa only [Function.comp_def, Sum.elim_inr, norm_neg] using h

/-- The zeros `±1, ±2, ±3, …` have genus one as well. -/
example : canonicalProductGenus
    (Sum.elim (fun n : ℕ ↦ (n : ℂ) + 1) (fun n : ℕ ↦ -((n : ℂ) + 1))) = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from Nat.cast_one.symm, canonicalProductGenus_eq_iff,
    summable_norm_sumElim_natCast_add_one_pow_inv_iff]
  refine ⟨by norm_num, fun q hq ↦ ?_⟩
  rw [summable_norm_sumElim_natCast_add_one_pow_inv_iff]
  omega

/-- So the genus-zero factors over `±1, ±2, ±3, …` do not converge absolutely and locally
uniformly. -/
example : ¬SummableLocallyUniformly fun i z ↦ ‖weierstrassFactor 0
    (z / Sum.elim (fun n : ℕ ↦ (n : ℂ) + 1) (fun n : ℕ ↦ -((n : ℂ) + 1)) i) - 1‖ := by
  rw [← summable_norm_pow_inv_iff_summableLocallyUniformly,
    summable_norm_sumElim_natCast_add_one_pow_inv_iff]
  omega

/-- Grouped in opposite pairs, the genus-zero factors over `±1, ±2, ±3, …` nevertheless multiply
to a convergent product: the pair at `n + 1` is `1 - z ^ 2 / (n + 1) ^ 2`. -/
example (z : ℂ) : Multipliable fun n : ℕ ↦
    weierstrassFactor 0 (z / ((n : ℂ) + 1)) * weierstrassFactor 0 (z / -((n : ℂ) + 1)) := by
  have hpair (n : ℕ) :
      weierstrassFactor 0 (z / ((n : ℂ) + 1)) * weierstrassFactor 0 (z / -((n : ℂ) + 1)) =
        1 + -z ^ 2 / ((n : ℂ) + 1) ^ 2 := by
    have h0 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    simp only [weierstrassFactor_zero_left]
    field_simp
    ring
  simp_rw [hpair]
  refine multipliable_one_add_of_summable ?_
  refine (((summable_norm_natCast_add_one_pow_inv_iff 2).mpr one_lt_two).mul_left
    (‖z‖ ^ 2)).congr fun n ↦ ?_
  rw [norm_div, norm_neg, norm_pow, norm_pow, div_eq_mul_inv]

/-- The zeros `2 ^ n` have genus zero, since `∑ 2 ^ -n` converges. -/
example : canonicalProductGenus (fun n : ℕ ↦ (2 : ℂ) ^ n) = 0 := by
  rw [canonicalProductGenus_eq_zero_iff]
  simpa [inv_pow] using summable_geometric_two

/-- The variable genera `p n = n` are admissible for the zeros `2 ^ n`, as for every sequence of
zeros tending to infinity. -/
example (R : ℝ) : Summable fun n : ℕ ↦ (R / ‖(2 : ℂ) ^ n‖) ^ (n + 1) := by
  refine Tendsto.summable_div_pow_succ ?_ R
  simpa using tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two

/-- With ratio at most `1 / 2`, the tail bound `2 ^ -(n + 1)` of the variable genera sums from
`n = N` to `2 ^ -N`; indexed from one, the tail from `N` sums to `2 ^ (1 - N)`. -/
example (N : ℕ) : ∑' n : ℕ, (1 / 2 : ℝ) ^ (N + n + 1) = (1 / 2) ^ N := by
  simp_rw [pow_add, pow_one, tsum_mul_right, tsum_mul_left, tsum_geometric_two]
  ring

end TauCeti.CanonicalProductGenusExamples
