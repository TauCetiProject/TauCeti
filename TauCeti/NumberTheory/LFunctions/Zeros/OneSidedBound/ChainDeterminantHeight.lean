/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.RatioProducts
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The height of the inverse determinant ratio of a theta-lift chain

Inverting the chain determinant factorization separates the single-lift determinant ratios
from the scalar involving all pairs of distinct lifts. The cost of that scalar is at most
`b` before it is raised to the target dimension. Summing the single-lift costs then gives
the determinant-height budget for the lower covolume bound.

The normalization follows `New.Data.heightLe_chainDeterminant_one_div` in
`grh/src/New/Determinant/Twist/LongForms.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Finset Real TauCeti.PrimePadicIso
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- With chain length `m` and rank increment `t`, the scalar from the quotient pairs costs
at most `m² * t * x₁ ≤ b`, whether or not all `m²` pairs contribute. -/
private theorem quotient_pair_budget_le (D : AdmissibleData P vacuumBound x) :
    ((2 : ℝ) ^ D.e) ^ 2 * (5 * (3 : ℝ) ^ D.e') * D.x₁ ≤ D.b := by
  have hx : 60 ≤ (x : ℝ) := calc
    60 ≤ log (D.b : ℝ) ^ 2 := by nlinarith [D.sixty_four_le_log_b]
    _ ≤ log (D.b : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hm := pow_le_pow_left₀ (by positivity) D.length_mem.2 2
  have hm' : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := by
    calc
      _ ≤ (2 * √(x : ℝ)) ^ 2 := hm
      _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
  have hr : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hcut : x ^ (7 : ℕ) ≤ D.x₁ :=
    (pow_le_pow_right₀ D.x_pos (by decide)).trans D.pow_x_le_x₁
  have hb : D.x₁ ^ (2 : ℕ) ≤ D.b :=
    (pow_le_pow_right₀ D.x₁_pos (by decide)).trans D.pow_x₁_le_b
  calc
    _ ≤ (4 * (x : ℝ)) * (5 * (3 * (x : ℝ) ^ 5)) * D.x₁ := by gcongr
    _ = (60 * (x : ℝ) ^ 6) * D.x₁ := by ring
    _ ≤ ((x : ℝ) * (x : ℝ) ^ 6) * D.x₁ := by gcongr
    _ = (x : ℝ) ^ 7 * D.x₁ := by ring
    _ ≤ (D.x₁ : ℝ) ^ 2 := by rw [sq]; gcongr; exact_mod_cast hcut
    _ ≤ D.b := by exact_mod_cast hb

/-- The height of `Z₀ / Z` for a factored chain determinant ratio. Each quotient pair
`i < j` carries one product of `t` special-value ratios. Inverting the factorization and
summing the `m` single-lift height budgets leaves the rank-scaled direction amount with a
minus sign. The power of the twist modulus costs no height at the chosen embeddings. -/
theorem heightLe_chainDeterminant_one_div (D : AdmissibleData P vacuumBound x)
    {N : PrimePadicIso → ℕ} (hN : ∀ ι : PrimePadicIso, ι.prime.Coprime (N ι)) (e : ℚ) (d : ℕ)
    {Z₀ : ℝ} {Z : PrimePadicIso → ℝ} (A H : ℝ) :
    let m := 2 ^ D.e
    let t := 5 * 3 ^ D.e'
    ∀ {R : (Fin m × Fin m) → Fin t → PrimePadicIso → ℝ}
      {Z₀' : Fin m → ℝ} {Z' : Fin m → PrimePadicIso → ℝ},
    (∀ p : Fin m × Fin m, p.1 < p.2 → ∀ l, HeightLe (fun ι ↦ ((R p l ι)⁻¹ : ℝ)) D.x₁) →
    (∀ j, HeightLe (fun ι ↦ ((Z₀' j / Z' j ι : ℝ) : ℂ)) (d * (A / m - H))) →
    (∀ ι, Z ι / Z₀ = ((N ι : ℝ) ^ (e : ℝ) *
        (∏ p ∈ univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), ∏ l, R p l ι)) ^ d *
      ∏ j, Z' j ι / Z₀' j) →
    HeightLe (fun ι ↦ ((Z₀ / Z ι : ℝ) : ℂ)) (d * (D.b + A - m * H)) := by
  intro m t R Z₀' Z' hpair hlift hfactor
  let pairs := (univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2
  have hcard : pairs.card ≤ m ^ 2 := by
    simpa [Fintype.card_prod, sq] using card_filter_le (s := (univ : Finset (Fin m × Fin m)))
      (fun p ↦ p.1 < p.2)
  have hscalar := heightLe_inv_rpow_mul_prod (A := pairs) (B := fun _ ↦ univ)
    (f := fun p l ι ↦ (R p l ι : ℂ)) (Nat.cast_nonneg D.x₁)
    (t := t) (by simp) (fun p hp l _ ↦ by
      simpa only [Complex.ofReal_inv] using hpair p (mem_filter.mp hp).2 l) hN e
  have hbudget : (pairs.card : ℝ) * t * D.x₁ ≤ D.b := calc
    _ ≤ ((m : ℝ) ^ 2) * t * D.x₁ := by gcongr; exact_mod_cast hcard
    _ ≤ _ := by simpa [m, t] using D.quotient_pair_budget_le
  have hlifts := HeightLe.prod (s := (univ : Finset (Fin m))) (fun j _ ↦ hlift j)
  refine ((hscalar.pow d).mul hlifts).mono ?_ ?_
  · have hm : (m : ℝ) ≠ 0 := by dsimp [m]; positivity
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ ≤ d * D.b + m * (d * (A / m - H)) := by gcongr
      _ = _ := by field_simp; ring
  · intro ι
    have h := congrArg Inv.inv (hfactor ι)
    simp only [inv_div, mul_inv_rev] at h
    rw [h, mul_comm]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_prod,
      Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Complex.ofReal_div, pairs]
    rw [inv_pow, ← Finset.prod_inv_distrib]
    simpa only [inv_div] using le_refl _

end TauCeti.OneSidedBound.AdmissibleData
