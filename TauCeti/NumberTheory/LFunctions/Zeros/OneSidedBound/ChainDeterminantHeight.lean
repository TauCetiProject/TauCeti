/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.RatioProducts
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AuxiliaryDenominator
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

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

/-- For a factored chain determinant ratio, suppose each special-value ratio `R p l` for
`p.1 < p.2` has inverse height at most `x₁`, and each single-lift ratio `Z₀' j / Z' j`
has height at most `d * (A / m - H)`, where `m` is the chain length. Then `Z₀ / Z`
has height at most `d * (b + A - m * H)`. The twist-modulus power costs no height
at embeddings whose prime is coprime to the modulus. -/
theorem heightLe_div_of_chain_factorization (D : AdmissibleData P vacuumBound x)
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
  have hm_sq : m ^ 2 ≤ 4 * x := by
    have h : ((2 : ℝ) ^ D.e) ^ 2 ≤ 4 * x := calc
      _ ≤ (2 * √(x : ℝ)) ^ 2 := by gcongr; exact D.length_mem.2
      _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg x)]; norm_num
    exact_mod_cast h
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hm₂ : 2 ≤ m := le_self_pow₀ (by norm_num) D.e_pos.ne'
  have hx₁ : 2 ≤ D.x₁ := (hm₂.trans D.chainLength_le_cutoff).trans hxx₁
  have hcost : 2 * m ^ 2 * t * D.x₁ ≤ D.b :=
    auxiliaryDenominatorCost_le hx₁ hxx₁
      ((pow_le_pow_right₀ D.x₁_pos (by decide)).trans D.pow_x₁_le_b) hm_sq D.rank_mem.2
  have hbudget : (pairs.card : ℝ) * t * D.x₁ ≤ D.b := by
    exact_mod_cast (calc
      pairs.card * t * D.x₁ ≤ m ^ 2 * t * D.x₁ := by gcongr
      _ ≤ 2 * m ^ 2 * t * D.x₁ := by gcongr; omega
      _ ≤ D.b := hcost)
  have hlifts := HeightLe.prod (s := (univ : Finset (Fin m))) (fun j _ ↦ hlift j)
  refine ((hscalar.pow d).mul hlifts).mono ?_ ?_
  · have hm : (m : ℝ) ≠ 0 := by dsimp [m]; positivity
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ ≤ d * D.b + m * (d * (A / m - H)) := by gcongr
      _ = _ := by field_simp; ring
  · intro ι
    have hratio : ((Z₀ / Z ι : ℝ) : ℂ) =
        (((N ι : ℝ) ^ (e : ℝ) : ℝ) * ∏ p ∈ pairs, ∏ l, (R p l ι : ℂ))⁻¹ ^ d *
          ∏ j, ((Z₀' j / Z' j ι : ℝ) : ℂ) := by
      have h : Z₀ / Z ι = ((N ι : ℝ) ^ (e : ℝ) * ∏ p ∈ pairs, ∏ l, R p l ι)⁻¹ ^ d *
          ∏ j, Z₀' j / Z' j ι := by
        simpa only [inv_div, mul_inv_rev, ← inv_pow, ← Finset.prod_inv_distrib, pairs, mul_comm]
          using congrArg Inv.inv (hfactor ι)
      exact_mod_cast h
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, hratio, le_refl]

end TauCeti.OneSidedBound.AdmissibleData
