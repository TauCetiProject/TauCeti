/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.DiscLimit
import TauCeti.Algebra.Field.Basic

/-!
# The pairing of Li's test functions over the zeros

For Li's test functions `Gₙ(s) = 1 - (1 - 1 / s) ^ n` (`liTestFunction`), the pairing
`∑_ρ m_ρ Gₙ(ρ) conj (Gₖ(1 - conj ρ))` over the zeros of the completed Riemann zeta function,
counted with multiplicity `m_ρ = zetaZeroMult ρ`, converges absolutely and equals
`λₙ + λₖ - λ_|n - k|` in terms of the Li coefficients `λₙ = liCoeff n`. On the diagonal it is
`2 λₙ`, so positivity of this Hermitian form on the span of the `Gₙ` is a statement about the
Li coefficients.

With `u = 1 - 1 / ρ` one has `conj (Gₖ(1 - conj ρ)) = 1 - u⁻ᵏ`, so each term of the pairing is
`(1 - uⁿ) (1 - u⁻ᵏ) = (1 - uⁿ) + (1 - u⁻ᵏ) - (1 - uⁿ⁻ᵏ)`. Both factors are `O(1 / ‖ρ‖)`, which
gives absolute convergence. The three pieces on the right do not converge absolutely
separately, but their sums over the discs `‖ρ‖ ≤ T` tend to the Li coefficients
(`TauCeti.LFunctions.tendsto_liCoeff`, `TauCeti.LFunctions.tendsto_liCoeff_div_sub_one`), and
so do the sums of the pairing itself.

## Main results

* `TauCeti.LFunctions.summable_zetaZeroMult_mul_liTestFunction_mul_conj`: the pairing converges
  absolutely.
* `TauCeti.LFunctions.tsum_zetaZeroMult_mul_liTestFunction_mul_conj`: its value is
  `λₙ + λₖ - λ_|n - k|`, and `2 λₙ` on the diagonal
  (`TauCeti.LFunctions.tsum_zetaZeroMult_mul_liTestFunction_mul_conj_self`).

## References

* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4,
  Theorem 3.1, equations (3.3)–(3.4), p. 13.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- The pairing `∑_ρ m_ρ Gₙ(ρ) conj (Gₖ(1 - conj ρ))` of two Li test functions over the zeros of
the completed Riemann zeta function converges absolutely. -/
theorem summable_zetaZeroMult_mul_liTestFunction_mul_conj (n k : ℕ) :
    Summable fun ρ : ℂ ↦
      (zetaZeroMult ρ : ℂ) * (liTestFunction n ρ * conj (liTestFunction k (1 - conj ρ))) := by
  simpa only [nsmul_eq_mul] using summable_zetaZeroMult_smul_of_isBigO
    (((isBigO_liTestFunction n).mul (isBigO_conj_liTestFunction_one_sub_conj k)).congr_right
      fun s ↦ (sq s⁻¹).symm)

/-- A pointwise relation `a + c = b + d` at the zeros gives the relation
`Sₜ(a) = Sₜ(b) + Sₜ(d) - Sₜ(c)` between the multiplicity-weighted sums over each disc
`‖ρ‖ ≤ T`. -/
private theorem finsum_norm_le_zetaZeroMult_mul_eq_add_sub {a b c d : ℂ → ℂ}
    (h : ∀ ρ, zetaZeroMult ρ ≠ 0 → a ρ + c ρ = b ρ + d ρ) (T : ℝ) :
    ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * a ρ =
      ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * b ρ +
        ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * d ρ -
          ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * c ρ := by
  have hfin (g : ℂ → ℂ) :=
    finite_setOf_norm_le_inter_support_of_zetaZeroMult (f := fun ρ ↦ (zetaZeroMult ρ : ℂ) * g ρ)
      (fun ρ hm ↦ by simp [hm]) T
  rw [eq_sub_iff_add_eq, ← finsum_mem_add_distrib' (hfin _) (hfin _),
    ← finsum_mem_add_distrib' (hfin _) (hfin _)]
  refine finsum_mem_congr rfl fun ρ _ ↦ ?_
  rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
  · simp [hm]
  · rw [← mul_add, ← mul_add, h ρ hm]

/-- At a zero `ρ`, write `u = 1 - 1 / ρ`, so that `ρ / (ρ - 1) = u⁻¹`. Then the term
`Gₗ₊ᵢ(ρ) conj (Gₗ₊ⱼ(1 - conj ρ)) = (1 - uˡ⁺ⁱ) (1 - u⁻⁽ˡ⁺ʲ⁾)` of the pairing satisfies
`Gₗ₊ᵢ(ρ) conj (Gₗ₊ⱼ(1 - conj ρ)) + (1 - uⁱ u⁻ʲ) = (1 - uˡ⁺ⁱ) + (1 - u⁻⁽ˡ⁺ʲ⁾)`. -/
private theorem liTestFunction_add_mul_conj_add_one_sub {ρ : ℂ} (hm : zetaZeroMult ρ ≠ 0)
    (i l j : ℕ) :
    liTestFunction (l + i) ρ * conj (liTestFunction (l + j) (1 - conj ρ)) +
        (1 - (1 - 1 / ρ) ^ i * (ρ / (ρ - 1)) ^ j) =
      (1 - (1 - 1 / ρ) ^ (l + i)) + (1 - (ρ / (ρ - 1)) ^ (l + j)) := by
  have h1 : ρ ≠ 1 := by rintro rfl; exact hm zetaZeroMult_one
  have hpow : (1 - 1 / ρ) ^ (l + i) * (ρ / (ρ - 1)) ^ (l + j) =
      (1 - 1 / ρ) ^ i * (ρ / (ρ - 1)) ^ j := by
    rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, one_sub_one_div_mul_div_sub_one
      (by rintro rfl; exact hm zetaZeroMult_zero) h1, one_pow, one_mul]
  rw [conj_liTestFunction_one_sub_conj _ h1, liTestFunction_def]
  linear_combination hpow

/-- **The pairing of Li's test functions.** The pairing
`∑_ρ m_ρ Gₙ(ρ) conj (Gₖ(1 - conj ρ))` of two Li test functions over the zeros of the completed
Riemann zeta function is `λₙ + λₖ - λ_|n - k|`, where `λₙ = liCoeff n`. -/
theorem tsum_zetaZeroMult_mul_liTestFunction_mul_conj (n k : ℕ) :
    ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * (liTestFunction n ρ * conj (liTestFunction k (1 - conj ρ))) =
      (liCoeff n : ℂ) + liCoeff k - liCoeff (max n k - min n k) := by
  -- The sums over the discs `‖ρ‖ ≤ T` tend to the absolutely convergent pairing.
  refine tendsto_nhds_unique (tendsto_finsum_norm_le_of_hasSum
    (summable_zetaZeroMult_mul_liTestFunction_mul_conj n k).hasSum fun ρ hm ↦ by simp [hm]) ?_
  -- Write `n` and `k` as `k + j` and `k`, or as `n` and `n + j`; then `|n - k| = j`, and on each
  -- disc the pairing splits into three sums, each tending to a Li coefficient.
  rcases le_total k n with hkn | hnk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    simp only [le_add_iff_nonneg_right, zero_le, max_eq_left, min_eq_right,
      Nat.add_sub_cancel_left]
    refine (((tendsto_liCoeff (k + j)).add (tendsto_liCoeff_div_sub_one k)).sub
      (tendsto_liCoeff j)).congr fun T ↦
        (finsum_norm_le_zetaZeroMult_mul_eq_add_sub (fun ρ hm ↦ ?_) T).symm
    simpa only [add_zero, pow_zero, mul_one] using
      liTestFunction_add_mul_conj_add_one_sub hm j k 0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
    simp only [le_add_iff_nonneg_right, zero_le, max_eq_right, min_eq_left,
      Nat.add_sub_cancel_left]
    refine (((tendsto_liCoeff n).add (tendsto_liCoeff_div_sub_one (n + j))).sub
      (tendsto_liCoeff_div_sub_one j)).congr fun T ↦
        (finsum_norm_le_zetaZeroMult_mul_eq_add_sub (fun ρ hm ↦ ?_) T).symm
    simpa only [add_zero, pow_zero, one_mul] using
      liTestFunction_add_mul_conj_add_one_sub hm 0 n j

/-- On the diagonal, the pairing `∑_ρ m_ρ Gₙ(ρ) conj (Gₙ(1 - conj ρ))` of a Li test function with
itself is `2 λₙ`. -/
theorem tsum_zetaZeroMult_mul_liTestFunction_mul_conj_self (n : ℕ) :
    ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * (liTestFunction n ρ * conj (liTestFunction n (1 - conj ρ))) =
      2 * liCoeff n := by
  simp [tsum_zetaZeroMult_mul_liTestFunction_mul_conj, two_mul]

end TauCeti.LFunctions
