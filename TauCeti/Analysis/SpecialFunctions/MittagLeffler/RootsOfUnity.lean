/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.InfiniteSum.RootsOfUnity

/-!
# The Mittag-Leffler function summed over roots of unity

For `α ≥ 0`, complex `β`, `z` and a natural number `m`, summing `E_{α,β}` over the points
`z e^(2πih/m)`, `h < m`, keeps exactly the terms `z ^ k / Γ(α k + β)` of the series with `m ∣ k`:
`∑_{h < m} E_{α,β}(z e^(2πih/m)) = m E_{mα,β}(z ^ m)`. Both sides vanish for `m = 0`. For `α = 0`
the series converges only for `‖z‖ < 1` (or when `1 / Γ(β) = 0`), and the identity holds also
for the junk value `0` outside this disc. For `α < 0` the identity can fail: for `α = -1/2`,
`β = 1`, `m = 2` and `z = 1` both series on the left diverge, while `m E_{-1,1}(1) = 2`.

## Main results

* `TauCeti.sum_range_mittagLeffler_pow_mul`: for a primitive `m`-th root of unity `ζ`,
  `∑_{h < m} E_{α,β}(ζ ^ h z) = m E_{mα,β}(z ^ m)`.
* `TauCeti.sum_range_mittagLeffler_mul_exp`: the same with `ζ = e^(2πi/m)`,
  `∑_{h < m} E_{α,β}(z e^(2πih/m)) = m E_{mα,β}(z ^ m)`.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014. (4.4.1),
  p. 60, where the index `mα` on the right is misprinted as `α / m`.
-/

public section

noncomputable section

open Complex Finset

namespace TauCeti

/-- For `α = 0` the series of `E_{0,β}(w)` converges exactly when `‖w‖ < 1` or `Γ(β) = 0`; the
latter happens at the poles of `Γ`, where Mathlib's `Complex.Gamma` takes the value `0`. -/
private theorem summable_pow_div_Gamma_zero_mul_add_iff (β w : ℂ) :
    (Summable fun k : ℕ ↦ w ^ k / Complex.Gamma ((0 : ℝ) * k + β)) ↔
      Complex.Gamma β = 0 ∨ ‖w‖ < 1 := by
  simp only [ofReal_zero, zero_mul, zero_add]
  rcases eq_or_ne (Complex.Gamma β) 0 with hΓ | hΓ
  · simp [hΓ, summable_zero]
  · rw [summable_div_const_iff hΓ, summable_geometric_iff_norm_lt_one]
    simp [hΓ]

/-- **The Mittag-Leffler function summed over roots of unity.** For `α ≥ 0` and a primitive
`m`-th root of unity `ζ`, `∑_{h < m} E_{α,β}(ζ ^ h z) = m E_{mα,β}(z ^ m)`. -/
theorem sum_range_mittagLeffler_pow_mul {α : ℝ} (hα : 0 ≤ α) (β z : ℂ) {ζ : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) :
    ∑ h ∈ range m, mittagLeffler α β (ζ ^ h * z) = m * mittagLeffler (m * α) β (z ^ m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  -- the terms at `ζ ^ h * z` are the terms at `z` twisted by the character `k ↦ (ζ ^ h) ^ k`
  have hterm (h k : ℕ) : (ζ ^ h * z) ^ k / Complex.Gamma (α * k + β) =
      (ζ ^ h) ^ k * (z ^ k / Complex.Gamma (α * k + β)) := by
    rw [mul_pow, mul_div_assoc]
  have hnorm (h k : ℕ) : ‖(ζ ^ h * z) ^ k / Complex.Gamma (α * k + β)‖ =
      ‖z ^ k / Complex.Gamma (α * k + β)‖ := by
    rw [hterm, norm_mul, norm_pow, norm_pow, hζ.norm'_eq_one hm, one_pow, one_pow, one_mul]
  have hsumm (h : ℕ) : (Summable fun k : ℕ ↦ (ζ ^ h * z) ^ k / Complex.Gamma (α * k + β)) ↔
      Summable fun k : ℕ ↦ z ^ k / Complex.Gamma (α * k + β) := by
    rw [← summable_norm_iff, ← summable_norm_iff (E := ℂ)]
    simp only [hnorm]
  -- the term of index `m * j` at `z` is the term of index `j` of `E_{mα,β}(z ^ m)`
  have hsub (j : ℕ) : z ^ (m * j) / Complex.Gamma (α * ↑(m * j) + β) =
      (z ^ m) ^ j / Complex.Gamma (↑(m * α) * j + β) := by
    rw [pow_mul]
    congr 2
    push_cast
    ring
  by_cases hs : Summable fun k : ℕ ↦ z ^ k / Complex.Gamma (α * k + β)
  · have hfilter := hζ.hasSum_natCast_mul_apply_mul
      (a := fun h ↦ mittagLeffler α β (ζ ^ h * z)) fun h _ ↦ by
        rw [mittagLeffler_def]
        simpa only [hterm] using ((hsumm h).2 hs).hasSum
    simp only [hsub] at hfilter
    rw [hfilter.tsum_eq.symm, tsum_mul_left, mittagLeffler_def]
  · have hleft (h : ℕ) : mittagLeffler α β (ζ ^ h * z) = 0 := by
      rw [mittagLeffler_def]
      exact tsum_eq_zero_of_not_summable ((hsumm h).not.2 hs)
    rcases hα.eq_or_lt with rfl | hα
    · rw [summable_pow_div_Gamma_zero_mul_add_iff, not_or, not_lt] at hs
      have hright : ¬Summable fun j : ℕ ↦ (z ^ m) ^ j / Complex.Gamma (↑(m * 0 : ℝ) * j + β) := by
        rw [mul_zero, summable_pow_div_Gamma_zero_mul_add_iff, not_or, not_lt, norm_pow]
        exact ⟨hs.1, one_le_pow₀ hs.2⟩
      rw [mittagLeffler_def, tsum_eq_zero_of_not_summable hright, mul_zero]
      exact sum_eq_zero fun h _ ↦ hleft h
    · exact absurd (Complex.summable_norm_pow_div_Gamma_mul_add hα β z).of_norm hs

/-- **The Mittag-Leffler function summed over roots of unity.** For `α ≥ 0`,
`∑_{h < m} E_{α,β}(z e^(2πih/m)) = m E_{mα,β}(z ^ m)`. -/
theorem sum_range_mittagLeffler_mul_exp {α : ℝ} (hα : 0 ≤ α) (β z : ℂ) (m : ℕ) :
    ∑ h ∈ range m, mittagLeffler α β (z * exp (2 * Real.pi * I * h / m)) =
      m * mittagLeffler (m * α) β (z ^ m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [← sum_range_mittagLeffler_pow_mul hα β z (isPrimitiveRoot_exp m hm)]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [mul_comm z, ← exp_natCast_mul]
  congr 3
  ring

end TauCeti
