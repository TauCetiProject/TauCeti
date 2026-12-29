/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Growth of the Anger and Weber functions in the order

For fixed `z` and `ε > 0`, as `ν → ∞` in `ℂ` with `|ν - n| ≥ ε` for every integer `n`,

`𝐉_ν(z) = (sin(πν)/(πν)) (1 - νz/(ν² - 1) + O(ν⁻²))` (DLMF 11.11.5);

for fixed `z`, as `ν → ∞` in `ℂ`,

`𝐄_ν(z) = (2/(πν)) (sin²(πν/2) + (νz/(ν² - 1)) cos²(πν/2) + O(e^{π|Im ν|} ν⁻²))` (DLMF 11.11.6);

and, as the integer `n → ±∞`,
`𝐄_{2n}(z) ∼ 2z/((4n² - 1)π)` and `𝐄_{2n+1}(z) ∼ 2/((2n + 1)π)` (DLMF 11.11.7).

DLMF prints the error in 11.11.6 as `O(ν⁻²)`. That fails for complex `ν`: the remainder carries
the factors `sin²(πν/2)` and `cos²(πν/2)`, which grow like `e^{π|Im ν|}`, and at `z = 1`,
`ν = 1/2 + 10i` the error times `|ν|²` is about `1.05 × 10¹³`. On the real axis the corrected
error is DLMF's. DLMF also keeps `ν` away from the integers in 11.11.6; that restriction is not
needed, while in 11.11.5 it is: at `ν = n ∈ ℤ` the factor `sin(πν)` vanishes, but
`𝐉_n(z) = J_n(z)` does not vanish in general.

Write `𝐅₁₂(b₁, b₂; x) = Complex.regularizedHGFun {1} {b₁, b₂} x`. The proofs start from the power
series `𝐉_ν = cos(πν/2) S₁ + sin(πν/2) S₂` and `𝐄_ν = sin(πν/2) S₁ - cos(πν/2) S₂` with
`S₁ = 𝐅₁₂(1 + ν/2, 1 - ν/2; -z²/4)` and `S₂ = (z/2) 𝐅₁₂(3/2 + ν/2, 3/2 - ν/2; -z²/4)`
(DLMF 11.10.8–11.10.11). Suppose `ν ≠ ±(b + 2j)` for every `j ∈ ℕ`. Then the normalized factor
`Γ(b/2 + ν/2) Γ(b/2 - ν/2) 𝐅₁₂(b/2 + ν/2, b/2 - ν/2; -z²/4)` is
`∑ₖ xᵏ / ((b/2 + ν/2)ₖ (b/2 - ν/2)ₖ)` with `x = -z²/4`. For `2|b|² ≤ |ν|²` and distance
at least `ε > 0` from all these poles, the paired factor at index `j ≥ 1` has modulus at least
`εj/4` and the initial one at least `|ν|²/8`. Thus the normalized factor is `1 + O(ν⁻²)`.
The reflection formulas
`(ν/2) Γ(1 + ν/2)⁻¹ Γ(1 - ν/2)⁻¹ = sin(πν/2)/π` and
`(1/4 - ν²/4) Γ(3/2 + ν/2)⁻¹ Γ(3/2 - ν/2)⁻¹ = cos(πν/2)/π` then give the three expansions. At the
integer orders `2n` and `2n + 1` one of the two series drops out and the other is regular, since
`2n` keeps distance `1` from the odd integers and `2n + 1` from the even ones. Near the integers,
11.11.6 follows from the maximum modulus principle on the discs `|ν - n| ≤ 1/2`, on whose
boundary circles the bound away from the integers applies.

## Main results

* `Complex.isBigO_angerJ_large_order`: DLMF 11.11.5.
* `Complex.isBigO_weberE_large_order`: DLMF 11.11.6 with the corrected error term, for all
  large `ν`.
* `Complex.isEquivalent_weberE_two_mul_intCast`,
  `Complex.isEquivalent_weberE_two_mul_intCast_add_one`: DLMF 11.11.7.

## References

* *NIST Digital Library of Mathematical Functions*, §11.11(i), Eqs. 11.11.5–11.11.7,
  <https://dlmf.nist.gov/11.11>.

The statements, with the corrected error term of 11.11.6, and the series route to 11.11.5–11.11.6
follow B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, files
`DLMF/Struve/Asymptotics/AngerWeberExpansions.lean` (`weberE_large_order`,
`isEquivalent_weberE_two_mul_int`, `isEquivalent_weberE_two_mul_int_add_one`) and
`DLMF/Struve/Asymptotics/BinomialAndAnger.lean` (`angerJ_large_order`,
`AngerAsymptotics.integerProduct_tail_ge`); here the two tail estimates are one estimate for the
normalized hypergeometric factor, and 11.11.7 is derived from the same estimate instead of by
integration by parts.
-/

public section

noncomputable section

open Filter Asymptotics Bornology Topology
open scoped Real Nat

namespace Complex

/-! ### Auxiliary facts for the non-integer orders -/

/-- Halving the order and the center halves the separation from each pole. -/
private theorem half_separation {b ν : ℂ} {ε : ℝ} {j : ℕ}
    (h : ε ≤ ‖b + 2 * j + ν‖ ∧ ε ≤ ‖b + 2 * j - ν‖) :
    ε / 2 ≤ ‖b / 2 + j + ν / 2‖ ∧ ε / 2 ≤ ‖b / 2 + j - ν / 2‖ := by
  rw [show b / 2 + j + ν / 2 = (b + 2 * j + ν) / 2 by ring,
    show b / 2 + j - ν / 2 = (b + 2 * j - ν) / 2 by ring,
    norm_div, norm_div, Complex.norm_two]
  exact ⟨div_le_div_of_nonneg_right h.1 zero_le_two, div_le_div_of_nonneg_right h.2 zero_le_two⟩

/-- A point at distance at least `ε` from every integer keeps distance at least `ε` from the
numbers `±(b + 2j)`. -/
private theorem forall_le_norm_of_forall_le_norm_sub_intCast (b : ℕ) {ε : ℝ} {ν : ℂ}
    (hν : ∀ n : ℤ, ε ≤ ‖ν - n‖) (j : ℕ) :
    ε ≤ ‖(b + 2 * j : ℂ) + ν‖ ∧ ε ≤ ‖(b + 2 * j : ℂ) - ν‖ := by
  refine ⟨?_, ?_⟩
  · have h := hν (-(b + 2 * j : ℤ))
    rwa [show ν - ((-(b + 2 * j : ℤ) : ℤ) : ℂ) = (b + 2 * j : ℂ) + ν by push_cast; ring] at h
  · have h := hν (b + 2 * j : ℤ)
    rwa [norm_sub_rev, show ((b + 2 * j : ℤ) : ℂ) = (b + 2 * j : ℂ) by push_cast; ring] at h

/-- Both normalized factors, at `b = 2` and `b = 3`, are `1 + O(ν⁻²)` as `ν → ∞` away from the
integers. -/
private theorem isBigO_one_pair_sub_one (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ((fun ν : ℂ => Gamma (1 + ν / 2) * Gamma (1 - ν / 2) *
        regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) - 1)
      =O[cobounded ℂ ⊓ 𝓟 {ν | ∀ n : ℤ, ε ≤ ‖ν - n‖}] fun ν => ν ^ (-2 : ℤ)) ∧
    ((fun ν : ℂ => Gamma (3 / 2 + ν / 2) * Gamma (3 / 2 - ν / 2) *
        regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4) - 1)
      =O[cobounded ℂ ⊓ 𝓟 {ν | ∀ n : ℤ, ε ≤ ‖ν - n‖}] fun ν => ν ^ (-2 : ℤ)) := by
  let L := cobounded ℂ ⊓ 𝓟 {ν : ℂ | ∀ n : ℤ, ε ≤ ‖ν - n‖}
  have hl (b : ℕ) : Tendsto (fun ν : ℂ => ν / 2) L
      (cobounded ℂ ⊓ 𝓟 {μ | ∀ j : ℕ, ε / 2 ≤ ‖(b : ℂ) / 2 + j + μ‖ ∧
        ε / 2 ≤ ‖(b : ℂ) / 2 + j - μ‖}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · simp only [div_eq_mul_inv]
      exact (tendsto_mul_right_cobounded (inv_ne_zero two_ne_zero)).mono_left inf_le_left
    unfold L
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun ν hν j =>
      half_separation (forall_le_norm_of_forall_le_norm_sub_intCast b hν j)
  have hp : (fun ν : ℂ => (ν / 2) ^ (-2 : ℤ)) =O[L] fun ν => ν ^ (-2 : ℤ) := by
    simp only [div_eq_inv_mul, mul_zpow]
    exact (isBigO_refl _ _).const_mul_left _
  have bound (b : ℕ) := ((isBigO_Gamma_mul_Gamma_mul_regularizedHGFun_pair_sub_one
    ((b : ℂ) / 2) (half_pos hε) (-z ^ 2 / 4)).comp_tendsto (hl b)).trans hp
  constructor
  · simpa only [Function.comp_def, Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0)]
      using bound 2
  · simpa only [Function.comp_def, Nat.cast_ofNat] using bound 3

open Polynomial in
/-- `νz/(ν² - 1)` is bounded as `ν → ∞`. -/
private theorem isBigO_mul_div_sq_sub_one (z : ℂ) :
    (fun ν : ℂ => ν * z / (ν ^ 2 - 1)) =O[cobounded ℂ] fun _ => (1 : ℂ) := by
  have hd : (X : ℂ[X]).degree ≤ (X ^ 2 - C (1 : ℂ)).degree := by
    rw [degree_X, degree_X_pow_sub_C two_pos]
    exact_mod_cast (show 1 ≤ 2 by decide)
  have h := div_isBoundedUnder_of_isBigO
    ((isBigO_cobounded_of_degree_le hd).const_mul_left z)
  simpa [mul_comm z] using h.isBigO_one ℂ

/-- `sin²(πν/2)` and `cos²(πν/2)` are `O(e^{π|Im ν|})`. -/
private theorem isBigO_sq_exp {g : ℂ → ℂ} (hg : ∀ w, ‖g w‖ ≤ Real.exp |w.im|) (l : Filter ℂ) :
    (fun ν => g (π * ν / 2) ^ 2) =O[l] fun ν => (Real.exp (π * |ν.im|) : ℂ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun ν => ?_)
  have him : |(π * ν / 2 : ℂ).im| = π * |ν.im| / 2 := by
    rw [div_ofNat_im, im_ofReal_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  rw [norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  calc ‖g (π * ν / 2)‖ ^ 2 ≤ Real.exp (π * |ν.im| / 2) ^ 2 := by
        gcongr
        exact him ▸ hg _
    _ = Real.exp (π * |ν.im|) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- The reflection formula in the form used for `S₁`: `sin(πν/2) Γ(1 + ν/2) Γ(1 - ν/2) = πν/2`
when the two Gamma values are nonzero. -/
private theorem sin_mul_Gamma_mul_Gamma {ν : ℂ} (h₁ : Gamma (1 + ν / 2) ≠ 0)
    (h₂ : Gamma (1 - ν / 2) ≠ 0) :
    sin (π * ν / 2) * (Gamma (1 + ν / 2) * Gamma (1 - ν / 2)) = π * ν / 2 := by
  have h := mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (ν / 2)
  rw [← mul_div_assoc, eq_comm, div_eq_iff (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
  have hg : (Gamma (1 + ν / 2))⁻¹ * (Gamma (1 - ν / 2))⁻¹ *
      (Gamma (1 + ν / 2) * Gamma (1 - ν / 2)) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ h₁, inv_mul_cancel₀ h₂, one_mul]
  rw [h]
  linear_combination (ν / 2 * π) * hg

/-- The reflection formula in the form used for `S₂`:
`cos(πν/2) Γ(3/2 + ν/2) Γ(3/2 - ν/2) = π (1 - ν²)/4` when the two Gamma values are nonzero. -/
private theorem cos_mul_Gamma_mul_Gamma {ν : ℂ} (h₁ : Gamma (3 / 2 + ν / 2) ≠ 0)
    (h₂ : Gamma (3 / 2 - ν / 2) ≠ 0) :
    cos (π * ν / 2) * (Gamma (3 / 2 + ν / 2) * Gamma (3 / 2 - ν / 2)) = π * (1 - ν ^ 2) / 4 := by
  have h := mul_inv_Gamma_three_div_two_add_mul_inv_Gamma_three_div_two_sub (ν / 2)
  rw [← mul_div_assoc, eq_comm, div_eq_iff (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
  have hg : (Gamma (3 / 2 + ν / 2))⁻¹ * (Gamma (3 / 2 - ν / 2))⁻¹ *
      (Gamma (3 / 2 + ν / 2) * Gamma (3 / 2 - ν / 2)) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ h₁, inv_mul_cancel₀ h₂, one_mul]
  rw [h]
  linear_combination ((1 / 4 - (ν / 2) ^ 2) * π) * hg

/-- At a point at distance at least `ε > 0` from every integer, the four Gamma values of the
two series are nonzero. -/
private theorem Gamma_ne_zero_of_forall_le_norm_sub_intCast {ε : ℝ} (hε : 0 < ε) {ν : ℂ}
    (hν : ∀ n : ℤ, ε ≤ ‖ν - n‖) :
    (Gamma (1 + ν / 2) ≠ 0 ∧ Gamma (1 - ν / 2) ≠ 0) ∧
      Gamma (3 / 2 + ν / 2) ≠ 0 ∧ Gamma (3 / 2 - ν / 2) ≠ 0 := by
  have e₂ : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  have e₃ : ((3 : ℕ) : ℂ) / 2 = 3 / 2 := by norm_num
  obtain ⟨h₁, h₂⟩ := ne_neg_natCast_of_forall_le_norm ((2 : ℕ) / 2 : ℂ) (half_pos hε)
    (fun j => half_separation (forall_le_norm_of_forall_le_norm_sub_intCast 2 hν j))
  obtain ⟨h₃, h₄⟩ := ne_neg_natCast_of_forall_le_norm ((3 : ℕ) / 2 : ℂ) (half_pos hε)
    (fun j => half_separation (forall_le_norm_of_forall_le_norm_sub_intCast 3 hν j))
  rw [e₂] at h₁ h₂
  rw [e₃] at h₃ h₄
  exact ⟨⟨Gamma_ne_zero h₁, Gamma_ne_zero h₂⟩, Gamma_ne_zero h₃, Gamma_ne_zero h₄⟩

/-- At a point at distance at least `ε > 0` from every integer, `sin(πν/2)`, `cos(πν/2)` and
`ν² - 1` are nonzero. -/
private theorem ne_zero_of_forall_le_norm_sub_intCast {ε : ℝ} (hε : 0 < ε) {ν : ℂ}
    (hν : ∀ n : ℤ, ε ≤ ‖ν - n‖) :
    sin (π * ν / 2) ≠ 0 ∧ cos (π * ν / 2) ≠ 0 ∧ ν ^ 2 - 1 ≠ 0 := by
  have hne (n : ℤ) : ν ≠ n := fun h => by
    have := hν n
    rw [h, sub_self, norm_zero] at this
    linarith
  have hx := mem_integerComplement_of_forall_ne_intCast hne
  have hsin := sin_pi_mul_ne_zero hx
  have h₂ : sin (π * ν) = 2 * sin (π * ν / 2) * cos (π * ν / 2) := by
    rw [← sin_two_mul]
    ring_nf
  rw [h₂] at hsin
  refine ⟨fun h => hsin (by rw [h]; ring), fun h => hsin (by rw [h]; ring), ?_⟩
  simpa using sub_ne_zero.mpr (integerComplement_pow_two_ne_pow_two hx 1)

/-! ### Non-integer orders: DLMF 11.11.5 and 11.11.6 -/

/-- The two normalized remainders in terms of the same pair of series tails. -/
private theorem angerJ_weberE_remainders (z : ℂ) {ε : ℝ} (hε : 0 < ε) {ν : ℂ}
    (hν : ∀ n : ℤ, ε ≤ ‖ν - n‖) :
    let A := Gamma (1 + ν / 2) * Gamma (1 - ν / 2) *
      regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) - 1
    let B := Gamma (3 / 2 + ν / 2) * Gamma (3 / 2 - ν / 2) *
      regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4) - 1
    let r := ν * z / (ν ^ 2 - 1)
    A - r * B = π * ν / sin (π * ν) * angerJ ν z - (1 - r) ∧
    sin (π * ν / 2) ^ 2 * A + r * cos (π * ν / 2) ^ 2 * B =
      π * ν / 2 * weberE ν z - sin (π * ν / 2) ^ 2 - r * cos (π * ν / 2) ^ 2 := by
  dsimp only
  obtain ⟨⟨g₁, g₂⟩, g₃, g₄⟩ := Gamma_ne_zero_of_forall_le_norm_sub_intCast hε hν
  have hs := sin_mul_Gamma_mul_Gamma g₁ g₂
  have hc := cos_mul_Gamma_mul_Gamma g₃ g₄
  obtain ⟨hs₀, hc₀, hν₁⟩ := ne_zero_of_forall_le_norm_sub_intCast hε hν
  have hsin : sin (π * ν) = 2 * sin (π * ν / 2) * cos (π * ν / 2) := by
    rw [← sin_two_mul]
    ring_nf
  rw [angerJ_eq_regularizedHGFun, weberE_eq_regularizedHGFun, hsin]
  generalize Gamma (1 + ν / 2) * Gamma (1 - ν / 2) = G₁ at hs ⊢
  generalize Gamma (3 / 2 + ν / 2) * Gamma (3 / 2 - ν / 2) = G₃ at hc ⊢
  generalize regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) = R₁
  generalize regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4) = R₃
  generalize sin (π * ν / 2) = s at hs hs₀ ⊢
  generalize cos (π * ν / 2) = c at hc hc₀ ⊢
  constructor
  · field_simp
    linear_combination (4 * c * R₁ * (ν ^ 2 - 1)) * hs - (4 * s * ν * z * R₃) * hc
  · field_simp
    linear_combination (4 * s * R₁ * (ν ^ 2 - 1)) * hs + (4 * ν * z * c * R₃) * hc

/-- **DLMF 11.11.5.** For fixed `z` and `ε > 0`, as `ν → ∞` with `|ν - n| ≥ ε` for every integer
`n`, `πν/sin(πν) 𝐉_ν(z) = 1 - νz/(ν² - 1) + O(ν⁻²)`. -/
theorem isBigO_angerJ_large_order (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (fun ν => π * ν / sin (π * ν) * angerJ ν z - (1 - ν * z / (ν ^ 2 - 1)))
      =O[cobounded ℂ ⊓ 𝓟 {ν | ∀ n : ℤ, ε ≤ ‖ν - n‖}] fun ν => ν ^ (-2 : ℤ) := by
  obtain ⟨h₂, h₃⟩ := isBigO_one_pair_sub_one z hε
  have h := ((isBigO_mul_div_sq_sub_one z).mono inf_le_left).mul h₃
  simp only [one_mul] at h
  refine (h₂.sub h).congr' (eventually_inf_principal.2 (Eventually.of_forall fun ν hν => ?_))
    EventuallyEq.rfl
  exact (angerJ_weberE_remainders z hε hν).1

/-- DLMF 11.11.6 with the corrected error term, away from the integers: for fixed `z`, as
`ν → ∞` with `|ν - n| ≥ 1/2` for every integer `n`,
`(πν/2) 𝐄_ν(z) = sin²(πν/2) + (νz/(ν² - 1)) cos²(πν/2) + O(e^{π|Im ν|} ν⁻²)`. -/
private theorem isBigO_weberE_large_order_of_half_le_norm (z : ℂ) :
    (fun ν => π * ν / 2 * weberE ν z - sin (π * ν / 2) ^ 2 -
        ν * z / (ν ^ 2 - 1) * cos (π * ν / 2) ^ 2)
      =O[cobounded ℂ ⊓ 𝓟 {ν | ∀ n : ℤ, 1 / 2 ≤ ‖ν - n‖}]
        fun ν => (Real.exp (π * |ν.im|) : ℂ) * ν ^ (-2 : ℤ) := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨h₂, h₃⟩ := isBigO_one_pair_sub_one z hε
  have h₁ := (isBigO_sq_exp norm_sin_le_exp_abs_im _).mul h₂
  have h := (((isBigO_mul_div_sq_sub_one z).mono inf_le_left).mul
    (isBigO_sq_exp norm_cos_le_exp_abs_im _)).mul h₃
  simp only [one_mul] at h
  refine (h₁.add h).congr' (eventually_inf_principal.2 (Eventually.of_forall fun ν hν => ?_))
    EventuallyEq.rfl
  exact (angerJ_weberE_remainders z hε hν).2

/-- Transfer of a bound `‖f ν'‖ ≤ C e^{π|Im ν'|} / ‖ν'‖²`, valid for `‖ν'‖ ≥ R` at distance at least
`1/2` from the integers, to a bound in terms of a point `ν` with `‖ν' - ν‖ ≤ 1` and
`‖ν‖ ≥ |R| + 3`. -/
private theorem norm_le_of_forall_le_norm_sub_intCast {f : ℂ → ℂ} {C R : ℝ}
    (hR : ∀ ν' : ℂ, R ≤ ‖ν'‖ → (∀ n : ℤ, 1 / 2 ≤ ‖ν' - n‖) →
      ‖f ν'‖ ≤ C * (Real.exp (π * |ν'.im|) / ‖ν'‖ ^ 2))
    {ν ν' : ℂ} (hν : |R| + 3 ≤ ‖ν‖) (hS : ∀ n : ℤ, 1 / 2 ≤ ‖ν' - n‖) (hd : ‖ν' - ν‖ ≤ 1) :
    ‖f ν'‖ ≤ 4 * Real.exp π * |C| * (Real.exp (π * |ν.im|) / ‖ν‖ ^ 2) := by
  have h₁ : ‖ν‖ - 1 ≤ ‖ν'‖ := by
    have := norm_sub_norm_le ν ν'
    rw [norm_sub_rev] at hd
    linarith
  have him : |ν'.im| ≤ |ν.im| + 1 := by
    have := abs_im_le_norm (ν' - ν)
    rw [sub_im] at this
    linarith [abs_sub_abs_le_abs_sub ν'.im ν.im]
  have hb := hR ν' (by linarith [le_abs_self R, abs_nonneg R]) hS
  have hν₀ : 0 < ‖ν‖ := by linarith [abs_nonneg R]
  calc ‖f ν'‖ ≤ |C| * (Real.exp (π * |ν'.im|) / ‖ν'‖ ^ 2) :=
        hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ ≤ |C| * (Real.exp (π * (|ν.im| + 1)) / (‖ν‖ / 2) ^ 2) := by
        gcongr
        linarith [abs_nonneg R]
    _ = _ := by
        rw [mul_add, mul_one, Real.exp_add]
        ring

/-- **DLMF 11.11.6, with the corrected error term.** For fixed `z`, as `ν → ∞` in `ℂ`,
`(πν/2) 𝐄_ν(z) = sin²(πν/2) + (νz/(ν² - 1)) cos²(πν/2) + O(e^{π|Im ν|} ν⁻²)`. DLMF prints the
error as `O(ν⁻²)`, which is false for complex `ν`; the two forms agree on the real axis. DLMF also
keeps `ν` away from the integers, which is not needed. -/
theorem isBigO_weberE_large_order (z : ℂ) :
    (fun ν => π * ν / 2 * weberE ν z - sin (π * ν / 2) ^ 2 -
        ν * z / (ν ^ 2 - 1) * cos (π * ν / 2) ^ 2)
      =O[cobounded ℂ] fun ν => (Real.exp (π * |ν.im|) : ℂ) * ν ^ (-2 : ℤ) := by
  set F : ℂ → ℂ := fun ν => π * ν / 2 * weberE ν z - sin (π * ν / 2) ^ 2 -
    ν * z / (ν ^ 2 - 1) * cos (π * ν / 2) ^ 2
  have hg (ν : ℂ) : ‖(Real.exp (π * |ν.im|) : ℂ) * ν ^ (-2 : ℤ)‖ =
      Real.exp (π * |ν.im|) / ‖ν‖ ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_zpow, zpow_neg,
      zpow_ofNat, div_eq_mul_inv]
  obtain ⟨C, hC⟩ := (isBigO_weberE_large_order_of_half_le_norm z).bound
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 (eventually_inf_principal.1 hC)
  refine IsBigO.of_bound (4 * Real.exp π * |C|) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (|R| + 3)] with ν hν
  rw [hg]
  have hfar (ν' : ℂ) (hS : ∀ n : ℤ, 1 / 2 ≤ ‖ν' - n‖) (hd : ‖ν' - ν‖ ≤ 1) :=
    norm_le_of_forall_le_norm_sub_intCast (fun ν' h₁ h₂ => hg ν' ▸ hR (x := ν') h₁ h₂) hν hS hd
  by_cases hS : ∀ n : ℤ, 1 / 2 ≤ ‖ν - n‖
  · exact hfar ν hS (by simp)
  push Not at hS
  obtain ⟨n, hn⟩ := hS
  have hE : Differentiable ℂ fun ν => weberE ν z :=
    differentiable_weberE.comp (differentiable_id.prodMk (differentiable_const z))
  have hd : DifferentiableOn ℂ F (Metric.closedBall (n : ℂ) (1 / 2)) := by
    intro ν' hν'
    rw [Metric.mem_closedBall, dist_eq_norm] at hν'
    have h₂ : 2 ≤ ‖ν'‖ := by
      have h₃ := norm_sub_norm_le ν ν'
      have := norm_sub_le_norm_sub_add_norm_sub ν' (n : ℂ) ν
      rw [norm_sub_rev (n : ℂ) ν, norm_sub_rev ν' ν] at this
      linarith [abs_nonneg R]
    have h₀ : ν' ^ 2 - 1 ≠ 0 := fun h => by
      have : ‖ν'‖ ^ 2 = 1 := by rw [← norm_pow, show ν' ^ 2 = 1 by linear_combination h, norm_one]
      nlinarith
    exact (by fun_prop (disch := exact h₀) :
      DifferentiableAt ℂ (fun ν => π * ν / 2 * weberE ν z - sin (π * ν / 2) ^ 2 -
        ν * z / (ν ^ 2 - 1) * cos (π * ν / 2) ^ 2) ν').differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) (fun ν' hν' => hfar ν' (fun m => ?_) ?_)
    (subset_closure (Metric.mem_ball.2 (by rwa [dist_eq_norm])))
  all_goals rw [frontier_ball _ (by norm_num), mem_sphere_iff_norm] at hν'
  · exact hν'.ge.trans (TauCeti.norm_sub_intCast_le_of_norm_sub_le_half hν'.le m)
  · have := norm_sub_le_norm_sub_add_norm_sub ν' (n : ℂ) ν
    rw [norm_sub_rev (n : ℂ) ν, hν'] at this
    linarith

/-! ### Integer orders: DLMF 11.11.7 -/

/-- If `b + n` is odd, then every `b + 2j + n` and `b + 2j - n` is an odd integer, so it has
modulus at least `1`. -/
private theorem forall_one_le_norm_of_odd (b : ℕ) {n : ℤ} (h : Odd ((b : ℤ) + n)) (j : ℕ) :
    1 ≤ ‖(b + 2 * j : ℂ) + n‖ ∧ 1 ≤ ‖(b + 2 * j : ℂ) - n‖ := by
  obtain ⟨k, hk⟩ := h
  have key (m : ℤ) (hm : m ≠ 0) : 1 ≤ ‖(m : ℂ)‖ := by
    rw [norm_intCast]
    exact_mod_cast Int.one_le_abs hm
  refine ⟨?_, ?_⟩
  · have := key (b + 2 * j + n) (by omega)
    push_cast at this
    exact this
  · have := key (b + 2 * j - n) (by omega)
    push_cast at this
    exact this

/-- Along a progression of opposite parity to `b`, the normalized series is a multiplier
tending to one. The leading factor may vanish. -/
private theorem isEquivalent_of_odd_add (b : ℕ) (a : ℤ) (ha : Odd ((b : ℤ) + a))
    (z β : ℂ) (hβ : (b : ℂ) / 2 = β) {f g : ℤ → ℂ}
    (heq : ∀ n : ℤ, let ν : ℂ := 2 * n + a
      Gamma (β + ν / 2) ≠ 0 → Gamma (β - ν / 2) ≠ 0 →
      f n = Gamma (β + ν / 2) * Gamma (β - ν / 2) *
        regularizedHGFun {1} {β + ν / 2, β - ν / 2} (-z ^ 2 / 4) * g n) :
    f ~[cofinite] g := by
  have hmem (n : ℤ) (j : ℕ) :
      1 ≤ ‖(b + 2 * j : ℂ) + (2 * n + a)‖ ∧ 1 ≤ ‖(b + 2 * j : ℂ) - (2 * n + a)‖ := by
    obtain ⟨k, hk⟩ := ha
    have := forall_one_le_norm_of_odd b (n := 2 * n + a) ⟨k + n, by omega⟩ j
    push_cast at this
    exact this
  have h : Tendsto (fun n : ℤ => (n : ℂ)) cofinite (cobounded ℂ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hi : Function.Injective (fun n : ℤ => 2 * n + a) := fun x y h => by simpa using h
  have hf : Tendsto (fun n : ℤ => 2 * (n : ℂ) + a) cofinite (cobounded ℂ) := by
    simpa [Function.comp_def] using h.comp hi.tendsto_cofinite
  have hh : Tendsto (fun n : ℤ => (2 * (n : ℂ) + a) / 2) cofinite (cobounded ℂ) := by
    simp only [div_eq_mul_inv]
    exact (tendsto_mul_right_cobounded (inv_ne_zero two_ne_zero)).comp hf
  have hT := tendsto_Gamma_mul_Gamma_mul_regularizedHGFun_pair ((b : ℂ) / 2)
    (half_pos one_pos) (-z ^ 2 / 4) hh
    (Eventually.of_forall fun n j => half_separation (hmem n j))
  rw [hβ] at hT
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨_, hT, Eventually.of_forall fun n => ?_⟩
  obtain ⟨h₁, h₂⟩ := ne_neg_natCast_of_forall_le_norm ((b : ℂ) / 2) (half_pos one_pos)
    (fun j => half_separation (hmem n j))
  rw [hβ] at h₁ h₂
  exact heq n (Gamma_ne_zero h₁) (Gamma_ne_zero h₂)

/-- **DLMF 11.11.7, even orders.** For fixed `z`, `𝐄_{2n}(z) ∼ 2z/((4n² - 1)π)` as the integer
`n → ±∞`. -/
theorem isEquivalent_weberE_two_mul_intCast (z : ℂ) :
    (fun n : ℤ => weberE (2 * n) z) ~[cofinite] fun n => 2 * z / ((4 * n ^ 2 - 1) * π) := by
  refine isEquivalent_of_odd_add 3 0 ⟨1, by decide⟩ z (3 / 2) (by norm_num) ?_
  simp only [Int.cast_zero, add_zero]
  intro n h₃ h₄
  have hc := cos_mul_Gamma_mul_Gamma h₃ h₄
  have hs : sin (π * (2 * n) / 2) = 0 := by
    rw [show (π : ℂ) * (2 * n) / 2 = n * π by ring]
    exact sin_int_mul_pi n
  have hc₂ : cos (π * (2 * n) / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (π * (2 * n) / 2 : ℂ) - (sin (π * (2 * n) / 2)) * hs
  have hD : (4 * n ^ 2 - 1 : ℂ) ≠ 0 := fun h0 => by
    have h' : ((2 * n - 1) * (2 * n + 1) : ℤ) = 0 := by
      exact_mod_cast (show ((2 * n - 1) * (2 * n + 1) : ℂ) = 0 by linear_combination h0)
    rcases mul_eq_zero.1 h' with h' | h' <;> omega
  rw [weberE_eq_regularizedHGFun, hs]
  generalize Gamma (3 / 2 + 2 * (n : ℂ) / 2) * Gamma (3 / 2 - 2 * (n : ℂ) / 2) = G₃ at hc ⊢
  generalize regularizedHGFun {1} {3 / 2 + 2 * (n : ℂ) / 2, 3 / 2 - 2 * (n : ℂ) / 2} (-z ^ 2 / 4) =
    R₃
  generalize regularizedHGFun {1} {1 + 2 * (n : ℂ) / 2, 1 - 2 * (n : ℂ) / 2} (-z ^ 2 / 4) = R₁
  generalize cos (π * (2 * n) / 2) = c at hc hc₂ ⊢
  field_simp
  linear_combination (4 * z * R₃ * G₃) * hc₂ - (4 * z * R₃ * c) * hc

/-- **DLMF 11.11.7, odd orders.** For fixed `z`, `𝐄_{2n+1}(z) ∼ 2/((2n + 1)π)` as the integer
`n → ±∞`. -/
theorem isEquivalent_weberE_two_mul_intCast_add_one (z : ℂ) :
    (fun n : ℤ => weberE (2 * n + 1) z) ~[cofinite] fun n => 2 / ((2 * n + 1) * π) := by
  refine isEquivalent_of_odd_add 2 1 ⟨1, by decide⟩ z 1 (by norm_num) ?_
  simp only [Int.cast_one]
  intro n h₁ h₂
  have hs := sin_mul_Gamma_mul_Gamma h₁ h₂
  have hc : cos (π * (2 * n + 1) / 2) = 0 := by
    rw [show (π : ℂ) * (2 * n + 1) / 2 = n * π + π / 2 by ring, cos_add_pi_div_two,
      sin_int_mul_pi, neg_zero]
  have hs₂ : sin (π * (2 * n + 1) / 2) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (π * (2 * n + 1) / 2 : ℂ) -
      (cos (π * (2 * n + 1) / 2)) * hc
  have hD : (2 * n + 1 : ℂ) ≠ 0 := fun h0 => by
    have h' : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  rw [weberE_eq_regularizedHGFun, hc]
  generalize Gamma (1 + (2 * (n : ℂ) + 1) / 2) * Gamma (1 - (2 * (n : ℂ) + 1) / 2) = G₁ at hs ⊢
  generalize regularizedHGFun {1} {1 + (2 * (n : ℂ) + 1) / 2, 1 - (2 * (n : ℂ) + 1) / 2}
    (-z ^ 2 / 4) = R₁
  generalize regularizedHGFun {1} {3 / 2 + (2 * (n : ℂ) + 1) / 2, 3 / 2 - (2 * (n : ℂ) + 1) / 2}
    (-z ^ 2 / 4) = R₃
  generalize sin (π * (2 * n + 1) / 2) = s at hs hs₂ ⊢
  field_simp
  linear_combination (4 * R₁ * G₁) * hs₂ - (4 * R₁ * s) * hs

end Complex
