/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import TauCeti.Analysis.Asymptotics.CircleMethod
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Combinatorics.Enumerative.Partition.DistinctParts.Basic
import TauCeti.Combinatorics.Enumerative.Partition.ModularTransformation

/-!
# The number of partitions into distinct parts

The number `Q(n)` of partitions of `n` into distinct parts satisfies
`Q(n) ∼ e^{π √(n/3)} / (4 · 3^{1/4} n^{3/4})`.

The generating function is `∑ Q(n) qⁿ = P(q) / P(q²)`, where `P` is the partition generating
function. At `q = e^{-z}` the modular transformation of `P` applies to numerator and denominator,
at `z` and at `2z`. The square-root factors of the two cancel up to the constant `1/√2`, and
`π² / (6z) - π² / (12z) = π² / (12z)`, so the quotient behaves like `e^{π² / (12z)} / √2` as
`z → 0` in the cone `|Im z| ≤ Re z`. On the minor arcs `z = t + iθ`, `t ≤ |θ| ≤ π`, it is smaller
than its value at `t` by the factor `e^{1 - 1/(22t)}`. The coefficient theorem
`TauCeti.isEquivalent_coeff_of_saddleCone` turns these two facts into the formula.

## Main results

* `TauCeti.tendsto_partitionGenFun_div_exp_neg_div`: `P(e^{-z}) / P(e^{-2z}) ∼ e^{π² / (12z)} / √2`
  as `Re (1 / z) → ∞`.
* `TauCeti.isEquivalent_card_distincts`: `Q(n) ∼ e^{π √(n/3)} / (4 · 3^{1/4} n^{3/4})`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note VIII.24, pp. 579–580.
* NIST Digital Library of Mathematical Functions, 26.10.16, <https://dlmf.nist.gov/26.10>, where
  the denominator is written `(768 n³)^{1/4}`.
-/

public section

open Complex Filter Finset Topology Asymptotics
open scoped Real

namespace TauCeti

/-! ### The behaviour at `q = 1` -/

/-- **The behaviour of the generating function of partitions into distinct parts at `q = 1`**:
`P(q) / P(q²)` at `q = e^{-z}`, divided by `e^{π² / (12z)} / √2`, tends to `1` as
`Re (1 / z) → ∞`. In a closed cone `|z| ≤ c Re z` this is the limit `z → 0`. -/
theorem tendsto_partitionGenFun_div_exp_neg_div {l : Filter ℂ}
    (hl : Tendsto (fun z ↦ (z⁻¹).re) l atTop) :
    Tendsto (fun z ↦ partitionGenFun (cexp (-z)) / partitionGenFun (cexp (-z) ^ 2) /
      (((√2)⁻¹ : ℝ) * cexp (π ^ 2 / (12 * z)))) l (𝓝 1) := by
  -- The modular transformation at `2z`.
  have hl2 : Tendsto (fun z ↦ (z⁻¹).re) (l.map (2 * ·)) atTop := by
    refine tendsto_map'_iff.2 ((hl.const_mul_atTop (inv_pos.2 two_pos)).congr fun z ↦ ?_)
    rw [Function.comp_apply, mul_inv, ← ofReal_ofNat, ← ofReal_inv, re_ofReal_mul]
  have h := (tendsto_partitionGenFun_exp_neg_div hl).div
    ((tendsto_partitionGenFun_exp_neg_div hl2).comp tendsto_map) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hs : Complex.sqrt (z / (2 * π)) ≠ 0 := by
    simp [Complex.sqrt_eq_zero_iff, hz0, Real.pi_ne_zero]
  have hsqrt : Complex.sqrt (2 * z / (2 * π)) = √2 * Complex.sqrt (z / (2 * π)) := by
    rw [mul_div_assoc, ← ofReal_ofNat, sqrt_ofReal_mul zero_le_two,
      sqrt_ofReal_of_nonneg zero_le_two]
  have hexp : cexp (π ^ 2 / (6 * z)) = cexp (π ^ 2 / (6 * (2 * z))) * cexp (π ^ 2 / (12 * z)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    norm_num
  have hq : cexp (-z) ^ 2 = cexp (-(2 * z)) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : (√2 : ℂ) ≠ 0 := by simp
  simp only [Pi.div_apply, Function.comp_apply]
  rw [hsqrt, hexp, hq, ofReal_inv]
  field_simp

/-- On the minor arcs `t ≤ |θ| ≤ π`, for small `t`, `P(q) / P(q²)` at `q = e^{-(t + iθ)}` is smaller
than `e^{π² / (12t)}` by a constant times the factor `e^{-1/(22t)}`. -/
private theorem eventually_norm_partitionGenFun_div_exp_neg_le :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π →
      ‖partitionGenFun (cexp (-(t + θ * I))) / partitionGenFun (cexp (-(t + θ * I)) ^ 2)‖ ≤
        2 * Real.exp 1 * t ^ (0 : ℝ) * Real.exp ((π ^ 2 / 12 - 1 / 22) / t) := by
  have hl : Tendsto (fun z : ℂ ↦ (z⁻¹).re) ((𝓝[>] (0 : ℝ)).map (↑)) atTop :=
    tendsto_map'_iff.2 (tendsto_inv_nhdsGT_zero.congr fun t ↦ by simp)
  have h := ((tendsto_partitionGenFun_div_exp_neg_div hl).comp tendsto_map).norm
  rw [norm_one] at h
  filter_upwards [h.eventually_lt_const one_lt_two, self_mem_nhdsWithin] with t ht ht0 θ hθ1 hθ2
  -- On the real axis the quotient is at most `2 e^{π² / (12t)}`.
  have hreal : ‖partitionGenFun (Real.exp (-t)) / partitionGenFun ((Real.exp (-t) : ℂ) ^ 2)‖ ≤
      2 * Real.exp (π ^ 2 / (12 * t)) := by
    -- The denominator in `ht` is the cast of a positive real number.
    have hcast : ((√2)⁻¹ : ℝ) * cexp (π ^ 2 / (12 * t)) =
        ((√2)⁻¹ * Real.exp (π ^ 2 / (12 * t)) : ℝ) := by simp
    have hpos : 0 < (√2)⁻¹ * Real.exp (π ^ 2 / (12 * t)) := by positivity
    have ht' : ‖partitionGenFun (Real.exp (-t)) / partitionGenFun ((Real.exp (-t) : ℂ) ^ 2)‖ <
        2 * ((√2)⁻¹ * Real.exp (π ^ 2 / (12 * t))) := by
      rw [← div_lt_iff₀ hpos, ← Complex.norm_of_nonneg hpos.le, ← norm_div, ← hcast]
      simpa using ht
    refine ht'.le.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) ?_)
      zero_le_two)
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  refine (norm_partitionGenFun_div_exp_neg_le_of_le_abs hθ1 hθ2).trans
    ((mul_le_mul_of_nonneg_right hreal (Real.exp_nonneg _)).trans_eq ?_)
  have ht0' : t ≠ 0 := (Set.mem_Ioi.1 ht0).ne'
  rw [Real.rpow_zero, mul_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-! ### The asymptotic formula -/

/-- The constants of the coefficient theorem for partitions into distinct parts. -/
private theorem distincts_const (n : ℕ) :
    (√2)⁻¹ * ((π ^ 2 / 12) ^ ((0 : ℝ) / 2 + 1 / 4) * Real.exp (2 * √(π ^ 2 / 12 * n)) /
      (2 * √π * (n : ℝ) ^ ((0 : ℝ) / 2 + 3 / 4))) =
      Real.exp (π * √(n / 3)) / (4 * 3 ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  have hexp : 2 * √(π ^ 2 / 12 * n) = π * √(n / 3) := by
    rw [show π ^ 2 / 12 * n = (π / 2) ^ 2 * (n / 3) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  -- Both sides are nonnegative, so it is enough to compare their fourth powers.
  have hroot : (√2)⁻¹ * (π ^ 2 / 12) ^ (1 / 4 : ℝ) = √π / (2 * 3 ^ (1 / 4 : ℝ)) := by
    have hrpow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
      simpa using Real.rpow_inv_natCast_pow hx four_ne_zero
    have hsqrt {x : ℝ} (hx : 0 ≤ x) : √x ^ 4 = x ^ 2 := by
      rw [show √x ^ 4 = (√x ^ 2) ^ 2 by ring, Real.sq_sqrt hx]
    refine (pow_left_inj₀ (by positivity) (by positivity) four_ne_zero).1 ?_
    simp only [mul_pow, div_pow, inv_pow, hsqrt zero_le_two, hsqrt Real.pi_nonneg,
      hrpow zero_le_three, hrpow (by positivity : 0 ≤ π ^ 2 / 12)]
    ring
  rw [hexp, zero_div, zero_add, zero_add]
  calc
    _ = (√2)⁻¹ * (π ^ 2 / 12) ^ (1 / 4 : ℝ) * Real.exp (π * √(n / 3)) /
        (2 * √π * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
    _ = _ := by
      rw [hroot]
      field_simp
      norm_num

/-- **The number of partitions into distinct parts**: the number `Q(n)` of partitions of `n` into
distinct parts satisfies `Q(n) ∼ e^{π √(n/3)} / (4 · 3^{1/4} n^{3/4})`. -/
theorem isEquivalent_card_distincts :
    (fun n : ℕ ↦ (#(Nat.Partition.distincts n) : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (π * √(n / 3)) / (4 * 3 ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  have hmajor : Tendsto (fun z ↦ partitionGenFun (cexp (-z)) / partitionGenFun (cexp (-z) ^ 2) /
      (((√2)⁻¹ : ℝ) * z ^ ((0 : ℝ) : ℂ) * cexp ((π ^ 2 / 12 : ℝ) / z)))
      (𝓝[saddleCone] 0) (𝓝 1) := by
    refine (tendsto_partitionGenFun_div_exp_neg_div tendsto_re_inv_saddleCone).congr fun z ↦ ?_
    rw [ofReal_zero, cpow_zero, mul_one,
      show ((π ^ 2 / 12 : ℝ) : ℂ) / z = π ^ 2 / (12 * z) by push_cast; ring]
  have h := isEquivalent_coeff_of_saddleCone (a := fun n ↦ (#(Nat.Partition.distincts n) : ℂ))
    (F := fun z ↦ partitionGenFun (cexp (-z)) / partitionGenFun (cexp (-z) ^ 2))
    (by positivity : (0 : ℝ) < π ^ 2 / 12)
    (fun z hz ↦ hasSum_card_distincts_mul_pow (by simpa [Complex.norm_exp] using hz)) hmajor
    ⟨1 / 22, by norm_num, eventually_norm_partitionGenFun_div_exp_neg_le⟩
  -- Both sides are real.
  simp_rw [← ofReal_mul, distincts_const] at h
  exact isEquivalent_ofReal.1 (h.congr_left (.of_forall fun n ↦ (ofReal_natCast _).symm))

end TauCeti
