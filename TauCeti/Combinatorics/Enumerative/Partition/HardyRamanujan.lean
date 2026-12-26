/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Asymptotics
import TauCeti.Analysis.Asymptotics.CircleMethod
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Combinatorics.Enumerative.Partition.MinorArc
import TauCeti.Combinatorics.Enumerative.Partition.ModularTransformation

/-!
# The Hardy–Ramanujan formula

The number `p(n)` of partitions of `n` satisfies `p(n) ∼ e^{π √(2n/3)} / (4√3 n)`.

By the modular transformation, `P(e^{-z}) = ∑ p(n) e^{-nz}` behaves like `√(z / 2π) e^{π² / (6z)}`
as `z → 0` in the cone `|Im z| ≤ Re z`, and at `z = t + iθ` with `t ≤ |θ| ≤ π` it is smaller than
`√(t / 2π) e^{π² / (6t)}` by the factor `e^{1 - 1/(11t)}`. The coefficient theorem
`TauCeti.isEquivalent_coeff_of_saddleCone` turns these two facts into the formula.

## Main results

* `TauCeti.isEquivalent_card_partition`: `p(n) ∼ e^{π √(2n/3)} / (4√3 n)`.
* `TauCeti.isEquivalent_log_card_partition`: `log p(n) ∼ π √(2n/3)`.
* `TauCeti.tendsto_card_partition_succ_div`: `p(n + 1) / p(n) → 1`.

## References

* G. H. Hardy and S. Ramanujan, *Asymptotic formulæ in combinatory analysis*, Proc. London Math.
  Soc. (2) 17 (1918), 75–115.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Proposition VIII.6, (72), p. 578.
* NIST Digital Library of Mathematical Functions, 27.14.8, <https://dlmf.nist.gov/27.14>.
-/

public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace TauCeti

/-- The behaviour of `P(e^{-z})` as `z → 0` in the saddle cone, with the prefactor `√(z / 2π)`
written as `(2π)^{-1/2} z^{1/2}`. -/
private theorem tendsto_partitionGenFun_exp_neg_div_saddleCone :
    Tendsto (fun z ↦ partitionGenFun (cexp (-z)) /
      ((√(2 * π)⁻¹ : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) * cexp ((π ^ 2 / 6 : ℝ) / z)))
      (𝓝[saddleCone] 0) (𝓝 1) := by
  refine (tendsto_partitionGenFun_exp_neg_div tendsto_re_inv_saddleCone).congr fun z ↦ ?_
  have h1 : Complex.sqrt (z / (2 * π)) = (√(2 * π)⁻¹ : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) := by
    have hz : z / (2 * π) = (((2 * π)⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
    rw [hz, sqrt_ofReal_mul (by positivity), sqrt_ofReal_of_nonneg (by positivity)]
    simp [Complex.sqrt]
  have h2 : (π : ℂ) ^ 2 / (6 * z) = ((π ^ 2 / 6 : ℝ) : ℂ) / z := by push_cast; ring
  rw [h1, h2]

/-- On the minor arcs `t ≤ |θ| ≤ π`, `P(e^{-(t + iθ)})` is smaller than `t^{1/2} e^{π² / (6t)}` by a
constant times the factor `e^{-1/(11t)}`. -/
private theorem norm_partitionGenFun_exp_neg_le_minorArc {t θ : ℝ} (ht : 0 < t) (hθ1 : t ≤ |θ|)
    (hθ2 : |θ| ≤ π) :
    ‖partitionGenFun (cexp (-(t + θ * I)))‖ ≤
      √(2 * π)⁻¹ * Real.exp 1 * t ^ (1 / 2 : ℝ) * Real.exp ((π ^ 2 / 6 - 1 / 11) / t) := by
  refine (norm_partitionGenFun_exp_neg_le_of_le_abs hθ1 hθ2).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_partitionGenFun_exp_neg_le_sqrt_mul_exp t)
    (Real.exp_nonneg _)).trans_eq ?_
  have h : Real.exp (π ^ 2 / (6 * t)) * Real.exp (1 - 1 / (11 * t)) =
      Real.exp 1 * Real.exp ((π ^ 2 / 6 - 1 / 11) / t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [div_eq_inv_mul, Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow, mul_assoc, h]
  ring

/-- The constants of the coefficient theorem for the partition numbers. -/
private theorem hardyRamanujan_const (n : ℕ) :
    √(2 * π)⁻¹ * ((π ^ 2 / 6) ^ ((1 / 2 : ℝ) / 2 + 1 / 4) * Real.exp (2 * √(π ^ 2 / 6 * n)) /
      (2 * √π * (n : ℝ) ^ ((1 / 2 : ℝ) / 2 + 3 / 4))) =
      Real.exp (π * √(2 * n / 3)) / (4 * n * √3) := by
  have hexp : 2 * √(π ^ 2 / 6 * n) = π * √(2 * n / 3) := by
    rw [show π ^ 2 / 6 * n = (π / 2) ^ 2 * (2 * n / 3) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  have hconst : √(2 * π)⁻¹ * √(π ^ 2 / 6) * (4 * √3) = 2 * √π := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  rw [hexp, show (1 / 2 : ℝ) / 2 + 1 / 4 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) / 2 + 3 / 4 = 1 by norm_num, ← Real.sqrt_eq_rpow, Real.rpow_one, ← hconst]
  have h2 : √(π ^ 2 / 6) ≠ 0 := by positivity
  field_simp

/-- **The Hardy–Ramanujan formula**: the number `p(n)` of partitions of `n` satisfies
`p(n) ∼ e^{π √(2n/3)} / (4√3 n)`. -/
theorem isEquivalent_card_partition :
    (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (π * √(2 * n / 3)) / (4 * n * √3) := by
  have h := isEquivalent_coeff_of_saddleCone (a := fun n ↦ (Fintype.card n.Partition : ℂ))
    (F := fun z ↦ partitionGenFun (cexp (-z))) (by positivity : (0 : ℝ) < π ^ 2 / 6)
    (fun z hz ↦ hasSum_partitionGenFun (by simpa [Complex.norm_exp] using hz))
    tendsto_partitionGenFun_exp_neg_div_saddleCone
    ⟨1 / 11, by norm_num, by
      filter_upwards [self_mem_nhdsWithin] with t ht θ
      exact norm_partitionGenFun_exp_neg_le_minorArc ht⟩
  -- Both sides are real.
  refine IsLittleO.isEquivalent (isLittleO_ofReal_left.1 (isLittleO_ofReal_right.1 ?_))
  refine h.isLittleO.congr (fun n ↦ ?_) fun n ↦ ?_
  · rw [Pi.sub_apply, Pi.sub_apply, ← ofReal_mul, hardyRamanujan_const, ofReal_sub, ofReal_natCast]
  · rw [← ofReal_mul, hardyRamanujan_const]

/-! ### Consequences -/

/-- The logarithm of the denominator `4√3 n` is negligible against the exponent `π √(2n/3)`. -/
private theorem isLittleO_log_four_mul_sqrt_three :
    (fun n : ℕ ↦ Real.log (4 * n * √3)) =o[atTop] fun n : ℕ ↦ π * √(2 * n / 3) := by
  have ht : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) * √3) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_mul_const (by positivity)
  refine ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto ht).trans_isBigO ?_
  refine ((isBigO_refl (fun n : ℕ ↦ π * √(2 * n / 3)) atTop).const_mul_left
    (√(6 * √3) / π)).congr_left fun n ↦ ?_
  rw [Function.comp_apply, ← Real.sqrt_eq_rpow, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- **The logarithm of the partition numbers**: `log p(n) ∼ π √(2n/3)`. -/
theorem isEquivalent_log_card_partition :
    (fun n : ℕ ↦ Real.log (Fintype.card (Nat.Partition n))) ~[atTop]
      fun n : ℕ ↦ π * √(2 * n / 3) := by
  have hx : Tendsto (fun n : ℕ ↦ π * √(2 * n / 3)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
      two_pos).atTop_div_const three_pos)).const_mul_atTop Real.pi_pos
  have hsub := (IsEquivalent.refl (u := fun n : ℕ ↦ π * √(2 * n / 3))).sub_isLittleO
    isLittleO_log_four_mul_sqrt_three
  have hlog : (fun n : ℕ ↦ π * √(2 * n / 3)) - (fun n : ℕ ↦ Real.log (4 * n * √3)) =ᶠ[atTop]
      fun n : ℕ ↦ Real.log (Real.exp (π * √(2 * n / 3)) / (4 * n * √3)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.sub_apply, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  -- The logarithm of the right-hand side of the formula tends to `∞`, hence so does that side.
  refine (isEquivalent_card_partition.log ?_).trans (hsub.congr_left hlog)
  refine (Real.tendsto_exp_atTop.comp ((hsub.congr_left hlog).symm.tendsto_atTop hx)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.exp_log (by positivity)

/-- **Consecutive partition numbers have ratio tending to one**: `p(n + 1) / p(n) → 1`. -/
theorem tendsto_card_partition_succ_div :
    Tendsto (fun n : ℕ ↦
      (Fintype.card (Nat.Partition (n + 1)) : ℝ) / Fintype.card (Nat.Partition n)) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun x : ℝ ↦ √(x + 1) - √x) atTop (𝓝 0) := by
    have h := Real.tendsto_sqrt_mul_sqrt_add_one_sub_sqrt.mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := (Real.sqrt_pos.2 hx).ne'
    rw [Function.comp_apply]
    field_simp
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (π * √(2 / 3) * (√((n : ℝ) + 1) - √n)) *
      (n / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto _ |>.comp
      ((hsqrt.comp tendsto_natCast_atTop_atTop).const_mul (π * √(2 / 3)))).mul
        (tendsto_natCast_div_add_atTop (1 : ℝ))
  refine ((isEquivalent_card_partition.comp_tendsto (tendsto_add_atTop_nat 1)).div
    isEquivalent_card_partition).symm.tendsto_nhds (hexp.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h (x : ℝ) : √(2 * x / 3) = √(2 / 3) * √x := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  simp only [Pi.div_apply, Function.comp_apply, h, Nat.cast_add, Nat.cast_one]
  rw [mul_sub, Real.exp_sub, ← mul_assoc, ← mul_assoc]
  field_simp

end TauCeti
