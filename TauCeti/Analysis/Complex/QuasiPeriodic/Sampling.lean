/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ZMod

/-!
# Sampling shifted exponential series at the centered nodes of a period

For a real shift `r`, the shifted exponential modes `x ↦ exp(2πi(m + r)x)`, `m ∈ ℤ`, are the
building blocks of functions on a horizontal line that pick up the factor `exp(2πir)` under
`x ↦ x + 1`. This file samples them at the `J` equispaced nodes `xⱼ = -1/2 + j/J`, `0 ≤ j < J`,
of the period `[-1/2, 1/2)` centered at the origin (`ZMod.centeredNode`), and extracts
coefficients from the samples by the finite average
`g ↦ J⁻¹ ∑ⱼ exp(-2πi(n + r)xⱼ) g(xⱼ)`.

The nodes start at `-1/2` rather than at `0`, so this average of the mode of index `m` is not the
indicator of `J ∣ m - n` but that indicator times the sign `(-1)^(m - n)`. The shift `r` cancels.
As long as the indices `m` of a finite sum of modes are pairwise incongruent modulo `J`, for
instance when they lie in a half-open interval of length at most `J`, the average for an index `n`
of the sum recovers the coefficient of its mode exactly.

The discrete Fourier value `TauCeti.sampleDFT` is the analogous average over the nodes `2πj/J` of
`[0, 2π)`, without a shift.

## Main definitions

* `TauCeti.shiftedSampleCoeff J r n`: the average above, as a linear functional of `g`.

## Main results

* `TauCeti.shiftedSampleCoeff_cexp`: the sampled coefficient of index `n` of the mode of index `m`
  is `(-1)^(m - n)` if `J ∣ m - n`, and `0` otherwise.
* `TauCeti.shiftedSampleCoeff_sum_mul_cexp`: on the horizontal line of height `y`, the sampled
  coefficient of index `n` of a finite sum `∑ₘ aₘ exp(2πi(m + r)(x + iy))` is
  `aₙ exp(-2π(n + r)y)`, if `n` is an index of the sum and no other index is congruent to it
  modulo `J`.
* `TauCeti.norm_shiftedSampleCoeff_le`: a bound for the samples bounds the average.
-/

public section

open Complex Finset
open scoped Real

variable {J : ℕ} [NeZero J]

namespace TauCeti

/-- The **sampled coefficient** of index `n` for the shift `r`: the linear functional
`g ↦ J⁻¹ ∑ⱼ exp(-2πi(n + r)xⱼ) g(xⱼ)` over the centered nodes `xⱼ = -1/2 + j/J`, `0 ≤ j < J`. -/
noncomputable def shiftedSampleCoeff (J : ℕ) [NeZero J] (r : ℝ) (n : ℤ) : (ℝ → ℂ) →ₗ[ℂ] ℂ :=
  (J : ℂ)⁻¹ • ∑ j : ZMod J,
    cexp (-(2 * π * I * (n + r) * j.centeredNode)) • LinearMap.proj j.centeredNode

/-- The defining formula of `TauCeti.shiftedSampleCoeff`. -/
theorem shiftedSampleCoeff_apply (r : ℝ) (n : ℤ) (g : ℝ → ℂ) :
    shiftedSampleCoeff J r n g = (J : ℂ)⁻¹ * ∑ j : ZMod J,
      cexp (-(2 * π * I * (n + r) * j.centeredNode)) * g j.centeredNode := by
  simp [shiftedSampleCoeff]

/-- The sampled coefficient depends only on the values at the centered nodes. -/
theorem shiftedSampleCoeff_congr {r : ℝ} {n : ℤ} {f g : ℝ → ℂ}
    (h : ∀ j : ZMod J, f j.centeredNode = g j.centeredNode) :
    shiftedSampleCoeff J r n f = shiftedSampleCoeff J r n g := by
  simp only [shiftedSampleCoeff_apply, h]

/-- The sampled coefficient is bounded by any bound for the samples. -/
theorem norm_shiftedSampleCoeff_le {r : ℝ} {n : ℤ} {g : ℝ → ℂ} {C : ℝ}
    (hg : ∀ j : ZMod J, ‖g j.centeredNode‖ ≤ C) : ‖shiftedSampleCoeff J r n g‖ ≤ C := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  have hsum : ‖∑ j : ZMod J, cexp (-(2 * π * I * (n + r) * j.centeredNode)) *
      g j.centeredNode‖ ≤ J * C := by
    refine (norm_sum_le_of_le _ fun j _ ↦ ?_).trans_eq (b := ∑ _j : ZMod J, C) (by simp)
    have hre : (-(2 * π * I * (n + r) * j.centeredNode)).re = 0 := by simp
    rw [norm_mul, norm_exp, hre, Real.exp_zero, one_mul]
    exact hg j
  rw [shiftedSampleCoeff_apply, norm_mul, norm_inv, norm_natCast]
  exact (inv_mul_le_iff₀ hJ).2 hsum

/-- **Sampled coefficients of a shifted mode.** The sampled coefficient of index `n` of
`x ↦ exp(2πi(m + r)x)` is `(-1)^(m - n)` if `J` divides `m - n`, and `0` otherwise: the shift
cancels, and the sign comes from the origin `-1/2` of the nodes. -/
theorem shiftedSampleCoeff_cexp (r : ℝ) (n m : ℤ) :
    shiftedSampleCoeff J r n (fun x ↦ cexp (2 * π * I * (m + r) * x)) =
      if (J : ℤ) ∣ m - n then (-1) ^ (m - n) else 0 := by
  rw [shiftedSampleCoeff_apply, ← ZMod.inv_mul_sum_cexp_centeredNode]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← exp_add]
  congr 1
  push_cast
  ring

/-- **Exact coefficient recovery.** Let `n` be an element of the finite set `s` of indices, and the
only one congruent to `n` modulo `J`. Then the sampled coefficient of index `n` of the finite
shifted exponential sum `∑ₘ aₘ exp(2πi(m + r)(x + iy))` is `aₙ exp(-2π(n + r)y)`. -/
theorem shiftedSampleCoeff_sum_mul_cexp {s : Finset ℤ} {n : ℤ} (hn : n ∈ s)
    (hs : ∀ m ∈ s, (J : ℤ) ∣ m - n → m = n) (a : ℤ → ℂ) (r y : ℝ) :
    shiftedSampleCoeff J r n
        (fun x ↦ ∑ m ∈ s, a m * cexp (2 * π * I * (m + r) * (x + y * I))) =
      a n * Real.exp (-(2 * π * (n + r) * y)) := by
  have hfun : (fun x : ℝ ↦ ∑ m ∈ s, a m * cexp (2 * π * I * (m + r) * (x + y * I))) =
      ∑ m ∈ s, (a m * Real.exp (-(2 * π * (m + r) * y))) •
        fun x : ℝ ↦ cexp (2 * π * I * (m + r) * x) := by
    funext x
    rw [Finset.sum_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc (a m), ofReal_exp, ← exp_add]
    congr 2
    push_cast
    linear_combination (2 * π * (m + r) * y) * I_sq
  rw [hfun, map_sum, sum_eq_single_of_mem n hn fun m hm hmn ↦ ?_]
  · simp [shiftedSampleCoeff_cexp]
  · rw [map_smul, shiftedSampleCoeff_cexp, ite_eq_right fun h ↦ hmn (hs m hm h), smul_zero]

end TauCeti
