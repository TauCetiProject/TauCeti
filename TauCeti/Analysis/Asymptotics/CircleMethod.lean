/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.GaussianMajorArc
import TauCeti.Analysis.Asymptotics.CoefficientIntegral
import TauCeti.Analysis.Complex.DualExpSeries

/-!
# The circle method for generating functions of modular type

Let `F(z) = ∑ aₙ e^{-nz}` converge for `Re z > 0`. Suppose that `F(z) ∼ C z^β e^{A/z}` as `z → 0` in
the saddle cone `|Im z| ≤ Re z`, with `A > 0`, and that `F` is smaller by a factor `e^{-c/t}` on the
minor arcs `z = t + iθ`, `t ≤ |θ| ≤ π`. Then

`aₙ ∼ C A^{β/2+1/4} e^{2√(An)} / (2√π n^{β/2+3/4})`.

Generating functions with a modular transformation law have this behaviour at `z = 0`; for the
partition numbers `F(z) = ∏ (1 - e^{-kz})⁻¹`, and the theorem gives the Hardy–Ramanujan formula.

The coefficient `aₙ` is an integral of `F(z) e^{nz}` over the segment `Re z = t`, `|Im z| ≤ π`. At
the saddle-point radius `t = √(A/n)` the part `|Im z| ≤ t` lies in the cone and has a Gaussian
approximation (`TauCeti.isEquivalent_integral_majorArc`), and the rest is negligible
(`TauCeti.isLittleO_sub_inv_two_pi_mul_integral`).

## Main results

* `TauCeti.isEquivalent_coeff_of_saddleCone`: the asymptotic formula for `aₙ`.

The argument generalizes the final step for the partition function in B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), files `COMB/Asymptotics/HardyRamanujan/Split.lean` and
`COMB/Asymptotics/HardyRamanujan.lean`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example VIII.8, pp. 574–578, where the method is carried out for the partition numbers.
-/

public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace TauCeti

/-- For `C ≠ 0` the model `C z^β e^{A/z}` has no zero on the half-plane `Re z > 0`. -/
private theorem mul_cpow_mul_cexp_ne_zero {A β : ℝ} {C z : ℂ} (hC : C ≠ 0) (hz : 0 < z.re) :
    C * z ^ (β : ℂ) * cexp (A / z) ≠ 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  exact mul_ne_zero (mul_ne_zero hC (by simp [cpow_eq_zero_iff, hz0])) (Complex.exp_ne_zero _)

/-- If `F(z) = ∑ aₙ e^{-nz}` for `Re z > 0` and `C ≠ 0`, then `F(z) / (C z^β e^{A/z})` is continuous
on the saddle cone. -/
private theorem continuousOn_div_mul_cpow_mul_cexp {a : ℕ → ℂ} {F : ℂ → ℂ} {A β : ℝ} {C : ℂ}
    (hC : C ≠ 0) (hF : ∀ z : ℂ, 0 < z.re → HasSum (fun n ↦ a n * cexp (-z) ^ n) (F z)) :
    ContinuousOn (fun z ↦ F z / (C * z ^ (β : ℂ) * cexp (A / z))) saddleCone := by
  refine ContinuousOn.mono (s := {z | 0 < z.re}) ?_ fun z hz ↦ (mem_saddleCone.1 hz).1
  have hFd : DifferentiableOn ℂ F {z | 0 < z.re} :=
    differentiableOn_of_hasSum_mul_cexp (a := a) (l := fun n : ℕ ↦ -(n : ℂ))
      (isOpen_lt continuous_const continuous_re) fun z hz ↦ by
        simpa only [← Complex.exp_natCast_mul, mul_neg, neg_mul] using hF z hz
  refine hFd.continuousOn.div ?_ fun z hz ↦ mul_cpow_mul_cexp_ne_zero hC hz
  refine (continuousOn_const.mul fun z hz ↦ ?_).mul
    (continuousOn_const.div continuousOn_id fun z hz h ↦ ?_).cexp
  · exact (continuousAt_cpow_const (Or.inl hz)).continuousWithinAt
  · simp only [id] at h
    simp [h] at hz

/-- **Coefficients of generating functions of modular type.** Let `F(z) = ∑ aₙ e^{-nz}` for
`Re z > 0` and `A > 0`. Suppose that `F(z) / (C z^β e^{A/z}) → 1` as `z → 0` in the saddle cone, and
that for some `c > 0` and all small `t > 0`, `‖F(t + iθ)‖ ≤ M t^β e^{(A - c)/t}` on the minor arcs
`t ≤ |θ| ≤ π`. Then `aₙ ∼ C A^{β/2+1/4} e^{2√(An)} / (2√π n^{β/2+3/4})`. The first condition forces
`C ≠ 0`. -/
theorem isEquivalent_coeff_of_saddleCone {a : ℕ → ℂ} {F : ℂ → ℂ} {A β M : ℝ} {C : ℂ} (hA : 0 < A)
    (hF : ∀ z : ℂ, 0 < z.re → HasSum (fun n ↦ a n * cexp (-z) ^ n) (F z))
    (hmajor : Tendsto (fun z ↦ F z / (C * z ^ (β : ℂ) * cexp (A / z))) (𝓝[saddleCone] 0) (𝓝 1))
    (hminor : ∃ c > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π →
      ‖F (t + θ * I)‖ ≤ M * t ^ β * Real.exp ((A - c) / t)) :
    a ~[atTop] fun n : ℕ ↦ C * ((A ^ (β / 2 + 1 / 4) * Real.exp (2 * √(A * n)) /
      (2 * √π * (n : ℝ) ^ (β / 2 + 3 / 4)) : ℝ) : ℂ) := by
  have hC : C ≠ 0 := by
    rintro rfl
    simp at hmajor
  -- The right-hand side is a nonzero constant times `G n = e^{2√(An)} / n^{β/2+3/4}`.
  set G : ℕ → ℝ := fun n ↦ Real.exp (2 * √(A * n)) / (n : ℝ) ^ (β / 2 + 3 / 4) with hG
  set K : ℂ := C * ((A ^ (β / 2 + 1 / 4) / (2 * √π) : ℝ) : ℂ) with hKdef
  have hK : K ≠ 0 := mul_ne_zero hC (ofReal_ne_zero.2 (by positivity))
  have hrhs : (fun n : ℕ ↦ C * ((A ^ (β / 2 + 1 / 4) * Real.exp (2 * √(A * n)) /
      (2 * √π * (n : ℝ) ^ (β / 2 + 3 / 4)) : ℝ) : ℂ)) = fun n ↦ K * (G n : ℂ) := by
    funext n
    rw [hKdef, mul_assoc C, ← ofReal_mul, hG, div_mul_div_comm]
  rw [hrhs]
  -- The minor arcs are negligible, and on the major arc the integrand is `C` times a Gaussian one.
  have hmin := (isLittleO_sub_inv_two_pi_mul_integral hA hF hminor).trans_isBigO
    ((isBigO_ofReal_right.2 (isBigO_refl G atTop)).const_mul_right hK)
  have hmaj := (IsEquivalent.refl (u := fun _ : ℕ ↦ (((2 * π)⁻¹ : ℝ) : ℂ) * C) (l := atTop)).mul
    (isEquivalent_integral_majorArc (β := β) hA
      (continuousOn_div_mul_cpow_mul_cexp hC hF) hmajor)
  refine (hmaj.congr_right (.of_forall fun n ↦ ?_)).add_isLittleO hmin |>.congr_left ?_
  · have h2 : (√π : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have h3 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    simp only [Pi.mul_apply, hKdef, hG]
    push_cast
    rw [← h2]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ht : 0 < √(A / n) := Real.sqrt_pos.2 (div_pos hA (by exact_mod_cast hn))
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [mul_assoc, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr
      (g := fun θ : ℝ ↦ F ((√(A / n) : ℂ) + θ * I) * cexp (n * ((√(A / n) : ℂ) + θ * I)))
      fun θ _ ↦ ?_, add_sub_cancel]
    have hz : 0 < ((√(A / n) : ℂ) + θ * I).re := by simpa using ht
    have hne := mul_cpow_mul_cexp_ne_zero (A := A) (β := β) hC hz
    have hpow := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    rw [Complex.exp_add]
    field_simp

end TauCeti
