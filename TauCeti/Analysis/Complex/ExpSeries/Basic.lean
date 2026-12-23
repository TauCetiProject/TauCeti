/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential series

If a series `∑ i, e^{a_i z} c_i`, with an arbitrary index type and coefficients in a complex Banach
space, converges absolutely at two real points and the imaginary parts of the `a_i` are bounded,
then its sum is holomorphic on the vertical strip between the two points.

A sequence `c : ℤ → ℂ` decays super-geometrically (`TauCeti.SuperGeometricDecay`) if for every
`r > 0` there is `C` with `‖c n‖ ≤ C r^{|n|}` for all `n`. For such `c` and `α β : ℂ`, the
exponential series `∑_{n ∈ ℤ} c_n e^{(α + nβ)z}` converges absolutely and locally uniformly on `ℂ`,
its sum is entire, and it can be differentiated termwise. The Fourier series of quasi-periodic
entire functions are series of this kind (with `β = 2πi/T` for the period `T`).

## Main definitions

* `TauCeti.SuperGeometricDecay c`: `c : ℤ → ℂ` decays faster than every geometric sequence.

## Main results

* `TauCeti.differentiableOn_tsum_cexp_smul`: the sum of an exponential series is holomorphic on a
  vertical strip if the series converges absolutely at the two real edge points and its exponents
  have bounded imaginary parts.
* `TauCeti.SuperGeometricDecay.of_summable_norm_mul_zpow`: `c` decays super-geometrically if
  `∑ ‖c_n‖ ρ^n` converges for every `ρ > 0`.
* `TauCeti.SuperGeometricDecay.mul_add_mul`, `TauCeti.SuperGeometricDecay.mul_add_mul_pow`:
  multiplying `c_n` by `α + nβ`, or by `(α + nβ)^k`, as termwise differentiation does, preserves
  super-geometric decay.
* `TauCeti.SuperGeometricDecay.summable_norm`: `c` is absolutely summable.
* `TauCeti.SuperGeometricDecay.summable_norm_mul_cexp`,
  `TauCeti.SuperGeometricDecay.tendstoLocallyUniformly_sum_mul_cexp`: the series converges
  absolutely, and locally uniformly on `ℂ`.
* `TauCeti.SuperGeometricDecay.differentiable_tsum_mul_cexp`,
  `TauCeti.SuperGeometricDecay.deriv_tsum_mul_cexp`: its sum is entire, with the termwise
  derivative.
* `TauCeti.SuperGeometricDecay.iteratedDeriv_tsum_mul_cexp`,
  `TauCeti.SuperGeometricDecay.hasSum_iteratedDeriv`: every iterated derivative of the sum is the
  sum of the termwise iterated derivatives.
-/

public section

open Complex Filter Set

namespace TauCeti

/-- If `∑ i, exp (a i * z) • c i` converges absolutely at the real points `r` and `s`, and the
exponents that occur have bounded imaginary parts, then its sum is holomorphic on the strip
`r < re z < s`. -/
theorem differentiableOn_tsum_cexp_smul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : ι → ℂ} {c : ι → E} {r s M : ℝ}
    (hM : ∀ i ∈ Function.support c, |(a i).im| ≤ M)
    (hr : Summable fun i ↦ ‖cexp (a i * r) • c i‖) (hs : Summable fun i ↦ ‖cexp (a i * s) • c i‖) :
    DifferentiableOn ℂ (fun z ↦ ∑' i, cexp (a i * z) • c i) (re ⁻¹' Ioo r s) := by
  intro z hz
  -- near `z` the terms are dominated by their values at `r` and `s`
  let U : Set ℂ := re ⁻¹' Ioo r s ∩ {w | |w.im| < |z.im| + 1}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_lt continuous_im.abs continuous_const)
  suffices DifferentiableOn ℂ (fun z ↦ ∑' i, cexp (a i * z) • c i) U from
    (this.differentiableAt (hU.mem_nhds ⟨hz, lt_add_one |z.im|⟩)).differentiableWithinAt
  refine differentiableOn_tsum_of_summable_norm
    ((hr.add hs).mul_left (Real.exp (M * (|z.im| + 1)))) (fun i ↦ by fun_prop) hU
    fun i w ⟨⟨hrw, hws⟩, hw⟩ ↦ ?_
  by_cases hi : c i = 0
  · simp [hi]
  have him : -((a i).im * w.im) ≤ M * (|z.im| + 1) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hM i hi) hw.le (abs_nonneg _) ((abs_nonneg _).trans (hM i hi))
  have hre : Real.exp ((a i).re * w.re) ≤ Real.exp ((a i).re * r) + Real.exp ((a i).re * s) := by
    rcases le_total 0 (a i).re with h0 | h0
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hws.le h0)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hrw.le h0)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  simp only [norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [← add_mul, ← mul_assoc, sub_eq_neg_add, Real.exp_add]
  gcongr

variable {c : ℤ → ℂ}

/-- `c : ℤ → ℂ` decays faster than every geometric sequence: for every `r > 0` there is `C` with
`‖c n‖ ≤ C r^{|n|}` for all `n : ℤ`. -/
def SuperGeometricDecay (c : ℤ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs

/-- Unfolding `SuperGeometricDecay`. -/
theorem superGeometricDecay_def : SuperGeometricDecay c ↔
    ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs :=
  Iff.rfl

/-- A sequence `c` decays super-geometrically if `∑ ‖c_n‖ ρ^n` converges for every `ρ > 0`, as the
coefficients of a Laurent series converging on `ℂ \ {0}` do. -/
theorem SuperGeometricDecay.of_summable_norm_mul_zpow
    (h : ∀ ρ : ℝ, 0 < ρ → Summable fun n : ℤ ↦ ‖c n‖ * ρ ^ n) : SuperGeometricDecay c := by
  intro r hr
  set S₁ := ∑' n, ‖c n‖ * r⁻¹ ^ n
  set S₂ := ∑' n, ‖c n‖ * r ^ n
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun _ ↦ by positivity
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨S₁ + S₂, fun n ↦ ?_⟩
  have h₁ : ‖c n‖ * r⁻¹ ^ n ≤ S₁ := (h r⁻¹ (inv_pos.2 hr)).le_tsum n fun _ _ ↦ by positivity
  have h₂ : ‖c n‖ * r ^ n ≤ S₂ := (h r hr).le_tsum n fun _ _ ↦ by positivity
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h₁
    rw [Int.natAbs_natCast]
    nlinarith [mul_nonneg hS₂ (pow_pos hr k).le]
  · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h₂
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    nlinarith [mul_nonneg hS₁ (pow_pos hr k).le]

private lemma norm_add_intCast_mul_le (α β : ℂ) (n : ℤ) :
    ‖α + n * β‖ ≤ ‖α‖ + n.natAbs * ‖β‖ :=
  (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_intCast, Nat.cast_natAbs, Int.cast_abs])

/-- Multiplying the coefficients by `α + nβ`, as termwise differentiation of
`∑ c_n e^{(α + nβ)z}` does, preserves super-geometric decay. -/
theorem SuperGeometricDecay.mul_add_mul (hc : SuperGeometricDecay c) (α β : ℂ) :
    SuperGeometricDecay fun n ↦ c n * (α + n * β) := by
  intro r hr
  obtain ⟨C, hC⟩ := hc (r / 2) (by positivity)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C * (‖α‖ + ‖β‖), fun n ↦ ?_⟩
  have h1 : (n.natAbs : ℝ) ≤ 2 ^ n.natAbs := by exact_mod_cast Nat.lt_two_pow_self.le
  have h1' : (1 : ℝ) ≤ 2 ^ n.natAbs := one_le_pow₀ one_le_two
  have h2 : ‖α‖ + n.natAbs * ‖β‖ ≤ (‖α‖ + ‖β‖) * 2 ^ n.natAbs := by
    nlinarith [norm_nonneg α, norm_nonneg β]
  rw [norm_mul]
  calc ‖c n‖ * ‖α + n * β‖ ≤ C * (r / 2) ^ n.natAbs * ((‖α‖ + ‖β‖) * 2 ^ n.natAbs) :=
        mul_le_mul (hC n) ((norm_add_intCast_mul_le α β n).trans h2) (norm_nonneg _)
          (by positivity)
    _ = C * (‖α‖ + ‖β‖) * r ^ n.natAbs := by rw [div_pow]; field_simp

/-- Multiplying a super-geometrically decaying sequence by a constant preserves the decay. -/
theorem SuperGeometricDecay.const_mul (hc : SuperGeometricDecay c) (a : ℂ) :
    SuperGeometricDecay fun n ↦ a * c n := by
  intro r hr
  obtain ⟨C, hC⟩ := hc r hr
  refine ⟨‖a‖ * C, fun n ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg a)

/-- Multiplying the coefficients by `(α + nβ)^k`, as `k`-fold termwise differentiation of
`∑ c_n e^{(α + nβ)z}` does, preserves super-geometric decay. -/
theorem SuperGeometricDecay.mul_add_mul_pow (hc : SuperGeometricDecay c) (α β : ℂ) (k : ℕ) :
    SuperGeometricDecay fun n ↦ c n * (α + n * β) ^ k := by
  induction k with
  | zero => simpa using hc
  | succ k ih => simpa only [pow_succ, mul_assoc] using ih.mul_add_mul α β

/-- On the closed ball of radius `R`, the terms of `∑ c_n e^{(α + nβ)z}` are bounded by a summable
sequence when `c` decays super-geometrically. -/
theorem SuperGeometricDecay.exists_summable_bound (hc : SuperGeometricDecay c) (α β : ℂ) (R : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ n z, ‖z‖ ≤ R → ‖c n * cexp ((α + n * β) * z)‖ ≤ u n := by
  obtain ⟨C, hC⟩ := hc (Real.exp (-(‖β‖ * R)) * 2⁻¹) (by positivity)
  refine ⟨fun n ↦ C * Real.exp (‖α‖ * R) * 2⁻¹ ^ n.natAbs,
    (summable_pow_natAbs (by norm_num) (by norm_num)).mul_left _, fun n z hz ↦ ?_⟩
  have hexp : ‖cexp ((α + n * β) * z)‖ ≤ Real.exp ((‖α‖ + n.natAbs * ‖β‖) * R) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_add_intCast_mul_le α β n) hz (norm_nonneg _) (by positivity)
  have hcancel : Real.exp (-(‖β‖ * R)) ^ n.natAbs * Real.exp (n.natAbs * ‖β‖ * R) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    ring_nf
  rw [norm_mul]
  calc ‖c n‖ * ‖cexp ((α + n * β) * z)‖
      ≤ C * (Real.exp (-(‖β‖ * R)) * 2⁻¹) ^ n.natAbs *
          Real.exp ((‖α‖ + n.natAbs * ‖β‖) * R) :=
        mul_le_mul (hC n) hexp (norm_nonneg _) ((norm_nonneg _).trans (hC n))
    _ = C * Real.exp (‖α‖ * R) * 2⁻¹ ^ n.natAbs *
        (Real.exp (-(‖β‖ * R)) ^ n.natAbs * Real.exp (n.natAbs * ‖β‖ * R)) := by
      rw [mul_pow, add_mul, Real.exp_add]
      ring
    _ = C * Real.exp (‖α‖ * R) * 2⁻¹ ^ n.natAbs := by rw [hcancel, mul_one]

/-- The series `∑ c_n e^{(α + nβ)z}` converges absolutely at every `z ∈ ℂ` when `c` decays
super-geometrically. -/
theorem SuperGeometricDecay.summable_norm_mul_cexp (hc : SuperGeometricDecay c) (α β z : ℂ) :
    Summable fun n ↦ ‖c n * cexp ((α + n * β) * z)‖ := by
  obtain ⟨u, hu, hb⟩ := hc.exists_summable_bound α β ‖z‖
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hb n z le_rfl

/-- A super-geometrically decaying sequence is absolutely summable. -/
theorem SuperGeometricDecay.summable_norm (hc : SuperGeometricDecay c) :
    Summable fun n ↦ ‖c n‖ := by
  simpa using hc.summable_norm_mul_cexp 0 0 0

/-- The series `∑ c_n e^{(α + nβ)z}` converges locally uniformly on `ℂ` when `c` decays
super-geometrically. -/
theorem SuperGeometricDecay.tendstoLocallyUniformly_sum_mul_cexp (hc : SuperGeometricDecay c)
    (α β : ℂ) :
    TendstoLocallyUniformly (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ n ∈ s, c n * cexp ((α + n * β) * z))
      (fun z ↦ ∑' n, c n * cexp ((α + n * β) * z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨u, hu, hb⟩ := hc.exists_summable_bound α β R
  exact tendstoUniformlyOn_tsum hu fun n z hz ↦ hb n z (mem_closedBall_zero_iff.1 (hR hz))

private lemma hasDerivAt_mul_cexp (b k z : ℂ) :
    HasDerivAt (fun z ↦ b * cexp (k * z)) (b * k * cexp (k * z)) z := by
  convert ((hasDerivAt_id' z).const_mul k).cexp.const_mul b using 1
  ring

/-- The sum of `∑ c_n e^{(α + nβ)z}` is entire when `c` decays super-geometrically. -/
theorem SuperGeometricDecay.differentiable_tsum_mul_cexp (hc : SuperGeometricDecay c)
    (α β : ℂ) : Differentiable ℂ fun z ↦ ∑' n, c n * cexp ((α + n * β) * z) := by
  intro z
  obtain ⟨u, hu, hb⟩ := hc.exists_summable_bound α β (‖z‖ + 1)
  refine (differentiableOn_tsum_of_summable_norm hu
    (fun n y _ ↦ (hasDerivAt_mul_cexp _ _ y).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball fun n y hy ↦ hb n y (mem_ball_zero_iff.1 hy).le).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp))

/-- The series `∑ c_n e^{(α + nβ)z}` can be differentiated termwise when `c` decays
super-geometrically. -/
theorem SuperGeometricDecay.deriv_tsum_mul_cexp (hc : SuperGeometricDecay c) (α β : ℂ) :
    deriv (fun z ↦ ∑' n, c n * cexp ((α + n * β) * z)) =
      fun z ↦ ∑' n, c n * (α + n * β) * cexp ((α + n * β) * z) := by
  funext z
  obtain ⟨u, hu, hb⟩ := hc.exists_summable_bound α β (‖z‖ + 1)
  refine ((hasSum_deriv_of_summable_norm hu
    (fun n y _ ↦ (hasDerivAt_mul_cexp _ _ y).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (fun n y hy ↦ hb n y (mem_ball_zero_iff.1 hy).le)
    (by simp : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1))).tsum_eq.symm.trans ?_)
  exact tsum_congr fun n ↦ (hasDerivAt_mul_cexp _ _ z).deriv

/-- The series `∑ c_n e^{(α + nβ)z}` can be differentiated termwise any number of times when `c`
decays super-geometrically: its `k`-th derivative is `∑ c_n (α + nβ)^k e^{(α + nβ)z}`. -/
theorem SuperGeometricDecay.iteratedDeriv_tsum_mul_cexp (hc : SuperGeometricDecay c) (α β : ℂ)
    (k : ℕ) :
    iteratedDeriv k (fun z ↦ ∑' n, c n * cexp ((α + n * β) * z)) =
      fun z ↦ ∑' n, c n * (α + n * β) ^ k * cexp ((α + n * β) * z) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', hc.deriv_tsum_mul_cexp, ih (hc.mul_add_mul α β)]
    funext z
    exact tsum_congr fun n ↦ by ring

/-- If `f z = ∑ c_n e^{(α + nβ)z}` for every `z`, with `c` decaying super-geometrically, then the
`k`-th derivative of `f` is the sum of the termwise `k`-th derivatives
`c_n (α + nβ)^k e^{(α + nβ)z}`. -/
theorem SuperGeometricDecay.hasSum_iteratedDeriv (hc : SuperGeometricDecay c) {α β : ℂ}
    {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun n ↦ c n * cexp ((α + n * β) * z)) (f z)) (k : ℕ) (z : ℂ) :
    HasSum (fun n ↦ c n * (α + n * β) ^ k * cexp ((α + n * β) * z)) (iteratedDeriv k f z) := by
  have hf' : f = fun z ↦ ∑' n, c n * cexp ((α + n * β) * z) := funext fun z ↦ (hf z).tsum_eq.symm
  rw [hf', hc.iteratedDeriv_tsum_mul_cexp]
  exact (((hc.mul_add_mul_pow α β k).summable_norm_mul_cexp α β z).of_norm).hasSum

end TauCeti
