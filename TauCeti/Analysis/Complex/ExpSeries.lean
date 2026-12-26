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
# Exponential series with super-geometrically decaying coefficients

A sequence `c : ℤ → ℂ` decays super-geometrically (`TauCeti.SuperGeometricDecay`) if for every
`r > 0` there is `C` with `‖c n‖ ≤ C r^{|n|}` for all `n`. For such `c` and `α β : ℂ`, the
exponential series `∑_{n ∈ ℤ} c_n e^{(α + nβ)z}` converges absolutely and locally uniformly on `ℂ`,
its sum is entire, and it can be differentiated termwise. The Fourier series of quasi-periodic
entire functions are series of this kind (with `β = 2πi/T` for the period `T`).

## Main definitions

* `TauCeti.SuperGeometricDecay c`: `c : ℤ → ℂ` decays faster than every geometric sequence.

## Main results

* `TauCeti.SuperGeometricDecay.of_summable_norm_mul_zpow`: `c` decays super-geometrically if
  `∑ ‖c_n‖ ρ^n` converges for every `ρ > 0`.
* `TauCeti.SuperGeometricDecay.of_norm_le_mul_norm_add_norm`: a bounded `c` decays
  super-geometrically if `‖c_n‖ ≤ r (‖c_{n-1}‖ + ‖c_{n+1}‖)` for `|n|` large, for every `r > 0`.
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
* `TauCeti.hasSum_sub_mul_cexp`: shifting the coefficients of an exponential series by `k`
  multiplies the sum by `e^{kβz}`, with the cases `k = 1` and `k = -1` in
  `TauCeti.hasSum_sub_one_mul_cexp` and `TauCeti.hasSum_add_one_mul_cexp`.
* `TauCeti.SuperGeometricDecay.summable_norm_mul_cos`,
  `TauCeti.SuperGeometricDecay.tendstoLocallyUniformly_sum_mul_cos`, and the same for `sin`: for
  `a : ℕ → ℂ` with super-geometric decay, the series `∑ a_ℓ cos((α + ℓβ)z)` converges absolutely,
  and locally uniformly on `ℂ`.
-/

public section

open Complex Filter Set

namespace TauCeti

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

/-- A bounded sequence `c` decays super-geometrically if, for every `r > 0`, the bound
`‖c_n‖ ≤ r (‖c_{n-1}‖ + ‖c_{n+1}‖)` holds for all but finitely many `n`. This applies to the bounded
solutions of three-term recurrences whose middle coefficient dominates. -/
theorem SuperGeometricDecay.of_norm_le_mul_norm_add_norm {M : ℝ} (hM : ∀ n, ‖c n‖ ≤ M)
    (h : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs →
      ‖c n‖ ≤ r * (‖c (n - 1)‖ + ‖c (n + 1)‖)) : SuperGeometricDecay c := by
  refine superGeometricDecay_def.2 fun r hr ↦ ?_
  wlog hr1 : r ≤ 1 generalizing r
  · obtain ⟨C, hC⟩ := this 1 one_pos le_rfl
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    refine ⟨C, fun n ↦ (hC n).trans ?_⟩
    rw [one_pow, mul_one]
    exact le_mul_of_one_le_right hC0 (one_le_pow₀ (by linarith))
  obtain ⟨N₀, hN₀⟩ := h (r / 2) (by positivity)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- If `|n| ≥ N₀ + k`, then `‖c n‖ ≤ M r^k`, by induction on `k`.
  have key (k : ℕ) : ∀ n : ℤ, N₀ + k ≤ n.natAbs → ‖c n‖ ≤ M * r ^ k := by
    induction k with
    | zero => exact fun n _ ↦ by rw [pow_zero, mul_one]; exact hM n
    | succ k ih =>
      intro n hn
      calc ‖c n‖ ≤ r / 2 * (‖c (n - 1)‖ + ‖c (n + 1)‖) := hN₀ n (by omega)
        _ ≤ r / 2 * (M * r ^ k + M * r ^ k) := by
          gcongr
          · exact ih (n - 1) (by omega)
          · exact ih (n + 1) (by omega)
        _ = M * r ^ (k + 1) := by ring
  refine ⟨M * (r ^ N₀)⁻¹, fun n ↦ ?_⟩
  rcases le_or_gt N₀ n.natAbs with hn | hn
  · calc ‖c n‖ ≤ M * r ^ (n.natAbs - N₀) := key _ n (by omega)
      _ = M * (r ^ N₀)⁻¹ * r ^ n.natAbs := by rw [pow_sub₀ _ hr.ne' hn]; ring
  · calc ‖c n‖ ≤ M := hM n
      _ = M * (r ^ N₀)⁻¹ * r ^ N₀ := by field_simp
      _ ≤ M * (r ^ N₀)⁻¹ * r ^ n.natAbs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 hn.le) (by positivity)

/-- Super-geometric decay of the even extension is equivalent to geometric bounds on ℕ. -/
theorem superGeometricDecay_natAbs_iff {a : ℕ → ℂ} :
    SuperGeometricDecay (fun n => a n.natAbs) ↔
      ∀ r : ℝ, 0 < r → ∃ C, ∀ ℓ, ‖a ℓ‖ ≤ C * r ^ ℓ := by
  rw [superGeometricDecay_def]
  constructor
  · intro h r hr
    obtain ⟨C, hC⟩ := h r hr
    exact ⟨C, fun ℓ => by simpa only [Int.natAbs_natCast] using hC ℓ⟩
  · intro h r hr
    obtain ⟨C, hC⟩ := h r hr
    exact ⟨C, fun n => hC n.natAbs⟩

/-- A bounded sequence on ℕ decays super-geometrically if each term is eventually
bounded by any positive multiple of the sum of its neighbors' norms. -/
theorem SuperGeometricDecay.of_norm_succ_le_mul_norm_add_norm {a : ℕ → ℂ} {M : ℝ}
    (hM : ∀ ℓ, ‖a ℓ‖ ≤ M)
    (h : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ ℓ ≥ N, ‖a (ℓ + 1)‖ ≤ r * (‖a ℓ‖ + ‖a (ℓ + 2)‖)) :
    SuperGeometricDecay (fun n => a n.natAbs) := by
  refine .of_norm_le_mul_norm_add_norm (fun n => hM n.natAbs) fun r hr => ?_
  obtain ⟨N, hN⟩ := h r hr
  refine ⟨N + 1, fun n hn => ?_⟩
  let ℓ := n.natAbs - 1
  have step := hN ℓ (by omega)
  rw [show n.natAbs = ℓ + 1 by omega]
  rcases le_total 0 n with hn' | hn'
  · rwa [show (n - 1).natAbs = ℓ by omega, show (n + 1).natAbs = ℓ + 2 by omega]
  · rwa [show (n - 1).natAbs = ℓ + 2 by omega, show (n + 1).natAbs = ℓ by omega, add_comm ‖_‖]

/-- A lower bound on the growth of the frequencies of an exponential series. -/
lemma norm_mul_natAbs_le_norm_add (α β : ℂ) (n : ℤ) :
    ‖β‖ * n.natAbs ≤ ‖α + β * n‖ + ‖α‖ := by
  have h := norm_sub_le (α + β * n) α
  rw [Nat.cast_natAbs, Int.cast_abs]
  rwa [add_sub_cancel_left, norm_mul, norm_intCast] at h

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

/-- Replacing `c_n` by `c_{n-k}` in `∑ c_n e^{(α + nβ)z}` multiplies the sum by `e^{kβz}`. -/
theorem hasSum_sub_mul_cexp (k : ℤ) {α β z S : ℂ}
    (h : HasSum (fun n : ℤ ↦ c n * cexp ((α + n * β) * z)) S) :
    HasSum (fun n : ℤ ↦ c (n - k) * cexp ((α + n * β) * z)) (cexp (k * β * z) * S) := by
  refine (Equiv.addRight k).hasSum_iff.1 ((h.mul_left _).congr_fun fun n ↦ ?_)
  rw [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, mul_left_comm, ← exp_add]
  push_cast
  ring_nf

/-- Replacing `c_n` by `c_{n-1}` in `∑ c_n e^{(α + nβ)z}` multiplies the sum by `e^{βz}`. -/
theorem hasSum_sub_one_mul_cexp {α β z S : ℂ}
    (h : HasSum (fun n : ℤ ↦ c n * cexp ((α + n * β) * z)) S) :
    HasSum (fun n : ℤ ↦ c (n - 1) * cexp ((α + n * β) * z)) (cexp (β * z) * S) := by
  simpa using hasSum_sub_mul_cexp 1 h

/-- Replacing `c_n` by `c_{n+1}` in `∑ c_n e^{(α + nβ)z}` multiplies the sum by `e^{-βz}`. -/
theorem hasSum_add_one_mul_cexp {α β z S : ℂ}
    (h : HasSum (fun n : ℤ ↦ c n * cexp ((α + n * β) * z)) S) :
    HasSum (fun n : ℤ ↦ c (n + 1) * cexp ((α + n * β) * z)) (cexp (-(β * z)) * S) := by
  simpa using hasSum_sub_mul_cexp (-1) h

/-! ### One-sided trigonometric series -/

section Trigonometric

variable {a : ℕ → ℂ}

/-- On the closed ball of radius `R`, the terms of `∑ a_ℓ g((α + ℓβ)z)` are bounded by a summable
sequence when `a` decays super-geometrically and `g` is bounded by the sum of the norms of
`e^{iw}` and `e^{-iw}`, as `cos` and `sin` are. -/
private theorem SuperGeometricDecay.exists_summable_bound_nat
    (ha : SuperGeometricDecay fun n ↦ a n.natAbs) {g : ℂ → ℂ}
    (hg : ∀ w, ‖g w‖ ≤ ‖cexp (w * I)‖ + ‖cexp (-w * I)‖) (α β : ℂ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ ℓ z, ‖z‖ ≤ R → ‖a ℓ * g ((α + ℓ * β) * z)‖ ≤ u ℓ := by
  obtain ⟨u, hu, hub⟩ := ha.exists_summable_bound (α * I) (β * I) R
  obtain ⟨v, hv, hvb⟩ := ha.exists_summable_bound (-α * I) (-β * I) R
  refine ⟨fun ℓ ↦ u ℓ + v ℓ, (hu.comp_injective Nat.cast_injective).add
    (hv.comp_injective Nat.cast_injective), fun ℓ z hz ↦ ?_⟩
  have h₁ := hub ℓ z hz
  have h₂ := hvb ℓ z hz
  rw [Int.natAbs_natCast, norm_mul, Int.cast_natCast] at h₁ h₂
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ((congrArg (fun w ↦ ‖a ℓ‖ * ‖cexp w‖) ?_).trans_le h₁)
    ((congrArg (fun w ↦ ‖a ℓ‖ * ‖cexp w‖) ?_).trans_le h₂) <;> ring

private theorem norm_cos_le_add (w : ℂ) : ‖cos w‖ ≤ ‖cexp (w * I)‖ + ‖cexp (-w * I)‖ := by
  rw [cos, norm_div, Complex.norm_two]
  exact (half_le_self (norm_nonneg _)).trans (norm_add_le _ _)

private theorem norm_sin_le_add (w : ℂ) : ‖sin w‖ ≤ ‖cexp (w * I)‖ + ‖cexp (-w * I)‖ := by
  rw [sin, norm_div, Complex.norm_two, norm_mul, norm_I, mul_one, add_comm]
  exact (half_le_self (norm_nonneg _)).trans (norm_sub_le _ _)

private theorem SuperGeometricDecay.tendstoLocallyUniformly_sum_mul_nat
    (ha : SuperGeometricDecay fun n ↦ a n.natAbs) {g : ℂ → ℂ}
    (hg : ∀ w, ‖g w‖ ≤ ‖cexp (w * I)‖ + ‖cexp (-w * I)‖) (α β : ℂ) :
    TendstoLocallyUniformly (fun (s : Finset ℕ) (z : ℂ) ↦ ∑ ℓ ∈ s, a ℓ * g ((α + ℓ * β) * z))
      (fun z ↦ ∑' ℓ, a ℓ * g ((α + ℓ * β) * z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨u, hu, hb⟩ := ha.exists_summable_bound_nat hg α β R
  exact tendstoUniformlyOn_tsum hu fun n z hz ↦ hb n z (mem_closedBall_zero_iff.1 (hR hz))

/-- The series `∑_{ℓ ∈ ℕ} a_ℓ cos((α + ℓβ)z)` converges absolutely at every `z ∈ ℂ` when `a` decays
super-geometrically. -/
theorem SuperGeometricDecay.summable_norm_mul_cos (ha : SuperGeometricDecay fun n ↦ a n.natAbs)
    (α β z : ℂ) : Summable fun ℓ : ℕ ↦ ‖a ℓ * cos ((α + ℓ * β) * z)‖ := by
  obtain ⟨u, hu, hb⟩ := ha.exists_summable_bound_nat norm_cos_le_add α β ‖z‖
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ℓ ↦ hb ℓ z le_rfl

/-- The series `∑_{ℓ ∈ ℕ} a_ℓ sin((α + ℓβ)z)` converges absolutely at every `z ∈ ℂ` when `a` decays
super-geometrically. -/
theorem SuperGeometricDecay.summable_norm_mul_sin (ha : SuperGeometricDecay fun n ↦ a n.natAbs)
    (α β z : ℂ) : Summable fun ℓ : ℕ ↦ ‖a ℓ * sin ((α + ℓ * β) * z)‖ := by
  obtain ⟨u, hu, hb⟩ := ha.exists_summable_bound_nat norm_sin_le_add α β ‖z‖
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ℓ ↦ hb ℓ z le_rfl

/-- The series `∑_{ℓ ∈ ℕ} a_ℓ cos((α + ℓβ)z)` converges locally uniformly on `ℂ` when `a` decays
super-geometrically. -/
theorem SuperGeometricDecay.tendstoLocallyUniformly_sum_mul_cos
    (ha : SuperGeometricDecay fun n ↦ a n.natAbs) (α β : ℂ) :
    TendstoLocallyUniformly (fun (s : Finset ℕ) (z : ℂ) ↦ ∑ ℓ ∈ s, a ℓ * cos ((α + ℓ * β) * z))
      (fun z ↦ ∑' ℓ, a ℓ * cos ((α + ℓ * β) * z)) atTop :=
  ha.tendstoLocallyUniformly_sum_mul_nat norm_cos_le_add α β

/-- The series `∑_{ℓ ∈ ℕ} a_ℓ sin((α + ℓβ)z)` converges locally uniformly on `ℂ` when `a` decays
super-geometrically. -/
theorem SuperGeometricDecay.tendstoLocallyUniformly_sum_mul_sin
    (ha : SuperGeometricDecay fun n ↦ a n.natAbs) (α β : ℂ) :
    TendstoLocallyUniformly (fun (s : Finset ℕ) (z : ℂ) ↦ ∑ ℓ ∈ s, a ℓ * sin ((α + ℓ * β) * z))
      (fun z ↦ ∑' ℓ, a ℓ * sin ((α + ℓ * β) * z)) atTop :=
  ha.tendstoLocallyUniformly_sum_mul_nat norm_sin_le_add α β

end Trigonometric

end TauCeti
